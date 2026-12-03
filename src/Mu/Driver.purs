module Mu.Driver
  ( SourceInput
  , CompiledModule
  , compileModules
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl, intercalate)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Mu.Check (checkModule)
import Mu.Check.SCC (SCC(..), computeSCCs)
import Mu.CoreFn.ToJson (moduleToJson)
import Mu.CoreFn.Types (ModuleName)
import Mu.Syntax.Ast (SurfaceModule)
import Mu.Syntax.Lexer (tokenize)
import Mu.Syntax.Parser (parseModule)

type SourceInput =
  { path :: String
  , source :: String
  }

type CompiledModule =
  { moduleName :: ModuleName
  , json :: String
  }

type ParsedInput =
  { path :: String
  , key :: String
  , surf :: SurfaceModule
  }

-- | Parse all input modules, topologically sort them by import graph, check each
-- | module with the interfaces of its dependencies, and serialize to `tcorefn` JSON.
compileModules :: Array SourceInput -> Either String (Array CompiledModule)
compileModules inputs = do
  parsed <- traverseEither parseOne inputs
  let
    byKey :: Map String ParsedInput
    byKey = foldl (\m p -> Map.insert p.key p m) Map.empty parsed

    depNodes =
      map
        (\p ->
          let
            deps = Set.fromFoldable (map (\imp -> intercalate "." imp.moduleName) p.surf.imports)
          in
            { name: p.key, deps }
        )
        parsed

    sccs = computeSCCs depNodes

  orderedKeys <- flattenAcyclic sccs

  Tuple compiled _ <- foldl
    (\acc key -> case acc of
      Left err -> Left err
      Right (Tuple out ifaces) ->
        case Map.lookup key byKey of
          Nothing -> Left ("internal error: missing parsed module " <> key)
          Just p -> do
            res <- checkModule ifaces p.path p.surf
            let
              json = moduleToJson res.coreModule
              ifaces' = Map.insert res.coreModule.moduleName res.interface ifaces
              out' = Array.snoc out { moduleName: res.coreModule.moduleName, json }
            Right (Tuple out' ifaces')
    )
    (Right (Tuple [] Map.empty))
    orderedKeys

  Right compiled

parseOne :: SourceInput -> Either String ParsedInput
parseOne inp = do
  tokens <- tokenize inp.path inp.source
  surf <- parseModule tokens
  Right { path: inp.path, key: intercalate "." surf.name, surf }

flattenAcyclic :: Array SCC -> Either String (Array String)
flattenAcyclic sccs =
  foldl
    (\acc scc -> case acc of
      Left err -> Left err
      Right xs -> case scc of
        Acyclic k -> Right (Array.snoc xs k)
        Cyclic ks -> Left ("cyclic module import detected: " <> intercalate " -> " ks)
    )
    (Right [])
    sccs

traverseEither :: forall e a b. (a -> Either e b) -> Array a -> Either e (Array b)
traverseEither f xs =
  foldl
    (\acc x -> case acc of
      Left err -> Left err
      Right ys -> case f x of
        Left err -> Left err
        Right y -> Right (Array.snoc ys y)
    )
    (Right [])
    xs
