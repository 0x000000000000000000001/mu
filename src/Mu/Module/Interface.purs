module Mu.Module.Interface
  ( TypeSynInfo
  , CtorInfo
  , VarBinding
  , ClassFunDep
  , ClassInfo
  , InstanceInfo
  , NewtypeInfo
  , OpInfo
  , ModuleInterface
  , emptyInterface
  ) where

import Data.Map (Map)
import Data.Map as Map
import Data.Tuple (Tuple)
import Data.Maybe (Maybe)
import Mu.CoreFn.Types (ConstructorType, Meta, ModuleName, Qualified)
import Mu.Syntax.Ast (Associativity)
import Mu.Type.Types (TyConstraint, Scheme, Ty)

type TypeSynInfo =
  { vars :: Array String
  , bodyTy :: Ty
  }

type CtorInfo =
  { typeName :: Qualified String
  , ctorName :: Qualified String
  , ctorType :: ConstructorType
  , isNewtype :: Boolean
  , fieldNames :: Array String
  , typeVars :: Array String
  , fieldTypes :: Array Ty
  , resultType :: Ty
  , scheme :: Scheme
  }

type VarBinding =
  { scheme :: Scheme
  , qualified :: Qualified String
  , meta :: Maybe Meta
  }

type ClassFunDep =
  { lhs :: Array Int
  , rhs :: Array Int
  }

type ClassInfo =
  { fqn :: Array String          -- e.g. ["Lib", "MyShow"]
  , modName :: ModuleName        -- e.g. ["Lib"]
  , name :: String               -- e.g. "MyShow"
  , dictCtorName :: String       -- e.g. "MyShow$Dict"
  , typeVars :: Array String     -- e.g. ["a"]
  , fundeps :: Array ClassFunDep
  , superclasses :: Array TyConstraint -- using TRigid for typeVars
  , methods :: Array (Tuple String Ty)
  }

type InstanceInfo =
  { modName :: ModuleName
  , name :: String               -- e.g. "myEqBox"
  , classFqn :: Array String     -- e.g. ["Lib", "MyEq"]
  , typeVars :: Array String     -- universally quantified vars of the instance
  , varKinds :: Array (Tuple String String) -- explicit kind annotations on head type vars
  , constraints :: Array TyConstraint
  , args :: Array Ty             -- head type arguments, using TRigid for typeVars
  , chainId :: Int               -- per-module instance chain identifier
  , chainIndex :: Int            -- 0-based position within the chain (`else instance`)
  }

type NewtypeInfo =
  { fqn :: Array String
  , typeVars :: Array String
  , fieldType :: Ty
  }

type OpInfo =
  { assoc :: Associativity
  , prec :: Int
  , targetMod :: ModuleName
  , targetName :: String
  , targetBinding :: VarBinding
  }

type ModuleInterface =
  { moduleName :: ModuleName
  , values :: Map String VarBinding
  , ctors :: Map String CtorInfo
  , types :: Map String (Array String) -- local type name -> full FQN (e.g. "Box" -> ["Lib", "Box"])
  , typeCtors :: Map String (Array String) -- type name -> constructor names
  , syns :: Map String TypeSynInfo
  , classes :: Map String ClassInfo
  , instances :: Array InstanceInfo
  , operators :: Map String OpInfo
  }

emptyInterface :: ModuleName -> ModuleInterface
emptyInterface moduleName =
  { moduleName
  , values: Map.empty
  , ctors: Map.empty
  , types: Map.empty
  , typeCtors: Map.empty
  , syns: Map.empty
  , classes: Map.empty
  , instances: []
  , operators: Map.empty
  }
