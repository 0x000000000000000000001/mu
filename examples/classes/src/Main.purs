module Main where

import Core
  ( Maybe(..)
  , Either(..)
  , List(..)
  , Score(..)
  , class ShowEq
  , showEq
  , show
  , bind
  , pureMaybe
  , pureEither
  , printLine
  , (+)
  , (*)
  , (==)
  , (<>)
  , ($)
  )
import Core as C

-- Superclass constraint: `ShowEq a` entails `Eq a`, enabling `(==)`!
describePair :: forall a. ShowEq a => a -> a -> String
describePair a b =
  if a == b then "same:" <> showEq a
  else "diff:" <> showEq a <> "," <> showEq b

-- `do` notation over `Maybe`
calcMaybe :: Maybe Int
calcMaybe = do
  a <- Just 10
  let bonus = 2 + 3 * 4
  b <- pureMaybe (a + bonus)
  Just (b + 18)

-- `do` notation over higher-kinded `Either String`
calcEither :: Either String Int
calcEither = do
  x <- Right 20
  y <- pureEither 22
  Right (x + y)

main :: Effect Unit
main = do
  let
    p1 = { x: 10, y: 20 }
    p2 = C.moveX 5 p1
    listA = Cons (Just 1) (Cons Nothing (Cons (Just 2) Nil))
    listB = Cons (Just 1) (Cons Nothing (Cons (Just 2) Nil))
    listEq = listA == listB
    mStr = case calcMaybe of
      Just n -> show n
      Nothing -> "none"
    eStr = case calcEither of
      Right n -> show n
      Left err -> err
    sEq = describePair (Score 7) (Score 7)
    sDiff = describePair 1 2
    gStr = C.classify 0 <> "/" <> C.classify 1 <> "/" <> C.classify 9
  printLine $ "rec=(" <> show p2.x <> "," <> show p2.y <> ")"
    <> " | listEq=" <> show listEq
    <> " | doMaybe=" <> mStr
    <> " | doEither=" <> eStr
    <> " | super=" <> sEq <> ";" <> sDiff
    <> " | guards=" <> gStr
