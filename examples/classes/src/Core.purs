module Core
  ( Maybe(..)
  , Either(..)
  , List(..)
  , Score(..)
  , Point
  , moveX
  , classify
  , class Eq
  , eq
  , (==)
  , class Show
  , show
  , class ShowEq
  , showEq
  , class Semigroup
  , append
  , (<>)
  , class Bind
  , bind
  , pureMaybe
  , pureEither
  , addInt
  , subInt
  , mulInt
  , (+)
  , (-)
  , (*)
  , applyFn
  , ($)
  , printLine
  ) where

foreign import addInt :: Int -> Int -> Int
foreign import subInt :: Int -> Int -> Int
foreign import mulInt :: Int -> Int -> Int
foreign import eqIntImpl :: Int -> Int -> Boolean
foreign import showIntImpl :: Int -> String
foreign import showBoolImpl :: Boolean -> String
foreign import appendStrImpl :: String -> String -> String
foreign import printLine :: String -> Effect Unit
foreign import bindEffectImpl :: forall a b. Effect a -> (a -> Effect b) -> Effect b

data Maybe a
  = Nothing
  | Just a

data Either e a
  = Left e
  | Right a

data List a
  = Nil
  | Cons a (List a)

newtype Score = Score Int

type Point = { x :: Int, y :: Int }

class Eq a where
  eq :: a -> a -> Boolean

class Show a where
  show :: a -> String

class Eq a <= ShowEq a where
  showEq :: a -> String

class Semigroup a where
  append :: a -> a -> a

class Bind m where
  bind :: forall a b. m a -> (a -> m b) -> m b

applyFn :: forall a b. (a -> b) -> a -> b
applyFn f x = f x

infixl 6 addInt as +
infixl 6 subInt as -
infixl 7 mulInt as *
infix 4 eq as ==
infixr 5 append as <>
infixr 0 applyFn as $

instance eqInt :: Eq Int where
  eq = eqIntImpl

instance eqScore :: Eq Score where
  eq (Score a) (Score b) = a == b

instance eqMaybe :: Eq a => Eq (Maybe a) where
  eq ma mb = case ma, mb of
    Nothing, Nothing -> true
    Just a, Just b -> a == b
    _, _ -> false

instance eqList :: Eq a => Eq (List a) where
  eq xs ys = case xs, ys of
    Nil, Nil -> true
    Cons a as, Cons b bs ->
      if a == b then as == bs else false
    _, _ -> false

instance showInt :: Show Int where
  show = showIntImpl

instance showBool :: Show Boolean where
  show = showBoolImpl

instance showScore :: Show Score where
  show (Score n) = "Score(" <> show n <> ")"

instance showEqInt :: ShowEq Int where
  showEq n = "#" <> show n

instance showEqScore :: ShowEq Score where
  showEq (Score n) = "S#" <> show n

instance semigroupString :: Semigroup String where
  append = appendStrImpl

instance bindMaybe :: Bind Maybe where
  bind ma f = case ma of
    Nothing -> Nothing
    Just a -> f a

instance bindEither :: Bind (Either e) where
  bind ea f = case ea of
    Left e -> Left e
    Right a -> f a

instance bindEffect :: Bind Effect where
  bind = bindEffectImpl

pureMaybe :: forall a. a -> Maybe a
pureMaybe x = Just x

pureEither :: forall e a. a -> Either e a
pureEither x = Right x

moveX :: Int -> Point -> Point
moveX dx p = p { x = p.x + dx }

-- Guarded `case _ of` lambda-case
classify :: Int -> String
classify = case _ of
  n
    | n == 0 -> "zero"
    | n == 1 -> "one"
    | true -> "many"
