module Data.Show
  ( class Show
  , show
  ) where

foreign import showIntImpl :: Int -> String
foreign import showNumberImpl :: Number -> String

class Show a where
  show :: a -> String

instance showInt :: Show Int where
  show = showIntImpl

instance showNumber :: Show Number where
  show = showNumberImpl

instance showBoolean :: Show Boolean where
  show b = if b then "true" else "false"

instance showString :: Show String where
  show s = s
