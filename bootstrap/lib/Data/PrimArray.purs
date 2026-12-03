module Data.PrimArray
  ( length
  , unsafeIndex
  , snoc
  , cons
  , slice
  , appendArray
  ) where

foreign import length :: forall a. Array a -> Int
foreign import unsafeIndex :: forall a. Array a -> Int -> a
foreign import snoc :: forall a. Array a -> a -> Array a
foreign import cons :: forall a. a -> Array a -> Array a
foreign import slice :: forall a. Int -> Int -> Array a -> Array a
foreign import appendArray :: forall a. Array a -> Array a -> Array a
