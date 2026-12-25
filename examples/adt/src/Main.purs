module Main where

foreign import printLine :: String -> Effect Unit
foreign import addInt :: Int -> Int -> Int
foreign import subInt :: Int -> Int -> Int
foreign import mulInt :: Int -> Int -> Int
foreign import eqInt :: Int -> Int -> Boolean
foreign import showInt :: Int -> String
foreign import showBool :: Boolean -> String
foreign import concat :: String -> String -> String

-- Sum ADTs, Product ADT, and Type Synonym
data Maybe a
  = Nothing
  | Just a

data Pair a b = Pair a b

data List a
  = Nil
  | Cons a (List a)

data Arith
  = Lit Int
  | Add Arith Arith
  | Mul Arith Arith

type Point = { x :: Int, y :: Int }

-- Unannotated HM-inferred polymorphic functions!
identity x = x

swap (Pair a b) = Pair b a

-- Row-polymorphic record accessor (inferred: forall a r. { x :: a | r } -> a)
getX r = r.x

-- Explicit forall polymorphic recursive functions
mapList :: forall a b. (a -> b) -> List a -> List b
mapList f xs = case xs of
  Nil -> Nil
  Cons h t -> Cons (f h) (mapList f t)

foldList :: forall a b. (b -> a -> b) -> b -> List a -> b
foldList f acc xs = case xs of
  Nil -> acc
  Cons h t -> foldList f (f acc h) t

-- Local recursive `where` helper
reverseList :: forall a. List a -> List a
reverseList xs = go Nil xs
  where
  go acc ys = case ys of
    Nil -> acc
    Cons h t -> go (Cons h acc) t

-- Multi-scrutinee case + nested constructor patterns + named binder
zipAdd :: List Int -> List Int -> List Int
zipAdd xs ys = case xs, ys of
  Cons a as, Cons b bs -> Cons (addInt a b) (zipAdd as bs)
  _, _ -> Nil

-- Mutual recursion (top-level Rec SCC!)
isEven :: Int -> Boolean
isEven n =
  if eqInt n 0 then true
  else isOdd (subInt n 1)

isOdd :: Int -> Boolean
isOdd n =
  if eqInt n 0 then false
  else isEven (subInt n 1)

-- Recursive ADT evaluator
eval :: Arith -> Int
eval expr = case expr of
  Lit n -> n
  Add a b -> addInt (eval a) (eval b)
  Mul a b -> mulInt (eval a) (eval b)

-- Forward reference to `sumList` defined below!
doubleSum :: List Int -> Int
doubleSum xs = sumList (mapList (\x -> mulInt x 2) xs)

sumList :: List Int -> Int
sumList xs = foldList addInt 0 xs

-- Let-polymorphism + named pattern + record synonym + row polymorphism
demo :: String
demo =
  let
    idLocal :: forall a. a -> a
    idLocal x = x
    p = swap (Pair "ok" (idLocal 42))
    pt = { x: 10, y: 20 }
    tagged = { x: 7, label: "mu" }
    rowSum = addInt (getX pt) (getX tagged)
    nums = Cons 1 (Cons 2 (Cons 3 Nil))
    rev = reverseList nums
    zipped = zipAdd nums rev
    e = eval (Add (Lit 6) (Mul (Lit 6) (Lit 6)))
    pVal = case p of
      Pair n label -> concat (idLocal label) (concat "=" (showInt n))
    maybeMsg = case Just (Just 99) of
      Just (Just v) -> showInt v
      _ -> "none"
    evenMsg = showBool (isEven 10)
    oddMsg = showBool (isOdd 7)
  in
    concat pVal
      (concat " | row="
        (concat (showInt rowSum)
          (concat " | dsum="
            (concat (showInt (doubleSum nums))
              (concat " | zsum="
                (concat (showInt (sumList zipped))
                  (concat " | eval="
                    (concat (showInt e)
                      (concat " | nested="
                        (concat maybeMsg
                          (concat " | even10="
                            (concat evenMsg
                              (concat " | odd7=" oddMsg)))))))))))))

main :: Effect Unit
main = printLine (identity demo)
