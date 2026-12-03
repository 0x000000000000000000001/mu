module Main where

foreign import printLine :: String -> Effect Unit
foreign import concat :: String -> String -> String

greet :: String -> String
greet who =
  let prefix = "Hello from "
  in concat prefix who

pickTarget :: Boolean -> String
pickTarget native =
  if native then "Mu -> tcorefn -> gopurs -> Go!" else "fallback"

main :: Effect Unit
main = printLine (greet (pickTarget true))
