module
import ParserCombinators.Combinators
open Parsing

public
inductive AExp where
  | lit : Nat → AExp
  | add : AExp → AExp → AExp
  | mul : AExp → AExp → AExp
deriving Repr, Inhabited

namespace AExp
structure Error where
  expected : String
  got : String
deriving Repr

@[reducible]
def Parser α := ExceptT Error (StateM String) α

namespace Parser

instance instAlternative : Alternative Parser where
  failure := do
    let s ← get
    throw <|
    match s.startPos.get? with
    | .some c => Error.mk "" s!"unexpected char '{c}'"
    | .none => Error.mk "" s!"unexpected end of string"
  orElse := fun body handler =>
    try
      body
    catch _ =>
      handler ()

def replaceExpected (p : Parser α) (e : String) : Parser α := do
  try
    p
  catch e' =>
    throw {e' with expected := e}

def attempt (p : Parser α) : Parser α := do
  let s ← get
  try
    p
  catch e =>
    set s
    throw e

def lookahead : Parser (Option Char) := do return (← get).startPos.get?

def consume : Parser PUnit := do
  let s ← get
  set <| s.sliceFrom (s.startPos.next!) |>.toString
  return

def eof : Parser PUnit := do
  let c ← lookahead
  match c with
  | .some c =>
    throw <| Error.mk s!"expected end of string" s!"unexpected char {c}"
  | .none =>
    return

instance instParsing : Parsing Parser where
  replaceExpected := replaceExpected
  attempt := attempt
  eof := eof

def term (c : Char) : Parser Char := do
  let c' ← lookahead
  match c' with
  | .some c' =>
    if c = c' then
      consume
      return c
    else
      throw <| Error.mk s!"expected char '{c}'" s!"unexpected char '{c'}'"
  | .none =>
    throw <| Error.mk s!"expected char '{c}'" s!"unexpected end of string"

def word (w : String) : Parser String :=
  String.ofList <$> wordAux w.toList
  where
    wordAux (ws : List Char) : Parser (List Char) := sequence (ws.map term)

def digit :=
  (choice <| term <$> ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'])
  <?> "expected digit"
def lit := String.toNat! <$> String.ofList <$> (fun xs => xs.val) <$> many1 digit

def whitespace := skip <| many <| term ' '
def whitespace1 := skip <| many1 <| term ' '

mutual
partial def add : Parser AExp :=
  attempt (do
    let x ← mul
    whitespace
    skip <| term '+'
    whitespace
    let y ← add
    return AExp.add x y)
  <|> mul
partial def mul : Parser AExp :=
  attempt (do
    let x ← primary
    whitespace
    skip <| term '*'
    whitespace
    let y ← mul
    return AExp.mul x y)
  <|> primary
partial def primary : Parser AExp :=
  attempt (do
    whitespace
    skip <| term '('
    whitespace
    let x ← add
    whitespace
    skip <| term ')'
    return x)
  <|>
  (do
    whitespace
    let x ← AExp.lit <$> lit
    return x)
end

def aexp := do
  let x ← add
  whitespace
  eof
  return x

#eval aexp |>.run "  4 + 1 * 2"

end Parser

end AExp
