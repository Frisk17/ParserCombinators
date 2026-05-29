module

public
class Parsing (m : Type u → Type v)
extends Monad m, Alternative m where
  replaceExpected : m α → String → m α
  attempt : m α → m α
  eof : m PUnit

notation x " <?> " y => Parsing.replaceExpected x y

namespace Parsing

public section Combinators

variable {m : Type u → Type v} [Parsing m]

partial def many (p : m α) : m (List α) :=
  (do
    let x ← p
    let y ← many p
    return x :: y)
  <|>
  (do
    return [])

abbrev NonemptyList α := {x : List α // x ≠ []}

namespace NonemptyList

def head (xs : NonemptyList α) : α :=
  match _ : (xs : List α) with
  | [] => by grind
  | x :: xs' => x

end NonemptyList
def many1 (p : m α) : m (NonemptyList α) := do
    let x ← p
    let y ← many p
    return ⟨ x :: y, by simp ⟩

def chainr1 (p : m α) (combine : α → α → α) : m α :=
  (fun xs => xs.val.foldr combine xs.head) <$> many1 p

def chainl1 (p : m α) (combine : α → α → α) : m α :=
  (fun xs => xs.val.foldl combine xs.head) <$> many1 p

def sepBy1 (p : m α) (sep : m β) : m (List α) :=
  do
    let x ← many (do let x ← p let _ ← sep return x)
    let y ← p
    return x ++ [y]

def sepBy (p : m α) (sep : m β) : m (List α) := sepBy1 p sep <|> (do return [])

def skip (p : m α) : m PUnit := do let _ ← p return

def sequence (ps : List (m α)) : m (List α) :=
  match ps with
  | [] => do return []
  | p :: ps' => do
    let x ← p
    let y ← sequence ps'
    return x :: y

def choice (ps : List (m α)) : m α :=
  match ps with
  | [] => failure
  | [p] => p
  | p :: ps' => p <|> choice ps'

end Combinators

end Parsing
