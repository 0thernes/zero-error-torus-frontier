module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Palomar Comparator Challenge Contract (`PalomarChallenge.lean`)

Self-contained zero-import statement-only challenge module for Palomar's isolated
canonical-challenge verifier (`lean -o PalomarChallenge.olean PalomarChallenge.lean`)
and `lake comparator --config comparator.json --paranoid`.

Contains ONLY the pure mathematical definitions from `ZeroErrorFrontier.GraphCore`,
`CosetQuotient`, `SeparationCalculus`, `HaemersParadox`, and `Challenge` transitively
referenced by the 18 target theorem statements, verbatim under their exact original
fully-qualified namespaces and names.

Every `sorry` below is intentional and matched against the completely sorry-free
`PalomarSolution.lean` (and `Solution.lean`) across all 6 independent Lean 4.35.0 kernels.
This module is deliberately excluded from `defaultTargets` so `lake build` and
`lake check --paranoid` never ingest a single `sorry`.
-/

namespace ZeroErrorFrontier.GraphCore

@[expose] public section

/-- A simple undirected irreflexive graph on vertex type `V`. -/
structure FinGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  irrefl : ∀ {u}, ¬ adj u u

/-- Closed-neighborhood conflict: equal or adjacent. -/
def conflict {V : Type} (G : FinGraph V) (u v : V) : Prop :=
  u = v ∨ G.adj u v

theorem conflict_symm {V : Type} (G : FinGraph V) {u v : V}
    (h : conflict G u v) : conflict G v u :=
  Or.elim h (fun heq => Or.inl heq.symm) (fun hadj => Or.inr (G.symm hadj))

/-- Strong graph product `G ⊠ H`. -/
def strongProd {V W : Type} (G : FinGraph V) (H : FinGraph W) : FinGraph (V × W) where
  adj x y := x ≠ y ∧ conflict G x.1 y.1 ∧ conflict H x.2 y.2
  symm := fun ⟨hne, h1, h2⟩ => ⟨hne.symm, conflict_symm G h1, conflict_symm H h2⟩
  irrefl := fun ⟨hne, _, _⟩ => hne rfl

/-- `d`-th strong graph power `G^{\boxtimes d}` on `Fin d → V`. -/
def strongPow {V : Type} (G : FinGraph V) (d : Nat) : FinGraph (Fin d → V) where
  adj x y := x ≠ y ∧ ∀ i : Fin d, conflict G (x i) (y i)
  symm := fun ⟨hne, hall⟩ => ⟨hne.symm, fun i => conflict_symm G (hall i)⟩
  irrefl := fun ⟨hne, _⟩ => hne rfl

/-- `G` has an independent set of cardinality `N` (witnessed by an embedding `Fin N → V`
whose distinct images never conflict). -/
def HasIndepSetOfSize {V : Type} (G : FinGraph V) (N : Nat) : Prop :=
  ∃ f : Fin N → V, ∀ i j : Fin N, i ≠ j → ¬ conflict G (f i) (f j)

/-- Universal upper bound `α(G) ≤ B`: every independent set in `G` has size at most `B`. -/
def AlphaLe {V : Type} (G : FinGraph V) (B : Nat) : Prop :=
  ∀ N : Nat, HasIndepSetOfSize G N → N ≤ B

/-- Circular distance on `ℤ_n` for `a, b < n`. -/
def cycDist (n a b : Nat) : Nat :=
  min ((a + n - b) % n) ((b + n - a) % n)

theorem cycDist_symm (n a b : Nat) : cycDist n a b = cycDist n b a := by
  unfold cycDist
  exact Nat.min_comm _ _

/-- The `n`-cycle graph `C_n` on `Fin n` (`n ≥ 3`). -/
def cycleGraph (n : Nat) : FinGraph (Fin n) where
  adj a b := a ≠ b ∧ cycDist n a.val b.val ≤ 1
  symm := fun ⟨hne, hd⟩ => ⟨hne.symm, by rw [cycDist_symm]; exact hd⟩
  irrefl := fun ⟨hne, _⟩ => hne rfl

def sumNat : (n : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

def sumInt : (n : Nat) → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

/-- Minimal zero-Mathlib field typeclass for general algebraic bounds (Haemers rank theorem). -/
class SimpleField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_neg : ∀ a : F, add a (neg a) = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one

def sumF {F : Type} [SimpleField F] : (n : Nat) → (Nat → F) → F
  | 0, _ => SimpleField.zero
  | n + 1, f => SimpleField.add (sumF n f) (f n)

end
end ZeroErrorFrontier.GraphCore

namespace ZeroErrorFrontier.CosetQuotient

open ZeroErrorFrontier.GraphCore

@[expose] public section

/-- Distance-`r` cyclic power graph `C_n^r` on `Fin n`: `a` and `b` conflict iff `cycDist n a b ≤ r`. -/
def cycPowGraph (n r : Nat) : FinGraph (Fin n) where
  adj a b := a ≠ b ∧ cycDist n a.val b.val ≤ r
  symm := fun ⟨hne, hd⟩ => ⟨hne.symm, by rw [cycDist_symm]; exact hd⟩
  irrefl := fun ⟨hne, _⟩ => hne rfl

/-- `H_BPZ` quotient graph `(C_n³)^{⊠ 2}` (`L_∞ ≤ 3`, 49-vertex closed ball). -/
def qGraphHBPZ (n : Nat) : FinGraph (Fin n × Fin n) :=
  strongProd (cycPowGraph n 3) (cycPowGraph n 3)

/-- `H*` quotient graph `C_n ⊠ C_n⁷` (`|dy| ≤ 1 ∧ |dz| ≤ 7`, 45-vertex closed ball). -/
def qGraphHStar (n : Nat) : FinGraph (Fin n × Fin n) :=
  strongProd (cycPowGraph n 1) (cycPowGraph n 7)

/-- Lifting a quotient point `(y, z)` and fiber `(u, v)` under `H_BPZ = ⟨(1,0,0,2),(0,1,2,0)⟩`. -/
def liftHBPZ (n : Nat) (hn : 0 < n) (q : Fin n × Fin n) (u v : Fin n) (i : Fin 4) : Fin n :=
  if i.val == 0 then u
  else if i.val == 1 then v
  else if i.val == 2 then ⟨(2 * v.val + q.1.val) % n, Nat.mod_lt _ hn⟩
  else ⟨(2 * u.val + q.2.val) % n, Nat.mod_lt _ hn⟩

/-- Lifting a quotient point `(y, z)` and fiber `(u, v)` under `H* = ⟨(1,0,0,2),(0,1,0,4)⟩`. -/
def liftHStar (n : Nat) (hn : 0 < n) (q : Fin n × Fin n) (u v : Fin n) (i : Fin 4) : Fin n :=
  if i.val == 0 then u
  else if i.val == 1 then v
  else if i.val == 2 then q.1
  else ⟨(2 * u.val + 4 * v.val + q.2.val) % n, Nat.mod_lt _ hn⟩

theorem pos_of_ge_nine {n : Nat} (hn : 9 ≤ n) : 0 < n :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 8) hn

theorem pos_of_ge_fifteen {n : Nat} (hn : 15 ≤ n) : 0 < n :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 14) hn

/-- Exact 49-ball vs 45-ball counting predicate on `Fin n × Fin n`. -/
def ballSizeHBPZ (n : Nat) : Nat :=
  sumNat n (fun y => sumNat n (fun z => if cycDist n y 0 ≤ 3 ∧ cycDist n z 0 ≤ 3 then 1 else 0))

def ballSizeHStar (n : Nat) : Nat :=
  sumNat n (fun y => sumNat n (fun z => if cycDist n y 0 ≤ 1 ∧ cycDist n z 0 ≤ 7 then 1 else 0))

/-- Exact quotient ceiling for `n = 4m + 1`: `M(m) = m² + m/4`. -/
def helicalM (m : Nat) : Nat := m * m + m / 4

/-- Exact `H*` quotient ceiling for `n = 8k + 1`: `M*(k) = 4k² + k/2`. -/
def hstarM (k : Nat) : Nat := 4 * k * k + k / 2

/-- Closed-form row coordinate `y_k(t) < 8k + 1` for the `H*` staircase. -/
def hstarY (k t : Nat) : Nat :=
  if k % 2 = 0 then
    t / (k / 2)
  else
    let j := k / 2
    if t ≥ 4 * k * k then 8 * k
    else
      let pair := t / k
      let rem := t % k
      if rem ≤ j then 2 * pair else 2 * pair + 1

/-- Closed-form `z`-coordinate `z_k(t) < 8k + 1` for the `H*` staircase. -/
def hstarZ (k t : Nat) : Nat :=
  let n := 8 * k + 1
  if k % 2 = 0 then
    (8 * t) % n
  else
    let extra :=
      (if 0 < t then 1 else 0) +
      (if k * k < t then 1 else 0) +
      (if 2 * k * k < t then 1 else 0) +
      (if 3 * k * k < t then 1 else 0)
    (8 * t + extra) % n

theorem hstarM_pos (k : Nat) (hk : 3 ≤ k) : 0 < hstarM k :=
  let hkpos : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_succ 3) hkpos) hkpos) (Nat.le_add_right _ _)

theorem hstarY_lt (k t : Nat) (_hk : 3 ≤ k) (ht : t < hstarM k) :
    hstarY k t < 8 * k + 1 := by
  unfold hstarY hstarM at *
  split
  · rename_i hev
    have hk2 : 2 * (k / 2) = k := by
      have hdm := Nat.div_add_mod k 2
      rw [hev, Nat.add_zero] at hdm
      exact hdm
    have h8 : 8 * k * (k / 2) = 4 * k * (2 * (k / 2)) := by
      rw [show (8 : Nat) = 4 * 2 from rfl, Nat.mul_assoc 4 2 k, Nat.mul_comm 2 k,
          ← Nat.mul_assoc 4 k 2, Nat.mul_assoc (4 * k) 2 (k / 2)]
    have hmul : (8 * k + 1) * (k / 2) = 4 * k * k + k / 2 := by
      rw [Nat.add_mul, Nat.one_mul, h8, hk2]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (k / 2) (8 * k + 1), hmul]; exact ht)
  · split
    · exact Nat.lt_succ_self (8 * k)
    · rename_i hlt
      have htlt : t < 4 * k * k := Nat.lt_of_not_ge hlt
      have hpair : t / k < 4 * k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm k (4 * k)]; exact htlt)
      have hle : 2 * (t / k) + 2 ≤ 8 * k := by
        have h1 : 2 * (t / k + 1) ≤ 2 * (4 * k) := Nat.mul_le_mul_left 2 hpair
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at h1
        exact h1
      dsimp only
      split
      · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) (Nat.le_trans hle (Nat.le_succ _))
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hle (Nat.le_succ _))

theorem hstarZ_lt (k t : Nat) (_hk : 3 ≤ k) : hstarZ k t < 8 * k + 1 := by
  unfold hstarZ; split <;> exact Nat.mod_lt _ (Nat.zero_lt_succ (8 * k))

def hstarPt (k : Nat) (hk : 3 ≤ k) (t : Fin (hstarM k)) : Fin (8 * k + 1) × Fin (8 * k + 1) :=
  (⟨hstarY k t.val, hstarY_lt k t.val hk t.isLt⟩, ⟨hstarZ k t.val, hstarZ_lt k t.val hk⟩)

/-- Exact 1-coordinate Baumert pullback `Fin (p + 2) → Fin p`:
`0 ↦ 0`, `1 ↦ 1`, `2 ↦ 0`, `3 ↦ 1`, `x ≥ 4 ↦ x - 2`. -/
def pull1 (p : Nat) (hp : 2 ≤ p) (x : Fin (p + 2)) : Fin p :=
  if h : x.val < 2 then ⟨x.val, Nat.lt_of_lt_of_le h hp⟩
  else ⟨x.val - 2, Nat.sub_lt_right_of_lt_add (Nat.le_of_not_lt h) x.isLt⟩

/-- Coordinatewise Baumert pullback `C_{p+2}^{⊠ d} → C_p^{⊠ d}`. -/
def pullVec (p d : Nat) (hp : 2 ≤ p) (x : Fin d → Fin (p + 2)) : Fin d → Fin p :=
  fun i => pull1 p hp (x i)

end
end ZeroErrorFrontier.CosetQuotient

namespace ZeroErrorFrontier.SeparationCalculus

open ZeroErrorFrontier.GraphCore

@[expose] public section

/-- The seven letters of the rich-port separation calculus. -/
inductive Letter : Type
  | B | N | A | D | O | H | V
  deriving DecidableEq, Repr

def letterIdx : Letter → Fin 7
  | .B => ⟨0, Nat.zero_lt_succ 6⟩
  | .N => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 5)⟩
  | .A => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 4))⟩
  | .D => ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3)))⟩
  | .O => ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))))⟩
  | .H => ⟨5, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))⟩
  | .V => ⟨6, Nat.lt_succ_self 6⟩

/-- Symmetric irreflexive separation table (`sep a b = true` iff `F_a` and `F_b` have no
conflicting pair of vertices). -/
def Letter.sep : Letter → Letter → Bool
  | .B, .O => true | .B, .H => true | .B, .V => true
  | .N, .A => true | .N, .D => true | .N, .O => true | .N, .H => true | .N, .V => true
  | .A, .N => true | .A, .D => true | .A, .H => true
  | .D, .N => true | .D, .A => true | .D, .V => true
  | .O, .B => true | .O, .N => true
  | .H, .B => true | .H, .N => true | .H, .A => true
  | .V, .B => true | .V, .N => true | .V, .D => true
  | _, _ => false

theorem Letter.sep_symm (a b : Letter) : Letter.sep a b = Letter.sep b a := by
  cases a <;> cases b <;> rfl

/-- The confusion graph `G₇ = complement(Letter.sep)` on `Letter`: two distinct letters are
adjacent in `G₇` iff `Letter.sep a b = false`. -/
def G7 : FinGraph Letter where
  adj a b := a ≠ b ∧ Letter.sep a b = false
  symm := fun ⟨hne, hf⟩ => ⟨hne.symm, by rw [Letter.sep_symm]; exact hf⟩
  irrefl := fun ⟨hne, _⟩ => hne rfl

/-- Explicit induced chordless 5-cycle embedding `C₅ ↪ G₇`: `B - A - V - H - D - B`. -/
def c5EmbedG7 : Fin 5 → Letter
  | ⟨0, _⟩ => .B
  | ⟨1, _⟩ => .A
  | ⟨2, _⟩ => .V
  | ⟨3, _⟩ => .H
  | ⟨4, _⟩ => .D

/-- 3-clique coloring `G₇ → Fin 3`: `{B, N} ↦ 0`, `{A, V} ↦ 1`, `{D, O, H} ↦ 2`. -/
def g7CliqueColor : Letter → Fin 3
  | .B => ⟨0, Nat.zero_lt_succ 2⟩ | .N => ⟨0, Nat.zero_lt_succ 2⟩
  | .A => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ | .V => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  | .D => ⟨2, Nat.lt_succ_self 2⟩ | .O => ⟨2, Nat.lt_succ_self 2⟩ | .H => ⟨2, Nat.lt_succ_self 2⟩

def prodNat : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 1
  | k + 1, f => prodNat k (fun i => f i.castSucc) * f (Fin.last k)

/-- A zero-Mathlib realization of an arbitrary finite separation system `(Σ, sep)` in a graph `G`:
each letter `a : Σ` maps to an independent set of size `sz a` via `emb a : Fin (sz a) → V`,
such that separated letters (`sep a b = true`) never conflict. -/
structure SepRealisation (Sym : Type) (sep : Sym → Sym → Bool) {V : Type} (G : FinGraph V) where
  sz : Sym → Nat
  emb : (a : Sym) → Fin (sz a) → V
  indep : ∀ a (i j : Fin (sz a)), i ≠ j → ¬ conflict G (emb a i) (emb a j)
  sep_ok : ∀ a b, sep a b = true → ∀ (i : Fin (sz a)) (j : Fin (sz b)),
    ¬ conflict G (emb a i) (emb b j)

/-- Helper: disjoint union embedding of a `List` of product-tuples into `V`, summing sizes! -/
def sumListSizes {α : Type} (L : List α) (sz : α → Nat) : Nat :=
  match L with
  | [] => 0
  | x :: xs => sz x + sumListSizes xs sz

def mk2 (a b : Letter) : Fin 2 → Letter
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b

def mk3 (a b c : Letter) : Fin 3 → Letter
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c

def mk4 (a b c d : Letter) (i : Fin 4) : Letter :=
  Nat.casesOn i.val a fun m =>
    Nat.casesOn m b fun m =>
      Nat.casesOn m c fun _ => d

def sep2B (u v : Fin 2 → Letter) : Bool :=
  Letter.sep (u ⟨0, Nat.zero_lt_succ 1⟩) (v ⟨0, Nat.zero_lt_succ 1⟩) ||
  Letter.sep (u ⟨1, Nat.lt_succ_self 1⟩) (v ⟨1, Nat.lt_succ_self 1⟩)

def sep3B (u v : Fin 3 → Letter) : Bool :=
  Letter.sep (u ⟨0, Nat.zero_lt_succ 2⟩) (v ⟨0, Nat.zero_lt_succ 2⟩) ||
  Letter.sep (u ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) (v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) ||
  Letter.sep (u ⟨2, Nat.lt_succ_self 2⟩) (v ⟨2, Nat.lt_succ_self 2⟩)

def sep4B (u v : Fin 4 → Letter) : Bool :=
  Letter.sep (u ⟨0, Nat.zero_lt_succ 3⟩) (v ⟨0, Nat.zero_lt_succ 3⟩) ||
  Letter.sep (u ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩) (v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩) ||
  Letter.sep (u ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩) (v ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩) ||
  Letter.sep (u ⟨3, Nat.lt_succ_self 3⟩) (v ⟨3, Nat.lt_succ_self 3⟩)

/-- Fast boolean pairwise checker for pure-kernel `decide` verification! -/
def checkPairwiseB {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (p x) && checkPairwiseB p xs

def checkCrossB {α : Type} (p : α → α → Bool) (L1 L2 : List α) : Bool :=
  L1.all (fun x => L2.all (fun y => p x y))

/-- Arity-2 Gao squaring substitution `T2a` (20 words). -/
def tblT2a : Letter → List (Fin 2 → Letter)
  | .B => [mk2 .B .B, mk2 .H .D, mk2 .V .A, mk2 .D .V, mk2 .A .H]
  | .N => [mk2 .N .N, mk2 .A .A, mk2 .A .D, mk2 .D .A, mk2 .D .D]
  | .A => [mk2 .A .N, mk2 .N .D]
  | .D => [mk2 .D .N, mk2 .N .A]
  | .O => [mk2 .O .N, mk2 .N .O]
  | .H => [mk2 .H .N, mk2 .N .V]
  | .V => [mk2 .V .N, mk2 .N .H]

/-- Arity-3 substitution `T3c` (48 words). -/
def tblT3c : Letter → List (Fin 3 → Letter)
  | .B => [mk3 .A .B .V, mk3 .A .H .H, mk3 .A .V .A, mk3 .B .B .B, mk3 .D .A .H, mk3 .D .H .A, mk3 .D .N .H,
           mk3 .H .A .A, mk3 .H .A .N, mk3 .H .H .H, mk3 .N .H .D, mk3 .N .V .A, mk3 .V .A .D, mk3 .V .D .B]
  | .N => [mk3 .A .A .D, mk3 .A .D .A, mk3 .B .H .D, mk3 .D .A .B, mk3 .D .B .H, mk3 .H .H .A, mk3 .H .V .H,
           mk3 .N .N .N, mk3 .V .A .A, mk3 .V .D .H]
  | .A => [mk3 .A .B .N, mk3 .A .N .D, mk3 .B .N .A, mk3 .B .V .V, mk3 .H .D .N, mk3 .N .A .B, mk3 .N .D .A,
           mk3 .V .N .V, mk3 .V .V .N]
  | .D => [mk3 .D .N .N, mk3 .N .D .N, mk3 .N .N .D]
  | .O => []
  | .H => [mk3 .B .H .N, mk3 .H .N .B, mk3 .N .B .H]
  | .V => [mk3 .A .V .N, mk3 .D .H .N, mk3 .H .N .A, mk3 .N .A .H, mk3 .N .D .V, mk3 .N .N .V, mk3 .N .V .N,
           mk3 .V .N .D, mk3 .V .N .N]

/-- Arity-3 substitution `T3e` (53 words). -/
def tblT3e : Letter → List (Fin 3 → Letter)
  | .B => [mk3 .A .H .N, mk3 .B .A .H, mk3 .B .B .B, mk3 .B .D .V, mk3 .B .H .D, mk3 .B .V .A, mk3 .D .V .N,
           mk3 .H .D .N, mk3 .H .N .A, mk3 .V .A .N, mk3 .V .N .D]
  | .N => [mk3 .A .A .N, mk3 .A .H .N, mk3 .D .A .N, mk3 .D .D .N, mk3 .H .N .A, mk3 .N .A .A, mk3 .N .A .D,
           mk3 .N .D .A, mk3 .N .D .D, mk3 .N .N .N]
  | .A => [mk3 .A .A .A, mk3 .A .A .D, mk3 .A .D .A, mk3 .A .D .D, mk3 .A .N .N, mk3 .B .N .A, mk3 .H .N .D,
           mk3 .N .A .N]
  | .D => [mk3 .A .N .D, mk3 .D .A .A, mk3 .D .A .D, mk3 .D .D .A, mk3 .D .D .D, mk3 .D .N .N, mk3 .N .D .N,
           mk3 .N .N .D]
  | .O => []
  | .H => [mk3 .B .N .H, mk3 .H .A .A, mk3 .H .A .D, mk3 .H .D .D, mk3 .H .H .A, mk3 .H .N .N, mk3 .N .H .N]
  | .V => [mk3 .A .N .V, mk3 .D .N .H, mk3 .N .N .V, mk3 .N .V .N, mk3 .V .A .A, mk3 .V .A .D, mk3 .V .D .A,
           mk3 .V .D .D, mk3 .V .N .N]

/-- Arity-4 terminal code `C4a` (49 words). -/
def codeC4a : List (Fin 4 → Letter) :=
  [mk4 .B .B .B .B, mk4 .B .N .V .B, mk4 .B .A .H .B, mk4 .B .D .V .B, mk4 .B .H .N .B, mk4 .B .H .D .B,
   mk4 .B .V .A .B, mk4 .N .B .B .V, mk4 .N .N .V .H, mk4 .N .A .V .H, mk4 .N .D .H .H, mk4 .N .H .N .H,
   mk4 .N .H .A .H, mk4 .N .V .D .V, mk4 .A .B .B .V, mk4 .A .N .H .H, mk4 .A .A .V .H, mk4 .A .D .H .H,
   mk4 .A .H .A .H, mk4 .A .V .N .H, mk4 .A .V .D .H, mk4 .D .B .B .H, mk4 .D .N .V .V, mk4 .D .A .V .V,
   mk4 .D .D .H .V, mk4 .D .H .N .V, mk4 .D .H .A .V, mk4 .D .V .D .V, mk4 .H .B .B .A, mk4 .H .N .V .D,
   mk4 .H .A .H .D, mk4 .H .A .V .N, mk4 .H .D .H .N, mk4 .H .D .V .D, mk4 .H .H .N .N, mk4 .H .H .N .D,
   mk4 .H .H .A .N, mk4 .H .H .D .D, mk4 .H .V .A .D, mk4 .H .V .D .N, mk4 .V .B .B .N, mk4 .V .B .B .D,
   mk4 .V .N .V .N, mk4 .V .N .V .A, mk4 .V .A .H .A, mk4 .V .D .V .A, mk4 .V .H .D .A, mk4 .V .V .N .A,
   mk4 .V .V .A .A]

/-- Arity-4 terminal code `C4b` (57 words). -/
def codeC4b : List (Fin 4 → Letter) :=
  [mk4 .A .A .A .V, mk4 .A .A .N .V, mk4 .A .B .H .A, mk4 .A .H .A .A, mk4 .A .H .A .N, mk4 .A .H .N .A,
   mk4 .A .H .N .N, mk4 .A .N .A .V, mk4 .A .N .D .H, mk4 .A .N .H .N, mk4 .A .N .N .H, mk4 .A .V .D .B,
   mk4 .B .A .D .H, mk4 .B .A .V .N, mk4 .B .B .B .B, mk4 .B .B .V .D, mk4 .B .D .B .H, mk4 .B .D .H .N,
   mk4 .B .H .H .H, mk4 .B .V .A .D, mk4 .B .V .N .D, mk4 .D .A .V .A, mk4 .D .H .H .A, mk4 .D .N .B .V,
   mk4 .D .N .V .A, mk4 .D .N .V .N, mk4 .D .V .B .A, mk4 .D .V .B .N, mk4 .H .A .B .H, mk4 .H .B .D .B,
   mk4 .H .B .V .H, mk4 .H .D .A .B, mk4 .H .D .N .B, mk4 .H .N .N .D, mk4 .H .V .H .D, mk4 .H .V .H .N,
   mk4 .N .A .A .V, mk4 .N .A .N .V, mk4 .N .B .H .A, mk4 .N .H .A .N, mk4 .N .H .B .A, mk4 .N .N .A .V,
   mk4 .N .N .D .H, mk4 .N .N .N .V, mk4 .N .N .V .N, mk4 .N .V .D .N, mk4 .N .V .H .A, mk4 .N .V .N .N,
   mk4 .V .A .A .B, mk4 .V .A .N .B, mk4 .V .D .D .H, mk4 .V .H .A .H, mk4 .V .H .N .H, mk4 .V .N .A .B,
   mk4 .V .N .N .A, mk4 .V .N .N .N, mk4 .V .V .H .V]

end
end ZeroErrorFrontier.SeparationCalculus

namespace ZeroErrorFrontier.HaemersParadox

open ZeroErrorFrontier.GraphCore

@[expose] public section

/-- Exact pair index `Fin 15 → Fin 6 × Fin 6` for the `c_{ij}` lines (`0 ≤ i < j < 6`). -/
def cPair : Nat → Nat × Nat
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (1, 4) | 8 => (1, 5)
  | 9 => (2, 3) | 10 => (2, 4) | 11 => (2, 5)
  | 12 => (3, 4) | 13 => (3, 5)
  | _ => (4, 5)

/-- Intersection graph of the 27 lines on a cubic surface: `G₂₇ᶜ = SRG(27, 10, 1, 5)`. -/
def schlafliCompAdjB (u v : Fin 27) : Bool :=
  if u = v then false
  else if u.val < 6 then
    if v.val < 6 then false
    else if v.val < 12 then u.val != v.val - 6
    else let p := cPair (v.val - 12); u.val == p.1 || u.val == p.2
  else if u.val < 12 then
    if v.val < 6 then u.val - 6 != v.val
    else if v.val < 12 then false
    else let p := cPair (v.val - 12); u.val - 6 == p.1 || u.val - 6 == p.2
  else
    let pu := cPair (u.val - 12)
    if v.val < 6 then v.val == pu.1 || v.val == pu.2
    else if v.val < 12 then v.val - 6 == pu.1 || v.val - 6 == pu.2
    else
      let pv := cPair (v.val - 12)
      pu.1 != pv.1 && pu.1 != pv.2 && pu.2 != pv.1 && pu.2 != pv.2

theorem schlafliCompAdjB_symm (u v : Fin 27) :
    schlafliCompAdjB u v = schlafliCompAdjB v u := by
  revert u v; decide

theorem schlafliCompAdjB_irrefl (u : Fin 27) : schlafliCompAdjB u u = false := by
  revert u; decide

/-- The Schläfli complement `G₂₇ᶜ = SRG(27, 10, 1, 5)`. -/
def schlafliComp : FinGraph (Fin 27) where
  adj u v := schlafliCompAdjB u v = true
  symm := fun {u v} h => by rw [schlafliCompAdjB_symm]; exact h
  irrefl := fun {u} h => by rw [schlafliCompAdjB_irrefl] at h; exact Bool.noConfusion h

/-- The Schläfli graph `G₂₇ = SRG(27, 16, 10, 8)`. -/
def schlafliGraph : FinGraph (Fin 27) where
  adj u v := u ≠ v ∧ schlafliCompAdjB u v = false
  symm := fun {u v} ⟨hne, hf⟩ => ⟨hne.symm, by rw [schlafliCompAdjB_symm]; exact hf⟩
  irrefl := fun {u} ⟨hne, _⟩ => hne rfl

end
end ZeroErrorFrontier.HaemersParadox

namespace Challenge

open ZeroErrorFrontier.GraphCore
open ZeroErrorFrontier.CosetQuotient
open ZeroErrorFrontier.SeparationCalculus
open ZeroErrorFrontier.HaemersParadox

@[expose] public section

abbrev T1aStmt : Prop :=
  (∀ (n M : Nat), 9 ≤ n →
    HasIndepSetOfSize (qGraphHBPZ n) M →
    HasIndepSetOfSize (strongPow (cycleGraph n) 4) (M * (n * n))) ∧
  (∀ (n M : Nat), 15 ≤ n →
    HasIndepSetOfSize (qGraphHStar n) M →
    HasIndepSetOfSize (strongPow (cycleGraph n) 4) (M * (n * n)))

abbrev T1bStmt : Prop :=
  (∀ n : Nat, 4 ≤ n → AlphaLe (qGraphHBPZ n) ((n * (n / 4)) / 4)) ∧
  (∀ n : Nat, 8 ≤ n → AlphaLe (qGraphHStar n) ((n * (n / 8)) / 2))

abbrev T1cStmt : Prop :=
  (∀ (n : Nat) (hn : 9 ≤ n) (q : Fin n × Fin n) (u v : Fin n) (e0 e1 e2 e3 : Int),
    -1 ≤ e0 → e0 ≤ 1 → -1 ≤ e1 → e1 ≤ 1 → -1 ≤ e2 → e2 ≤ 1 → -1 ≤ e3 → e3 ≤ 1 →
    (e3 - 2 * e0 = 1 ∨ e3 - 2 * e0 = -1) →
    let p0 := liftHBPZ n (pos_of_ge_nine hn) q u v
    let p1 : Fin 4 → Fin n := fun i =>
      let ev : Int := match i with | ⟨0,_⟩ => e0 | ⟨1,_⟩ => e1 | ⟨2,_⟩ => e2 | ⟨3,_⟩ => e3
      ⟨(((p0 i).val : Int) + ev + n).toNat % n, Nat.mod_lt _ (pos_of_ge_nine hn)⟩
    ∃ u' : Fin n, u' ≠ u ∧
      conflict (strongPow (cycleGraph n) 4) p1 (liftHBPZ n (pos_of_ge_nine hn) q u' v)) ∧
  (∀ (n : Nat) (hn : 15 ≤ n) (q : Fin n × Fin n) (u v u' v' : Fin n) (s : Int),
    (s = 1 ∨ s = -1) →
    let p1 : Fin 4 → Fin n := fun i =>
      match i with
      | ⟨0,_⟩ => u
      | ⟨1,_⟩ => v
      | ⟨2,_⟩ => ⟨((q.1.val : Int) + s + n).toNat % n, Nat.mod_lt _ (pos_of_ge_fifteen hn)⟩
      | ⟨3,_⟩ => ⟨(2 * u.val + 4 * v.val + q.2.val) % n, Nat.mod_lt _ (pos_of_ge_fifteen hn)⟩
    conflict (strongPow (cycleGraph n) 4) p1 (liftHStar n (pos_of_ge_fifteen hn) q u' v') →
    u' = u ∧ v' = v) ∧
  (ballSizeHStar 19 = 45 ∧ ballSizeHBPZ 19 = 49 ∧
   ballSizeHStar 21 = 45 ∧ ballSizeHBPZ 21 = 49 ∧
   ballSizeHStar 23 = 45 ∧ ballSizeHBPZ 23 = 49 ∧
   ballSizeHStar 25 = 45 ∧ ballSizeHBPZ 25 = 49)

abbrev T1dStmt : Prop :=
  ∀ (m : Nat), 5 ≤ m → (m % 4 = 0 ∨ m % 4 = 1) →
    let n := 4 * m + 1
    let M := helicalM m
    M = (n * (n / 4)) / 4 ∧
    HasIndepSetOfSize (qGraphHBPZ n) M ∧
    HasIndepSetOfSize (strongPow (cycleGraph n) 4) (M * (n * n))

abbrev T1eStmt : Prop :=
  ∀ (k : Nat) (hk : 3 ≤ k),
    let n := 8 * k + 1
    let M := hstarM k
    M = (n * (n / 8)) / 2 ∧
    HasIndepSetOfSize (qGraphHStar n) M ∧
    HasIndepSetOfSize (strongPow (cycleGraph n) 4) (M * (n * n)) ∧
    (k % 2 = 1 →
      let p0 : Fin n × Fin n := (⟨0, Nat.zero_lt_succ (8 * k)⟩, ⟨0, Nat.zero_lt_succ (8 * k)⟩)
      let p1 : Fin n × Fin n := (⟨n - 1, Nat.sub_lt (Nat.zero_lt_succ (8 * k)) (Nat.zero_lt_succ 0)⟩, ⟨0, Nat.zero_lt_succ (8 * k)⟩)
      let Xq : Fin M → Fin n × Fin n := fun t =>
        let pt := hstarPt k hk t
        (⟨(pt.1.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_succ (8 * k))⟩,
         ⟨(pt.2.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_succ (8 * k))⟩)
      hstarPt k hk ⟨0, hstarM_pos k hk⟩ = p0 ∧
      (∀ t : Fin M, conflict (qGraphHStar n) p1 (hstarPt k hk t) ↔ t.val = 0) ∧
      (∀ t : Fin M, conflict (qGraphHStar n) p0 (Xq t) ↔ t.val = 0) ∧
      (∀ t : Fin M, conflict (qGraphHStar n) p1 (Xq t) ↔ t.val = 4 * k * k - (k / 2 + 1)) ∧
      (0 ≠ 4 * k * k - (k / 2 + 1)))

abbrev T1fStmt : Prop :=
  ∀ (p d : Nat) (hp : 5 ≤ p),
    (∀ u v : Fin d → Fin (p + 2),
      conflict (strongPow (cycleGraph (p + 2)) d) u v →
      conflict (strongPow (cycleGraph p) d) (pullVec p d (Nat.le_trans (Nat.le_add_right 2 3) hp) u) (pullVec p d (Nat.le_trans (Nat.le_add_right 2 3) hp) v) ∧
      (pullVec p d (Nat.le_trans (Nat.le_add_right 2 3) hp) u = pullVec p d (Nat.le_trans (Nat.le_add_right 2 3) hp) v → u = v)) ∧
    (∀ (P : (Fin d → Fin p) → Prop),
      (∀ a b, P a → P b → conflict (strongPow (cycleGraph p) d) a b → a = b) →
      (∀ u v, P (pullVec p d (Nat.le_trans (Nat.le_add_right 2 3) hp) u) → P (pullVec p d (Nat.le_trans (Nat.le_add_right 2 3) hp) v) →
        conflict (strongPow (cycleGraph (p + 2)) d) u v → u = v))

abbrev T2aStmt : Prop :=
  ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 25) 144) M ∧
    12344196091426841 ^ 144 ≤ M * (10 ^ 15) ^ 144

abbrev T2bStmt : Prop :=
  ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 27) 2048) M ∧
    13319390984674515 ^ 2048 ≤ M * (10 ^ 15) ^ 2048

abbrev T2cStmt : Prop :=
  HasIndepSetOfSize (strongPow (cycleGraph 29) 4) 42050 ∧
  14319949949077991 ^ 4 ≤ 42050 * (10 ^ 15) ^ 4

abbrev T2dStmt : Prop :=
  ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 31) 2048) M ∧
    15308776193986504 ^ 2048 ≤ M * (10 ^ 15) ^ 2048

abbrev T3aStmt : Prop :=
  (∀ i j : Fin 5, (cycleGraph 5).adj i j ↔ G7.adj (c5EmbedG7 i) (c5EmbedG7 j)) ∧
  HasIndepSetOfSize G7 3 ∧
  (∀ d : Nat, AlphaLe (strongPow G7 d) (3 ^ d))

abbrev T3bStmt : Prop :=
  ∀ {V : Type} (G : FinGraph V) (w : V → Nat) (m D : Nat), 0 < m →
    ∀ (inC : Nat → V → Bool) (y : Nat → Nat),
      (∀ j, j < m → ∀ u v : V, inC j u = true → inC j v = true → conflict G u v) →
      (∀ v : V, D * w v ≤ sumNat m (fun j => if inC j v then y j else 0)) →
      ∀ (k N : Nat) (f : Fin N → (Fin k → V)),
        (∀ i j : Fin N, i ≠ j → ¬ conflict (strongPow G k) (f i) (f j)) →
        D ^ k * sumNat N (fun i => if hi : i < N then prodNat k (fun t => w (f ⟨i, hi⟩ t)) else 0) ≤
        (sumNat m y) ^ k

abbrev T3cStmt : Prop :=
  (∀ (c : Letter), checkPairwiseB sep2B (tblT2a c) = true ∧
                   checkPairwiseB sep3B (tblT3c c) = true ∧
                   checkPairwiseB sep3B (tblT3e c) = true) ∧
  (∀ (c₁ c₂ : Letter), Letter.sep c₁ c₂ = true →
    checkCrossB sep2B (tblT2a c₁) (tblT2a c₂) = true ∧
    checkCrossB sep3B (tblT3c c₁) (tblT3c c₂) = true ∧
    checkCrossB sep3B (tblT3e c₁) (tblT3e c₂) = true) ∧
  (checkPairwiseB sep4B codeC4a = true ∧ checkPairwiseB sep4B codeC4b = true) ∧
  (∀ (Sym1 Sym2 SymP V₁ V₂ : Type)
     (sep₁ : Sym1 → Sym1 → Bool) (sep₂ : Sym2 → Sym2 → Bool) (sep' : SymP → SymP → Bool)
     (G₁ : FinGraph V₁) (G₂ : FinGraph V₂)
     (R₁ : SepRealisation Sym1 sep₁ G₁) (R₂ : SepRealisation Sym2 sep₂ G₂)
     (T : SymP → List (Sym1 × Sym2)),
     (∀ c, (T c).Pairwise (fun p q => sep₁ p.1 q.1 = true ∨ sep₂ p.2 q.2 = true)) →
     (∀ c₁ c₂, sep' c₁ c₂ = true → ∀ p ∈ T c₁, ∀ q ∈ T c₂, sep₁ p.1 q.1 = true ∨ sep₂ p.2 q.2 = true) →
     ∃ R' : SepRealisation SymP sep' (strongProd G₁ G₂),
       ∀ c, R'.sz c = sumListSizes (T c) (fun p => R₁.sz p.1 * R₂.sz p.2))

abbrev T4aStmt : Prop :=
  ∀ {F : Type} [SimpleField F] {V : Type} (G : FinGraph V) (r : Nat), 0 < r →
    ∀ (L : V → Nat → F) (R : Nat → V → F),
      (∀ v : V, sumF r (fun k => SimpleField.mul (L v k) (R k v)) ≠ SimpleField.zero) →
      (∀ u v : V, ¬ conflict G u v → sumF r (fun k => SimpleField.mul (L u k) (R k v)) = SimpleField.zero) →
      ∀ d : Nat, AlphaLe (strongPow G d) (r ^ d)

abbrev T4bStmt : Prop :=
  ∀ {V : Type} (G : FinGraph V) (m : Nat), 0 < m →
    ∀ (w : V → Nat → Int) (h : Nat → Int) (D H s : Int), 0 < D → 0 ≤ s →
      (∀ v : V, sumInt m (fun k => w v k * w v k) = D) →
      (sumInt m (fun k => h k * h k) = H) →
      (∀ v : V, s ≤ (sumInt m (fun k => h k * w v k)) * (sumInt m (fun k => h k * w v k))) →
      (∀ u v : V, ¬ conflict G u v → sumInt m (fun k => w u k * w v k) = 0) →
      ∀ (d N : Nat), HasIndepSetOfSize (strongPow G d) N → (N : Int) * s ^ d ≤ (H * D) ^ d

abbrev T4cStmt : Prop :=
  HasIndepSetOfSize (strongPow (cycleGraph 5) 2) 5 ∧
  ∀ (d N : Nat), HasIndepSetOfSize (strongPow (cycleGraph 5) d) N → N * N ≤ 5 ^ d

abbrev T4dStmt : Prop :=
  (∀ d : Nat, AlphaLe (strongPow schlafliGraph d) (3 ^ d)) ∧
  (∀ d : Nat, AlphaLe (strongPow schlafliComp d) (7 ^ d)) ∧
  HasIndepSetOfSize (strongProd schlafliGraph schlafliComp) 27 ∧
  3 * 7 < 27

abbrev AllFrontierTheoremsStmt : Prop :=
  T1aStmt ∧ T1bStmt ∧ T1cStmt ∧ T1dStmt ∧ T1eStmt ∧ T1fStmt ∧
  T2aStmt ∧ T2bStmt ∧ T2cStmt ∧ T2dStmt ∧
  T3aStmt ∧ T3bStmt ∧ T3cStmt ∧
  T4aStmt ∧ T4bStmt ∧ T4cStmt ∧ T4dStmt

end
end Challenge

namespace ZeroErrorFrontier.Palomar

open Challenge

public theorem prove_t1a : T1aStmt := by sorry
public theorem prove_t1b : T1bStmt := by sorry
public theorem prove_t1c : T1cStmt := by sorry
public theorem prove_t1d : T1dStmt := by sorry
public theorem prove_t1e : T1eStmt := by sorry
public theorem prove_t1f : T1fStmt := by sorry
public theorem prove_t2a : T2aStmt := by sorry
public theorem prove_t2b : T2bStmt := by sorry
public theorem prove_t2c : T2cStmt := by sorry
public theorem prove_t2d : T2dStmt := by sorry
public theorem prove_t3a : T3aStmt := by sorry
public theorem prove_t3b : T3bStmt := by sorry
public theorem prove_t3c : T3cStmt := by sorry
public theorem prove_t4a : T4aStmt := by sorry
public theorem prove_t4b : T4bStmt := by sorry
public theorem prove_t4c : T4cStmt := by sorry
public theorem prove_t4d : T4dStmt := by sorry
public theorem prove_all_frontier_theorems : AllFrontierTheoremsStmt := by sorry

end ZeroErrorFrontier.Palomar
