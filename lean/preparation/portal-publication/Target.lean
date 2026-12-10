import Mathlib

private abbrev hardin229581Row (q k : ℕ) := Fin k → Fin q

private def hardin229581Horizontal : Finset (Fin 3 × Fin 3) :=
  Finset.univ.image fun j : Fin 2 => (j.castSucc, j.succ)

private def hardin229581Antidiagonal : Finset (Fin 3 × Fin 3) :=
  Finset.univ.image fun j : Fin 2 => (j.succ, j.castSucc)

private def hardin229581BondDefects {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : hardin229581Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

private def hardin229581TailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    hardin229581Row q k → List (hardin229581Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts =>
    hardin229581BondDefects V r t + hardin229581BondDefects H t t +
      hardin229581TailDefects H V t ts

private def hardin229581Defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (hardin229581Row q k) → ℕ
  | [] => 0
  | r :: rs => hardin229581BondDefects H r r + hardin229581TailDefects H V r rs

private abbrev hardin229581CellOrder (n : ℕ) : LinearOrder (Fin n × Fin 3) :=
  LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective

private def hardin229581Canonical {C : Type*} [LT C] {k : ℕ} (A : C → Fin k) : Prop :=
  ∀ i b, b < A i → ∃ j, j < i ∧ A j = b

private def hardin229581Normal {n : ℕ} (A : Fin n × Fin 3 → Fin 3) : Prop :=
  @hardin229581Canonical (Fin n × Fin 3) (hardin229581CellOrder n).toLT 3 A

private instance hardin229581DecidableNormal {n : ℕ}
    (A : Fin n × Fin 3 → Fin 3) : Decidable (hardin229581Normal A) := by
  unfold hardin229581Normal hardin229581Canonical
  change Decidable (∀ (i : Fin n × Fin 3) (b : Fin 3), b < A i →
    ∃ j : Fin n × Fin 3, finProdFinEquiv j < finProdFinEquiv i ∧ A j = b)
  infer_instance

/-- Count the row-major normalized arrays with exactly one monochromatic bond. -/
def hardin229581Count (n : ℕ) : ℕ :=
  (Finset.univ.filter fun A : Fin n × Fin 3 → Fin 3 =>
    hardin229581Defects hardin229581Horizontal hardin229581Antidiagonal
        (List.ofFn fun i j => A (i, j)) = 1 ∧ hardin229581Normal A).card

/-- The OEIS recurrence with the first valid index written as m + 3. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, (hardin229581Count (m + 3) : ℤ) =
    12 * (hardin229581Count (m + 2) : ℤ) - 36 * (hardin229581Count (m + 1) : ℤ)
