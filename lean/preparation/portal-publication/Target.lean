import Mathlib

open Matrix

/-- Computational words of `n` parties with local dimension `d`; the Hilbert
space `(ℂ^d)^{⊗ n}` is identified with `Word n d → ℂ` (note, Section 1). -/
abbrev Word (n d : ℕ) := Fin n → Fin d

/-- Vectors of `𝓗 = (ℂ^d)^{⊗ n}` in the computational basis. -/
abbrev Vec (n d : ℕ) := Word n d → ℂ

/-- Operators on `𝓗`. -/
abbrev Op (n d : ℕ) := Matrix (Word n d) (Word n d) ℂ

/-- Inner product `⟨φ, ψ⟩`, conjugate-linear in the first slot. -/
noncomputable def ip {n d : ℕ} (φ ψ : Vec n d) : ℂ := ∑ x, star (φ x) * ψ x

/-- Unit norm: `‖φ‖ = 1`. -/
def IsUnitVec {n d : ℕ} (φ : Vec n d) : Prop := ∑ x, ‖φ x‖ ^ 2 = 1

/-- Expectation value `Re ⟨ψ, A ψ⟩`. -/
noncomputable def expect {n d : ℕ} (A : Op n d) (ψ : Vec n d) : ℝ :=
  (ip ψ (A *ᵥ ψ)).re

/-- Biseparable vector (note, proof of Lemma 1): there is a nonempty proper cut
`A | Aᶜ` with `φ = u ⊗ v`; encoded as a pointwise product of a function of the
`A`-coordinates and a function of the `Aᶜ`-coordinates. -/
def IsBisep {n d : ℕ} (φ : Vec n d) : Prop :=
  ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧
    ∃ u v : Vec n d,
      (∀ x y : Word n d, (∀ i ∈ A, x i = y i) → u x = u y) ∧
      (∀ x y : Word n d, (∀ i, i ∉ A → x i = y i) → v x = v y) ∧
      ∀ x, φ x = u x * v x

open Classical in
/-- GHZ vector `|g⟩ = d^{-1/2} ∑_j |j⟩^{⊗ n}`. -/
noncomputable def ghz (n d : ℕ) : Vec n d :=
  fun x => if ∃ j : Fin d, ∀ i, x i = j then ((1 / Real.sqrt d : ℝ) : ℂ) else 0

/-- `G = |g⟩⟨g|`. -/
noncomputable def Gop (n d : ℕ) : Op n d :=
  Matrix.of fun x y => ghz n d x * star (ghz n d y)

open Classical in
/-- `P`: diagonal projector onto words containing at most two distinct symbols. -/
noncomputable def Pop (n d : ℕ) : Op n d :=
  Matrix.diagonal fun x => if (Finset.univ.image x).card ≤ 2 then 1 else 0

/-- Lemma 1: for every biseparable unit vector φ, d⟨φ,Gφ⟩ ≤ ⟨φ,Pφ⟩. -/
def wishpool_target_prop : Prop :=
  ∀ n d : ℕ, ∀ φ : Vec n d, IsBisep φ → IsUnitVec φ →
    (d : ℝ) * expect (Gop n d) φ ≤ expect (Pop n d) φ
