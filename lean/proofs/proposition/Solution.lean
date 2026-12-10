import Target

/-!
Biseparable overlap inequality with the GHZ projector.

Write `φ = u ⊗ v` across the cut `A | Aᶜ`, and put `a j = u(j…j)` and `b k = v(k…k)`.
The GHZ side equals `|∑ j, a j * b j|²`. By Cauchy–Schwarz this is at most
`∑ j, ∑ k, |a j|² |b k|²`. The word that is `j` on `A` and `k` off `A` carries the
amplitude `a j * b k` and uses at most two symbols. Different pairs `(j, k)` give
different words, because both `A` and its complement are nonempty. So the double
sum is part of `⟨φ, P φ⟩`.
-/

/-- The word `j…j` that repeats one symbol. -/
def gz_cw {n d : ℕ} (j : Fin d) : Word n d := fun _ => j

/-- The word that is `j` on `A` and `k` off `A`. -/
def gz_w {n d : ℕ} (A : Finset (Fin n)) (j k : Fin d) : Word n d :=
  fun i => if i ∈ A then j else k

theorem gz_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem gz_expP {n d : ℕ} (φ : Vec n d) :
    expect (Pop n d) φ = ∑ x, (if (Finset.univ.image x).card ≤ 2 then ‖φ x‖ ^ 2 else 0) := by
  unfold expect ip Pop
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Matrix.mulVec_diagonal]
  split_ifs
  · rw [one_mul, gz_re]
  · simp

theorem gz_expG {n d : ℕ} (φ : Vec n d) : expect (Gop n d) φ = ‖ip (ghz n d) φ‖ ^ 2 := by
  have h1 : Matrix.mulVec (Gop n d) φ = fun x => ghz n d x * ip (ghz n d) φ := by
    funext x
    simp only [Gop, Matrix.mulVec, dotProduct, Matrix.of_apply, ip, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  have h2 : ip φ (fun x => ghz n d x * ip (ghz n d) φ)
      = star (ip (ghz n d) φ) * ip (ghz n d) φ := by
    simp only [ip, star_sum, star_mul', star_star, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  unfold expect
  rw [h1, h2, gz_re]

theorem gz_ip {n d : ℕ} (i0 : Fin n) (φ : Vec n d) :
    ip (ghz n d) φ = ((1 / Real.sqrt d : ℝ) : ℂ) * ∑ j : Fin d, φ (gz_cw j) := by
  have hinj : ∀ j j' : Fin d, (gz_cw (n := n) j = gz_cw j') ↔ j = j' := by
    intro j j'
    constructor
    · intro h
      exact congrFun h i0
    · intro h
      rw [h]
  have hx : ∀ x : Word n d, star (ghz n d x) * φ x
      = ∑ j : Fin d, (if x = gz_cw j then ((1 / Real.sqrt d : ℝ) : ℂ) * φ x else 0) := by
    intro x
    simp only [ghz]
    by_cases h : ∃ j : Fin d, ∀ i, x i = j
    · rw [if_pos h]
      obtain ⟨j, hj⟩ := h
      have hxj : x = gz_cw j := funext hj
      subst hxj
      simp only [hinj, Finset.sum_ite_eq, Finset.mem_univ, if_true, Complex.star_def,
        Complex.conj_ofReal]
    · rw [if_neg h, star_zero, zero_mul]
      exact (Finset.sum_eq_zero
        (fun j _ => if_neg (fun hxj => h ⟨j, fun i => congrFun hxj i⟩))).symm
  unfold ip
  simp only [hx]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.mul_sum]

theorem wishpool_solution : wishpool_target_prop := by
  intro n d φ hbi _hunit
  obtain ⟨A, hAne, hAuniv, u, v, hu, hv, hφ⟩ := hbi
  obtain ⟨i0, hi0⟩ := hAne
  have hi1 : ∃ i1, i1 ∉ A := by
    by_contra hc
    apply hAuniv
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hi
    exact hc ⟨i, hi⟩
  obtain ⟨i1, hi1⟩ := hi1
  have hnn : ∀ x : Word n d,
      0 ≤ (if (Finset.univ.image x).card ≤ 2 then ‖φ x‖ ^ 2 else 0) :=
    fun x => ite_nonneg (by positivity) le_rfl
  rw [gz_expG, gz_expP, gz_ip i0]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp only [Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg (fun x _ => hnn x)
  · have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have hφc : ∀ j : Fin d, φ (gz_cw j) = u (gz_cw j) * v (gz_cw j) := fun j => hφ _
    have hφw : ∀ j k : Fin d, φ (gz_w A j k) = u (gz_cw j) * v (gz_cw k) := by
      intro j k
      rw [hφ]
      congr 1
      · apply hu
        intro i hi
        simp [gz_w, gz_cw, hi]
      · apply hv
        intro i hi
        simp [gz_w, gz_cw, hi]
    have hwinj : Function.Injective (fun p : Fin d × Fin d => gz_w A p.1 p.2) := by
      intro p q h
      have h0 := congrFun h i0
      have h1 := congrFun h i1
      simp only [gz_w, hi0, hi1, if_true, if_false] at h0 h1
      exact Prod.ext h0 h1
    have hcard : ∀ j k : Fin d, (Finset.univ.image (gz_w A j k)).card ≤ 2 := by
      intro j k
      have hsub : Finset.univ.image (gz_w A j k) ⊆ {j, k} := by
        intro y hy
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
        obtain ⟨i, rfl⟩ := hy
        simp only [gz_w]
        split_ifs <;> simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hL : (d : ℝ) * ‖((1 / Real.sqrt d : ℝ) : ℂ) * ∑ j, φ (gz_cw j)‖ ^ 2
        = ‖∑ j, φ (gz_cw j)‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
        Real.sq_sqrt hdpos.le, ← mul_assoc, mul_one_div_cancel hdpos.ne', one_mul]
    have hS : ‖∑ j, φ (gz_cw j)‖ ≤ ∑ j, ‖u (gz_cw j)‖ * ‖v (gz_cw j)‖ := by
      calc ‖∑ j, φ (gz_cw j)‖ ≤ ∑ j, ‖φ (gz_cw j)‖ := norm_sum_le _ _
        _ = ∑ j, ‖u (gz_cw j)‖ * ‖v (gz_cw j)‖ := by simp only [hφc, norm_mul]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => ‖u (gz_cw j)‖) (fun j => ‖v (gz_cw j)‖)
    have hprod : (∑ j, ‖u (gz_cw j)‖ ^ 2) * (∑ k, ‖v (gz_cw k)‖ ^ 2)
        = ∑ p : Fin d × Fin d, ‖φ (gz_w A p.1 p.2)‖ ^ 2 := by
      rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
      dsimp only
      rw [hφw, norm_mul, mul_pow]
    have hinjOn : Set.InjOn (fun p : Fin d × Fin d => gz_w A p.1 p.2)
        (Finset.univ : Finset (Fin d × Fin d)) := by
      intro p _ q _ h
      exact hwinj h
    have himg : ∑ p : Fin d × Fin d, ‖φ (gz_w A p.1 p.2)‖ ^ 2
        = ∑ x ∈ Finset.univ.image (fun p : Fin d × Fin d => gz_w A p.1 p.2),
            (if (Finset.univ.image x).card ≤ 2 then ‖φ x‖ ^ 2 else 0) := by
      rw [Finset.sum_image hinjOn]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [if_pos (hcard p.1 p.2)]
    have hle : ∑ x ∈ Finset.univ.image (fun p : Fin d × Fin d => gz_w A p.1 p.2),
            (if (Finset.univ.image x).card ≤ 2 then ‖φ x‖ ^ 2 else 0)
          ≤ ∑ x, (if (Finset.univ.image x).card ≤ 2 then ‖φ x‖ ^ 2 else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hnn x)
    rw [hL]
    calc ‖∑ j, φ (gz_cw j)‖ ^ 2
        ≤ (∑ j, ‖u (gz_cw j)‖ * ‖v (gz_cw j)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hS 2
      _ ≤ (∑ j, ‖u (gz_cw j)‖ ^ 2) * (∑ k, ‖v (gz_cw k)‖ ^ 2) := hCS
      _ = ∑ p : Fin d × Fin d, ‖φ (gz_w A p.1 p.2)‖ ^ 2 := hprod
      _ = _ := himg
      _ ≤ _ := hle
