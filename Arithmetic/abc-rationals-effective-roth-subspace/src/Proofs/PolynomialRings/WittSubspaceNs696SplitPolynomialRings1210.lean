import Proofs.MatrixLinear.WittSubspaceNs696DefsWittMvpolyPoly
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Split
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

private def polynomialRingsDef_1210 (α : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) : CombinatoricsGraphNs4 fun _ : Fin N => m + 1 :=
  α.filter fun v => ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)

private def polynomialRingsDef_876 (α : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) : CombinatoricsGraphNs4 fun _ : Fin 2 => m + 1 :=
  Finsupp.equivFunOnFinite.symm fun w => α (matrixLinearDef_412 m j₁ j₂ w)

variable {m j₁ j₂}

private theorem polynomial_rings_eq_lem_884 (α : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) (w : ConvexMeasureNs106 fun _ : Fin 2 => m + 1) :
    polynomialRingsDef_876 m j₁ j₂ α w = α (matrixLinearDef_412 m j₁ j₂ w) := rfl

private theorem polynomial_rings_eq_lem_4702 (α β : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    polynomialRingsDef_876 m j₁ j₂ (α + β) = polynomialRingsDef_876 m j₁ j₂ α + polynomialRingsDef_876 m j₁ j₂ β := by
  ext w
  simp only [polynomial_rings_eq_lem_884, Finsupp.coe_add, Pi.add_apply]

private theorem polynomial_rings_eq_zero_lem_414 : polynomialRingsDef_876 m j₁ j₂ (0 : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) = 0 := by
  ext w
  simp only [polynomial_rings_eq_lem_884, Finsupp.coe_zero, Pi.zero_apply]

private theorem polynomial_rings_eq_lem_5326 (α β : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    polynomialRingsDef_1210 m j₁ j₂ (α + β) = polynomialRingsDef_1210 m j₁ j₂ α + polynomialRingsDef_1210 m j₁ j₂ β := by
  unfold polynomialRingsDef_1210
  exact Finsupp.filter_add

private theorem polynomial_rings_eq_zero_lem_210 : polynomialRingsDef_1210 m j₁ j₂ (0 : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) = 0 := by
  unfold polynomialRingsDef_1210
  exact Finsupp.filter_zero _

private theorem polynomial_rings_eq_lem_792 (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) (h : v.1.1 = j₁) :
    matrixLinearDef_412 m j₁ j₂ ⟨(0, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [matrixLinearDef_412, h]) rfl)

private theorem polynomial_rings_eq_lem_3874 (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) (h : v.1.1 = j₂) :
    matrixLinearDef_412 m j₁ j₂ ⟨(1, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [matrixLinearDef_412, h]) rfl)

private theorem polynomial_rings_eq_lem_4548 (w : ConvexMeasureNs106 fun _ : Fin 2 => m + 1) :
    (matrixLinearDef_412 m j₁ j₂ w).1.1 = j₁ ∨ (matrixLinearDef_412 m j₁ j₂ w).1.1 = j₂ := by
  obtain ⟨⟨i, l⟩, hl⟩ := w
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · left; simp [matrixLinearDef_412]
  · right; simp [matrixLinearDef_412]

private theorem inj_eq_lem_258 (h12 : j₁ ≠ j₂) : Function.Injective (matrixLinearDef_412 m j₁
    j₂) := by
  rintro ⟨⟨i, l⟩, hl⟩ ⟨⟨i', l'⟩, hl'⟩ h
  have h1 : ![j₁, j₂] i = ![j₁, j₂] i' := congrArg (fun v => v.1.1) h
  have h2 : l = l' := congrArg (fun v => v.1.2) h
  subst h2
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i <;>
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i' <;>
  first
  | rfl
  | exact absurd (by simpa using h1) h12
  | exact absurd (by simpa using h1.symm) h12

private theorem polynomial_rings_eq_lem_1466 (h12 : j₁ ≠ j₂) (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) (h : v.1.1
    = j₁) (k : ℕ) :
    polynomialRingsDef_876 m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(0, v.1.2), v.2⟩ k := by
  ext w
  rw [polynomial_rings_eq_lem_884]
  by_cases hw : w = ⟨(0, v.1.2), v.2⟩
  · subst hw
    rw [polynomial_rings_eq_lem_792 v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have coeff_ne_zero_of_val_lem : matrixLinearDef_412 m j₁ j₂ w ≠ v := fun e =>
      hw (inj_eq_lem_258 h12 (e.trans (polynomial_rings_eq_lem_792 v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm coeff_ne_zero_of_val_lem)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem polynomial_rings_eq_lem_800 (h12 : j₁ ≠ j₂) (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) (h : v.1.1
    = j₂) (k : ℕ) :
    polynomialRingsDef_876 m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(1, v.1.2), v.2⟩ k := by
  ext w
  rw [polynomial_rings_eq_lem_884]
  by_cases hw : w = ⟨(1, v.1.2), v.2⟩
  · subst hw
    rw [polynomial_rings_eq_lem_3874 v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have coeff_ne_zero_of_val_lem : matrixLinearDef_412 m j₁ j₂ w ≠ v := fun e =>
      hw (inj_eq_lem_258 h12 (e.trans (polynomial_rings_eq_lem_3874 v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm coeff_ne_zero_of_val_lem)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem polynomial_rings_eq_zero_lem_70 (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    polynomialRingsDef_876 m j₁ j₂ (Finsupp.single v k) = 0 := by
  ext w
  have coeff_ne_zero_of_val_lem : matrixLinearDef_412 m j₁ j₂ w ≠ v := fun e => h (by rw [← e]; exact polynomial_rings_eq_lem_4548 w)
  simp [polynomial_rings_eq_lem_884, Finsupp.single_apply, coeff_ne_zero_of_val_lem, Ne.symm coeff_ne_zero_of_val_lem]

private theorem polynomial_rings_eq_zero_lem_304 (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) (h : v.1.1 = j₁ ∨ v.1.1 =
    j₂) (k : ℕ) :
    polynomialRingsDef_1210 m j₁ j₂ (Finsupp.single v k) = 0 := by
  unfold polynomialRingsDef_1210
  exact Finsupp.filter_single_of_neg _ (not_not.mpr h)

private theorem polynomial_rings_eq_lem_3026 (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    polynomialRingsDef_1210 m j₁ j₂ (Finsupp.single v k) = Finsupp.single v k := by
  unfold polynomialRingsDef_1210
  exact Finsupp.filter_single_of_pos _ h

private theorem polynomial_rings_eq_lem_6876 (h12 : j₁ ≠ j₂) {α β : CombinatoricsGraphNs4 fun _ : Fin N => m +
    1}
    (hi : polynomialRingsDef_876 m j₁ j₂ α = polynomialRingsDef_876 m j₁ j₂ β) (ho : polynomialRingsDef_1210 m j₁ j₂ α = polynomialRingsDef_1210 m j₁ j₂
        β) :
    α = β := by
  ext v
  by_cases h1 : v.1.1 = j₁
  · have e : α (matrixLinearDef_412 m j₁ j₂ ⟨(0, v.1.2), v.2⟩) = β (matrixLinearDef_412 m j₁ j₂ ⟨(0, v.1.2),
      v.2⟩) :=
      DFunLike.congr_fun hi ⟨(0, v.1.2), v.2⟩
    rwa [polynomial_rings_eq_lem_792 v h1] at e
  · by_cases h2 : v.1.1 = j₂
    · have e : α (matrixLinearDef_412 m j₁ j₂ ⟨(1, v.1.2), v.2⟩) = β (matrixLinearDef_412 m j₁ j₂ ⟨(1, v.1.2),
        v.2⟩) :=
        DFunLike.congr_fun hi ⟨(1, v.1.2), v.2⟩
      rwa [polynomial_rings_eq_lem_3874 v h2] at e
    · have e := DFunLike.congr_fun ho v
      simpa [polynomialRingsDef_1210, Finsupp.filter_apply, h1, h2] using e
end Split

private theorem polynomial_rings_eq_lem_172 {σ R : Type*} [CommSemiring R] : (monomial (0 : σ →₀ ℕ)
    (1 : R)) = 1 := by
  rw [← C_apply, C_1]

private theorem polynomial_rings_eq_lem_5672 {σ R : Type*} [CommSemiring R] (s s' : σ →₀ ℕ) :
    (monomial (s + s') (1 : R)) = monomial s 1 * monomial s' 1 := by
  rw [monomial_mul, mul_one]

section IsMvpolyPolyLtPred30
variable {N m : ℕ} {j₁ j₂ : Fin N} {K : Type} [Field K]

private theorem polynomial_rings_eq_lem_6468 (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) :
    mvpolyPolyDef_1166 m j₁ j₂ K (X v) = if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩)
      else if v.1.1 = j₂ then C (X ⟨(1, v.1.2), v.2⟩) else X v := by
  simp only [mvpolyPolyDef_1166, aeval_X]

private theorem polynomial_rings_eq_lem_978 (h12 : j₁ ≠ j₂) (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) (k : ℕ) :
    mvpolyPolyDef_1166 m j₁ j₂ K (monomial (Finsupp.single v k) 1) =
      C (monomial (polynomialRingsDef_876 m j₁ j₂ (Finsupp.single v k)) 1) *
        monomial (polynomialRingsDef_1210 m j₁ j₂ (Finsupp.single v k)) 1 := by
  rw [← X_pow_eq_monomial, map_pow, polynomial_rings_eq_lem_6468]
  by_cases h1 : v.1.1 = j₁
  · rw [if_pos h1, polynomial_rings_eq_lem_1466 h12 v h1, polynomial_rings_eq_zero_lem_304 v (Or.inl h1),
      polynomial_rings_eq_lem_172, mul_one, ← map_pow]
    exact congrArg C X_pow_eq_monomial
  · rw [if_neg h1]
    by_cases h2 : v.1.1 = j₂
    · rw [if_pos h2, polynomial_rings_eq_lem_800 h12 v h2, polynomial_rings_eq_zero_lem_304 v (Or.inr h2),
        polynomial_rings_eq_lem_172, mul_one, ← map_pow]
      exact congrArg C X_pow_eq_monomial
    · rw [if_neg h2, polynomial_rings_eq_zero_lem_70 v (not_or.mpr ⟨h1, h2⟩), polynomial_rings_eq_lem_3026 v
        (not_or.mpr ⟨h1, h2⟩),
        polynomial_rings_eq_lem_172, map_one, one_mul, X_pow_eq_monomial]

private theorem polynomial_rings_eq_lem_2874 (h12 : j₁ ≠ j₂) (α : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    mvpolyPolyDef_1166 m j₁ j₂ K (monomial α 1) =
      C (monomial (polynomialRingsDef_876 m j₁ j₂ α) 1) * monomial (polynomialRingsDef_1210 m j₁ j₂ α) 1 := by
  induction α using Finsupp.induction_linear with
  | zero => simp only [polynomial_rings_eq_zero_lem_414, polynomial_rings_eq_zero_lem_210, polynomial_rings_eq_lem_172, map_one, mul_one]
  | add α β hα hβ =>
    simp only [polynomial_rings_eq_lem_4702, polynomial_rings_eq_lem_5326, polynomial_rings_eq_lem_5672, map_mul, hα, hβ]
    ring
  | single v k => exact polynomial_rings_eq_lem_978 h12 v k

private theorem polynomial_rings_eq_lem_5994 (h12 : j₁ ≠ j₂) (α : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) (c : K) :
    mvpolyPolyDef_1166 m j₁ j₂ K (monomial α c) =
      C (monomial (polynomialRingsDef_876 m j₁ j₂ α) c) * monomial (polynomialRingsDef_1210 m j₁ j₂ α) 1 := by
  have e : (monomial α c : CoreArithmeticNs16 K fun _ : Fin N => m + 1) = C c * monomial α 1 := by
    rw [C_mul_monomial, mul_one]
  have hC : mvpolyPolyDef_1166 m j₁ j₂ K (C c) = C (C c) := by
    simp only [mvpolyPolyDef_1166, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [e, map_mul, hC, polynomial_rings_eq_lem_2874 h12, ← mul_assoc, ← C_mul]
  congr 2
  rw [C_mul_monomial, mul_one]

private theorem supp_coeff_sum_mem_lem_52 (h12 : j₁ ≠ j₂) (b : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) (P : CoreArithmeticNs16 K fun _ :
    Fin N => m + 1) :
    coeffDef_86 m j₁ j₂ K b P = ∑ α ∈ P.support,
      if polynomialRingsDef_1210 m j₁ j₂ α = b then monomial (polynomialRingsDef_876 m j₁ j₂ α) (P.coeff α) else 0 := by
  unfold coeffDef_86
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [polynomial_rings_eq_lem_5994 h12, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp_all
end IsMvpolyPolyLtPred30

section Weights
variable {N m : ℕ} {j₁ j₂ : Fin N} {p : ℕ}

private theorem polynomial_rings_eq_lem_2804 (w : ConvexMeasureNs106 fun _ : Fin 2 => m + 1) (k : ℕ) :
    deg_ne_lem p (1 : Fin 2 → ℝ) (Finsupp.single w k) = k * ((p : ℝ) ^ (w.1.2 + 1) / (p : ℝ) ^ (m +
            1)) := by
  simp [deg_ne_lem, val_iff_lem_160, Finsupp.weight_single]

private theorem polynomial_rings_eq_lem_2458 (h12 : j₁ ≠ j₂) (α : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    deg_ne_lem p (1 : Fin N → ℝ) α = deg_ne_lem p (1 : Fin 2 → ℝ) (polynomialRingsDef_876 m j₁ j₂ α) +
      (IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p α : ℝ) * p / (p : ℝ) ^ (m + 1) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem, IsPrimeSpectrumIdealNormIdealExistsPred30, polynomial_rings_eq_zero_lem_414]
  | add α β hα hβ =>
    simp only [deg_ne_lem, IsPrimeSpectrumIdealNormIdealExistsPred30, polynomial_rings_eq_lem_4702, map_add, Nat.cast_add] at hα hβ ⊢
    rw [hα, hβ]
    ring
  | single v k =>
    by_cases h1 : v.1.1 = j₁
    · have hi : deg_ne_lem p (1 : Fin 2 → ℝ) (polynomialRingsDef_876 m j₁ j₂ (Finsupp.single v k)) =
          k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
        rw [polynomial_rings_eq_lem_1466 h12 v h1]
        exact polynomial_rings_eq_lem_2804 _ k
      rw [hi]
      simp [deg_ne_lem, IsPrimeSpectrumIdealNormIdealExistsPred30, matrixLinearDef_774, val_iff_lem_160, Finsupp.weight_single, h1] <;> ring
    · by_cases h2 : v.1.1 = j₂
      · have hi : deg_ne_lem p (1 : Fin 2 → ℝ) (polynomialRingsDef_876 m j₁ j₂ (Finsupp.single v k)) =
            k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
          rw [polynomial_rings_eq_lem_800 h12 v h2]
          exact polynomial_rings_eq_lem_2804 _ k
        rw [hi]
        simp [deg_ne_lem, IsPrimeSpectrumIdealNormIdealExistsPred30, matrixLinearDef_774, val_iff_lem_160, Finsupp.weight_single, h2] <;> ring
      · rw [polynomial_rings_eq_zero_lem_70 v (not_or.mpr ⟨h1, h2⟩)]
        simp [deg_ne_lem, IsPrimeSpectrumIdealNormIdealExistsPred30, matrixLinearDef_774, val_iff_lem_160, Finsupp.weight_single, h1, h2] <;> ring

private theorem polynomial_rings_eq_lem_1970 (α : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p (polynomialRingsDef_1210 m j₁ j₂ α) = IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p α := by
  induction α using Finsupp.induction_linear with
  | zero => rw [polynomial_rings_eq_zero_lem_210]
  | add α β hα hβ =>
    simp only [IsPrimeSpectrumIdealNormIdealExistsPred30, polynomial_rings_eq_lem_5326, map_add] at hα hβ ⊢
    rw [hα, hβ]
  | single v k =>
    by_cases h : v.1.1 = j₁ ∨ v.1.1 = j₂
    · rw [polynomial_rings_eq_zero_lem_304 v h]
      simp [IsPrimeSpectrumIdealNormIdealExistsPred30, matrixLinearDef_774, Finsupp.weight_single, h]
    · rw [polynomial_rings_eq_lem_3026 v h]
end Weights

theorem polynomial_rings_eq_lem_6570 : IsPrimeSuppNePred2 := by
  intro p _ K _ N m j₁ j₂ h12 P
  refine ⟨fun b γ _ hP => ?_, fun hP0 => ?_⟩
  · rw [supp_coeff_sum_mem_lem_52 h12]
    refine sum_mem fun α hα => ?_
    split_ifs with hb
    · unfold submoduleAbsDef_16
      rw [monomial_mem_restrictSupport]
      left
      have IsPolyCoeffNatDegLePred6 : deg_ne_lem p (1 : Fin N → ℝ) α = γ := by
        unfold submoduleAbsDef_16 at hP
        rw [mem_restrictSupport_iff] at hP
        exact hP hα
      rw [polynomial_rings_eq_lem_2458 h12 α, ← polynomial_rings_eq_lem_1970, hb] at IsPolyCoeffNatDegLePred6
      show deg_ne_lem p (1 : Fin 2 → ℝ) (polynomialRingsDef_876 m j₁ j₂ α) = _
      linarith
    · exact zero_mem _
  · obtain ⟨d, hd⟩ := ne_zero_iff.mp hP0
    obtain ⟨α₀, hα₀, artin_galois_exists_of_submodule_matrix_lem⟩ := P.support.exists_min_image (IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p) ⟨d,
        mem_support_iff.mpr hd⟩
    refine ⟨polynomialRingsDef_1210 m j₁ j₂ α₀, fun v core_arithmetic_eq_lem_15176 => ?_, fun a ha => ?_, fun h0 => ?_⟩
    · unfold polynomialRingsDef_1210 at core_arithmetic_eq_lem_15176
      rw [Finsupp.support_filter, Finset.mem_filter] at core_arithmetic_eq_lem_15176
      exact not_or.mp core_arithmetic_eq_lem_15176.2
    · rw [polynomial_rings_eq_lem_1970]
      exact artin_galois_exists_of_submodule_matrix_lem a ha
    · have e := congrArg (fun q : CoreArithmeticNs16 K fun _ : Fin 2 => m + 1 => q.coeff (polynomialRingsDef_876 m j₁ j₂ α₀)) h0
      rw [supp_coeff_sum_mem_lem_52 h12, coeff_sum, Finset.sum_eq_single α₀, if_pos rfl, coeff_monomial,
          if_pos rfl] at e
      · exact mem_support_iff.mp hα₀ e
      · intro α _ coeff_ne_zero_of_val_lem
        split_ifs with hb
        · rw [coeff_monomial, if_neg]
          intro hi
          exact coeff_ne_zero_of_val_lem (polynomial_rings_eq_lem_6876 h12 hi hb)
        · rfl
      · intro h
        exact absurd hα₀ h

end ExplicitBounds.WittSubspaceNs696
