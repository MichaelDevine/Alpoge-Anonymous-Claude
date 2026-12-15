import Proofs.WittSubspace.DWittSubspace716

noncomputable section
namespace Arithmetic2.D
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem witt_subspace_mem_lem_182 {ω : ι → ℝ} {x y : ℝ} {Q : CoreArithmeticNs16 K dep} (h : Q ∈ IsSubmoduleAbsLePred p dep K ω x) (hxy : x ≤ y) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω y :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hxy

theorem supp_coeff_sum_mem_lem_50 (ω : ι → ℝ) (c : K) : (C c : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  classical
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simp [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.deg_ne_lem]
  · exact absurd rfl ha

theorem supp_mem_lem_26 (v : ConvexMeasureNs106 dep) (e : ℕ) : (X v ^ e : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K 1 (e * PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.val_iff_lem_160 p v) := by
  classical
  refine supp_iff_lem_32.2 fun a ha => ?_
  simp only [X_pow_eq_monomial, support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]
  simp

theorem artin_galois_mem_lem_400 (v : ConvexMeasureNs106 dep) : (X v : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.val_iff_lem_160 p v) := by
  have h := supp_mem_lem_26 (p := p) (K := K) v 1
  rw [pow_one, Nat.cast_one, one_mul] at h
  exact supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 h a ha).le

theorem sum_prod_mem_lem_72 {σ : Type} (f : σ → CoreArithmeticNs16 K dep) {γ : ℝ} (hf : ∀ i, f i ∈ IsSubmoduleAbsLePred p dep K 1 γ)
    (S : Finset σ) (e : σ → ℕ) : ∏ i ∈ S, f i ^ e i ∈ IsSubmoduleAbsLePred p dep K 1 (∑ i ∈ S, (e i : ℝ) * γ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact supp_coeff_sum_mem_lem_50 1 1
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (hf i) _) ih

theorem witt_subspace_mem_of_mvpoly_poly_lem_32 {σ : Type} (f : σ → CoreArithmeticNs16 K dep) {γ : ℝ} (hf : ∀ i, f i ∈ IsSubmoduleAbsLePred p dep K 1 γ)
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) : aeval f F ∈ IsSubmoduleAbsLePred p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  exact sum_prod_mem_lem_72 f hf s.support s

end degrees


section convex_measure_prop_of_prime_lem
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_subspace_ne_zero_lem_290 (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_mul, mul_comm, ← mul_assoc, one_div_mul_cancel hp0, one_mul]

theorem witt_subspace_ne_zero_lem_96 (l : Fin 5) : (X (mvpolyPolySuppDef_10 l 0) : CoreArithmeticNs16 K wittPrimeDef_4) ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := artin_galois_mem_lem_400 (p := p) (K := K) (mvpolyPolySuppDef_10 l 0)
  have core_arithmetic_eq_lem_15176 : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.val_iff_lem_160 p (mvpolyPolySuppDef_10 l 0) = 1 / p := by
    simp only [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.val_iff_lem_160, mvpolyPolySuppDef_10, wittPrimeDef_4, Fin.val_zero, zero_add, pow_one]
    rw [div_eq_div_iff (pow_ne_zero 2 hp0) hp0]
    ring
  rwa [core_arithmetic_eq_lem_15176] at h

omit [Fact p.Prime] in
theorem witt_coeff_le_lem : IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (X 0) = X (mvpolyPolySuppDef_10 0 0) ^ p := by
  rw [IsPolynomialRingsExistsPred102, aeval_X]
  simp [threeSiteGhzOrWittVar, mvpolyPolySuppDef_10, WittVector.coeff_mk]

theorem coeff_mem_of_witt_lem_46 (r : Fin 2 → WittVector p (CoreArithmeticNs16 K wittPrimeDef_4)) {k : ℕ} (hk : 1 ≤ k)
    (v : ConvexMeasureNs106 (fun _ : Fin 2 => 2)) (e : ℕ) (he : (e : ℝ) * PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.val_iff_lem_160 p v = 1) :
    (r v.1.1).coeff v.1.2 ^ e ∈ submoduleAbsDef_20 p K 2 k r := by
  have h := supp_mem_lem_26 (p := p) (K := K) v e
  rw [he] at h
  rw [submoduleAbsDef_20, Submodule.mem_map]
  refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨supp_iff_lem_72.2 fun a ha => (supp_iff_lem_32.1 h a ha).ge,
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
  simp [ev]

theorem coeff_mem_of_witt_lem_38 (r : Fin 2 → WittVector p (CoreArithmeticNs16 K wittPrimeDef_4)) {k : ℕ} (hk : 1 ≤ k) (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ submoduleAbsDef_20 p K 2 k r ∧ (r q).coeff 1 ∈ submoduleAbsDef_20 p K 2 k r := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨coeff_mem_of_witt_lem_46 r hk ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.val_iff_lem_160, zero_add, pow_one]
    rw [sq, mul_div_assoc', div_self (mul_ne_zero hp0 hp0)]
  · have := coeff_mem_of_witt_lem_46 r hk ⟨(q, 1), by norm_num⟩ 1 (by
      simp only [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.val_iff_lem_160, Nat.cast_one, one_mul]
      exact div_self (pow_ne_zero _ hp0))
    simpa using this


theorem witt_subspace_mem_of_mvpoly_poly_lem_138 (hS : MvpolyPolyStruct76) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (matrix_linear_le_lem_662 : MvPolynomial.eval ![0, 1] Δ ≠ 0) {i j : ℕ} (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : CoreArithmeticNs16 K wittPrimeDef_4, X (mvpolyPolySuppDef_10 0 0) ^ i * X (mvpolyPolySuppDef_10 2 0) ^ j =
      a * aeval ![X (mvpolyPolySuppDef_10 0 0), X (mvpolyPolySuppDef_10 2 0)] Δ ^ (p * T) + b * IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (X 0) ^ (n + 1) ∧
      a ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 ((T * δ : ℕ) : ℝ) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos hp.pos n.succ_pos
  have hle : p * T * δ + (p * (n + 1) - 1) ≤ p * (T * δ + n + 1) :=
    calc p * T * δ + (p * (n + 1) - 1) ≤ p * T * δ + p * (n + 1) := Nat.add_le_add_left (Nat.sub_le _ _) _
      _ = p * (T * δ + n + 1) := by ring
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) := by
    rw [← hij]
    exact (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := hS K Δ δ (p * T) (p * (n + 1) - 1) (p * (T * δ + n + 1)) hΔ matrix_linear_le_lem_662 hle _ hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (mvpolyPolySuppDef_10 0 0), X (mvpolyPolySuppDef_10 2 0)] : Fin 2 → CoreArithmeticNs16 K wittPrimeDef_4) l ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 (1 / p) := by
    intro l
    fin_cases l
    · simpa using witt_subspace_ne_zero_lem_96 (p := p) (K := K) 0
    · simpa using witt_subspace_ne_zero_lem_96 (p := p) (K := K) 2
  refine ⟨aeval ![X (mvpolyPolySuppDef_10 0 0), X (mvpolyPolySuppDef_10 2 0)] A, aeval ![X (mvpolyPolySuppDef_10 0 0), X (mvpolyPolySuppDef_10 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (mvpolyPolySuppDef_10 0 0), X (mvpolyPolySuppDef_10 2 0)] : MvPolynomial (Fin 2) K →ₐ[K] CoreArithmeticNs16 K wittPrimeDef_4) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this, witt_coeff_le_lem, ← pow_mul]
  · have := witt_subspace_mem_of_mvpoly_poly_lem_32 _ hf hA
    rwa [witt_subspace_ne_zero_lem_290] at this
  · have := witt_subspace_mem_of_mvpoly_poly_lem_32 _ hf hB
    rwa [witt_subspace_ne_zero_lem_290] at this


theorem witt_subspace_mem_of_mvpoly_poly_lem_122 (hS : MvpolyPolyStruct76) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (matrix_linear_le_lem_662 : MvPolynomial.eval ![0, 1] Δ ≠ 0) :
    ∃ a b : CoreArithmeticNs16 K wittPrimeDef_4, (X (mvpolyPolySuppDef_10 3 0) * X (mvpolyPolySuppDef_10 0 0) + X (mvpolyPolySuppDef_10 4 0) * X (mvpolyPolySuppDef_10 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (mvpolyPolySuppDef_10 0 0), X (mvpolyPolySuppDef_10 2 0)] Δ ^ (p * T) + b * IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (X 0) ^ (n + 1) ∧
      a ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : CoreArithmeticNs16 K wittPrimeDef_4,
      y = a * aeval ![X (mvpolyPolySuppDef_10 0 0), X (mvpolyPolySuppDef_10 2 0)] Δ ^ (p * T) + b * IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (X 0) ^ (n + 1) ∧
      a ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := witt_subspace_mem_of_mvpoly_poly_lem_138 (p := p) hS hΔ matrix_linear_le_lem_662 (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : CoreArithmeticNs16 K wittPrimeDef_4) ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 0 := by
      rw [← map_natCast (C : K →+* CoreArithmeticNs16 K wittPrimeDef_4)]
      exact supp_coeff_sum_mem_lem_50 1 _
    have hc := witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 hch (abs_mem_lem_232 (witt_subspace_ne_zero_lem_96 (p := p) (K := K) 3) i))
      (abs_mem_lem_232 (witt_subspace_ne_zero_lem_96 (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', witt_subspace_ne_zero_lem_290] at hc
    refine ⟨_ * a, _ * b, ?_, witt_subspace_mem_lem_190 hc ha, witt_subspace_mem_lem_190 hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : CoreArithmeticNs16 K wittPrimeDef_4) * X (mvpolyPolySuppDef_10 3 0) ^ i *
      X (mvpolyPolySuppDef_10 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

theorem sum_mem_lem_1786 (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ p) ^ i *
      ((X (mvpolyPolySuppDef_10 3 0) * X (mvpolyPolySuppDef_10 0 0) + X (mvpolyPolySuppDef_10 4 0) * X (mvpolyPolySuppDef_10 2 0)) ^ p) ^ (L - 1 - i) ∈
      IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (mvpolyPolySuppDef_10 3 0) * X (mvpolyPolySuppDef_10 0 0) + X (mvpolyPolySuppDef_10 4 0) * X (mvpolyPolySuppDef_10 2 0) : CoreArithmeticNs16 K wittPrimeDef_4) ∈
      IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 (1 / p + 1 / p) :=
    add_mem (witt_subspace_mem_lem_190 (witt_subspace_ne_zero_lem_96 3) (witt_subspace_ne_zero_lem_96 0))
      (witt_subspace_mem_lem_190 (witt_subspace_ne_zero_lem_96 4) (witt_subspace_ne_zero_lem_96 2))
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by
    rw [mul_add, mul_one_div_cancel hp0]
    norm_num
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ p) ^ i ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact supp_coeff_sum_mem_lem_50 1 _
  have h := witt_subspace_mem_lem_190 hm (abs_mem_lem_232 (abs_mem_lem_232 hη p) (L - 1 - i))
  rw [h2] at h
  refine witt_subspace_mem_lem_182 h ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  linarith

theorem witt_subspace_eq_lem_340 {R : Type} [CommRing R] {M H P A E₀ E₁ D x w₀ w₁ e g a b : R} (hM : M = H + e * g)
    (hH : H = a * D + b * x) (hP : D * P = A * x + E₀ * w₀ + E₁ * w₁) :
    M * P = x * (a * A + b * P) + w₀ * (a * E₀) + w₁ * (a * E₁) + e * (g * P) := by
  linear_combination P * hM + P * hH + a * hP

end convex_measure_prop_of_prime_lem

theorem witt_subspace_eq_lem_942 : IsWittMvpolyPolyNeZeroPred4 := by
  intro p hp K hK h_eq_hyp_3408 r m Δ P A PolynomialRingsNs1206 CoreArithmeticNs3744 δ T n c k hS hm hr1 hΔ matrix_linear_le_lem_662 hP hA h_step_hyp_4904 val_fld_2826 hrel schemes_curves_mem_lem_272 hk
  have hL := witt_subspace_mem_of_mvpoly_poly_lem_122 (p := p) (K := K) hS hΔ matrix_linear_le_lem_662 (T := T) (n := n)
  obtain ⟨a, b, hη, ha, hb⟩ := hL
  have hg := sum_mem_lem_1786 (p := p) m (T * δ + n + 1)
  have h1 : (C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ p - (X (mvpolyPolySuppDef_10 3 0) * X (mvpolyPolySuppDef_10 0 0) + X (mvpolyPolySuppDef_10 4 0) * X (mvpolyPolySuppDef_10 2 0)) ^ p =
      (r 1).coeff 0 ^ p := by
    rw [hr1, sub_pow_char]
  have h2 := geom_sum₂_mul ((C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ p)
    ((X (mvpolyPolySuppDef_10 3 0) * X (mvpolyPolySuppDef_10 0 0) + X (mvpolyPolySuppDef_10 4 0) * X (mvpolyPolySuppDef_10 2 0)) ^ p) (T * δ + n + 1)
  have matrix_linear_eq_lem_5150 : (C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ (p * (T * δ + n + 1)) =
      (X (mvpolyPolySuppDef_10 3 0) * X (mvpolyPolySuppDef_10 0 0) + X (mvpolyPolySuppDef_10 4 0) * X (mvpolyPolySuppDef_10 2 0)) ^ (p * (T * δ + n + 1)) +
      (r 1).coeff 0 ^ p * ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ p) ^ i *
        ((X (mvpolyPolySuppDef_10 3 0) * X (mvpolyPolySuppDef_10 0 0) + X (mvpolyPolySuppDef_10 4 0) * X (mvpolyPolySuppDef_10 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i) := by
    rw [pow_mul, pow_mul]
    linear_combination (-1 : CoreArithmeticNs16 K wittPrimeDef_4) * h2 + (∑ i ∈ Finset.range (T * δ + n + 1), ((C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ p) ^ i *
      ((X (mvpolyPolySuppDef_10 3 0) * X (mvpolyPolySuppDef_10 0 0) + X (mvpolyPolySuppDef_10 4 0) * X (mvpolyPolySuppDef_10 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i)) * h1
  have coreArithmeticDef_2274 := witt_subspace_eq_lem_340 matrix_linear_eq_lem_5150 hη hrel
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    have := hk
    rw [mul_assoc] at this
    exact_mod_cast this
  have hLr : ((T * δ + n + 1 : ℕ) : ℝ) = ((T * δ : ℕ) : ℝ) + n + 1 := by push_cast; ring
  have log_le_fld_16 : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have ht : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨hw0, hw1⟩ := coeff_mem_of_witt_lem_38 r schemes_curves_mem_lem_272 0
  have he := (coeff_mem_of_witt_lem_38 r schemes_curves_mem_lem_272 1).1
  have hmem : (C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (X 0) ^ (n + 1)} ⊔ submoduleAbsDef_20 p K 2 k r) * IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 k := by
    rw [coreArithmeticDef_2274]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine add_mem (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 ha hA) ?_) (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hb hP) ?_) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0) (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 ha h_step_hyp_4904) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1) (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 ha val_fld_2826) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right he) (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ (p * (T * δ + n + 1)) * P) = P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  rw [← hu]
  exact Submodule.smul_mem _ _ hmem

end Arithmetic2.D
