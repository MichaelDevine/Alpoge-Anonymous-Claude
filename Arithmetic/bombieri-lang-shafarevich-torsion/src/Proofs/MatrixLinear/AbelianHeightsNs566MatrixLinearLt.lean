import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14

noncomputable section

open MvPolynomial NumberField Module Height

namespace Arithmetic2.WittSubspaceNs904.AbelianHeightsNs566

private lemma matrix_linear_lt_of_poly_nat_deg_lem {A : Type*} [CommRing A] [Nontrivial A] {n : ℕ}
    {g : Polynomial ℤ} (hg : g.Monic) (IsPolyCoeffNatDegLePred6 : g.natDegree = n) {y : A}
    (hy : Polynomial.aeval y g = 0) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, Polynomial.Monic.natDegree_eq_zero hg] at IsPolyCoeffNatDegLePred6
    simp [IsPolyCoeffNatDegLePred6] at hy
  · exact h

private lemma norm_le_of_poly_coeff_lem {n : ℕ} {g : Polynomial ℤ} {B : ℝ} (hg : g.Monic)
    (IsPolyCoeffNatDegLePred6 : g.natDegree = n) (hB0 : 0 ≤ B) (hB : ∀ i < n, |(g.coeff i : ℝ)| ≤ B) {z : ℂ}
    (hz : Polynomial.aeval z g = 0) : ‖z‖ ≤ 1 + n * B := by
  by_contra h
  rw [not_le] at h
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n * B := mul_nonneg (Nat.cast_nonneg n) hB0
  have h1 : 1 < ‖z‖ := by linarith
  have hlead : g.coeff n = 1 := by rw [← IsPolyCoeffNatDegLePred6]; exact hg.coeff_natDegree
  have hsum : (∑ i ∈ Finset.range n, (g.coeff i : ℂ) * z ^ i) + z ^ n = 0 := by
    rw [← hz, Polynomial.aeval_eq_sum_range, IsPolyCoeffNatDegLePred6, Finset.sum_range_succ, hlead]
    simp [zsmul_eq_mul]
  rcases n with _ | n
  · simp at hsum
  have hle : ‖z‖ ^ (n + 1) ≤ (n + 1 : ℕ) * B * ‖z‖ ^ n := by
    have heq : z ^ (n + 1) = -∑ i ∈ Finset.range (n + 1), (g.coeff i : ℂ) * z ^ i := by
      linear_combination hsum
    calc ‖z‖ ^ (n + 1) = ‖∑ i ∈ Finset.range (n + 1), (g.coeff i : ℂ) * z ^ i‖ := by
          rw [← norm_pow, heq, norm_neg]
      _ ≤ ∑ i ∈ Finset.range (n + 1), ‖(g.coeff i : ℂ) * z ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (n + 1), B * ‖z‖ ^ n := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow, Complex.norm_intCast]
          have hi' : i < n + 1 := Finset.mem_range.1 hi
          exact mul_le_mul (hB i hi') (pow_le_pow_right₀ h1.le (by omega)) (by positivity) hB0
      _ = (n + 1 : ℕ) * B * ‖z‖ ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hpos : 0 < ‖z‖ ^ n := by positivity
  have : ‖z‖ ≤ (n + 1 : ℕ) * B := by
    rw [pow_succ] at hle
    exact le_of_mul_le_mul_right (by linarith) hpos
  linarith

private lemma submodule_mem_of_poly_nat_deg_lem {E : Type*} [Field E] [CharZero E] {n : ℕ} {g : Polynomial ℤ}
    (hg : g.Monic) (IsPolyCoeffNatDegLePred6 : g.natDegree = n) {y : E} (hy : Polynomial.aeval y g = 0) (e : ℕ) :
    y ^ e ∈ Submodule.span ℚ (Set.range fun i : Fin n => y ^ (i : ℕ)) := by
  set G := g.map (algebraMap ℤ ℚ) with hG
  have h_measurable_hyp_90 : G.Monic := hg.map _
  have h_eq_hyp_7670 : G.natDegree = n := by rw [hG, hg.natDegree_map, IsPolyCoeffNatDegLePred6]
  have h_tendsto_hyp_40 : Polynomial.aeval y G = 0 := by rw [hG, Polynomial.aeval_map_algebraMap, hy]
  have val_fld_2938 : G ≠ 1 := by
    intro h
    rw [h, map_one] at h_tendsto_hyp_40
    exact one_ne_zero h_tendsto_hyp_40
  have hlt : (Polynomial.X ^ e %ₘ G).natDegree < n :=
    h_eq_hyp_7670 ▸ Polynomial.natDegree_modByMonic_lt _ h_measurable_hyp_90 val_fld_2938
  have zmodDef_48 : y ^ e = Polynomial.aeval y (Polynomial.X ^ e %ₘ G) := by
    rw [Polynomial.aeval_modByMonic_eq_self_of_root h_tendsto_hyp_40]; simp
  rw [zmodDef_48, Polynomial.aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩

private def matrixLinearDef_246 {E : Type*} [Field E] {m n : ℕ} (x : Fin m → E)
    (α : Fin m → Fin n) : E :=
  ∏ k, x k ^ (α k : ℕ)

private lemma submodule_prop_of_poly_nat_deg_lem {E : Type*} [Field E] [CharZero E] {n m : ℕ}
    {g : Polynomial ℤ} {x : Fin m → E} (hg : g.Monic) (IsPolyCoeffNatDegLePred6 : g.natDegree = n)
    (hx : ∀ k, Polynomial.aeval (x k) g = 0) (hgen : Algebra.adjoin ℚ (Set.range x) = ⊤) :
    Submodule.span ℚ (Set.range (matrixLinearDef_246 (n := n) x)) = ⊤ := by
  classical
  let S := Submodule.span ℚ (Set.range (matrixLinearDef_246 (n := n) x))
  have hmul : ∀ k, ∀ s ∈ S, x k * s ∈ S := by
    intro k
    have key : ∀ α : Fin m → Fin n, x k * matrixLinearDef_246 x α ∈ S := by
      intro α
      let R := ∏ j ∈ Finset.univ.erase k, x j ^ (α j : ℕ)
      have hα : matrixLinearDef_246 x α = x k ^ (α k : ℕ) * R :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
      have h_det_eq_hyp_6 : ∀ i : Fin n, x k ^ (i : ℕ) * R ∈ S := by
        intro i
        have h : matrixLinearDef_246 x (Function.update α k i) = x k ^ (i : ℕ) * R := by
          rw [matrixLinearDef_246, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
            Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [← h]
        exact Submodule.subset_span ⟨_, rfl⟩
      have h_mem_hyp_2074 : Submodule.span ℚ (Set.range fun i : Fin n => x k ^ (i : ℕ)) ≤
          S.comap (LinearMap.mulRight ℚ R) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact h_det_eq_hyp_6 i
      have h := h_mem_hyp_2074 (submodule_mem_of_poly_nat_deg_lem hg IsPolyCoeffNatDegLePred6 (hx k) ((α k : ℕ) + 1))
      rw [hα, ← mul_assoc, ← pow_succ']
      exact h
    have hS : S ≤ S.comap (LinearMap.mulLeft ℚ (x k)) :=
      Submodule.span_le.2 (by rintro _ ⟨α, rfl⟩; exact key α)
    exact fun s hs => hS hs
  have matrix_linear_le_lem_796 : (1 : E) ∈ S := by
    refine Submodule.subset_span ⟨fun k => ⟨0, matrix_linear_lt_of_poly_nat_deg_lem hg IsPolyCoeffNatDegLePred6 (hx k)⟩, ?_⟩
    simp [matrixLinearDef_246]
  have polynomial_rings_eq_lem_148 : (Submonoid.closure (Set.range x) : Set E) ⊆ S := by
    intro z hz
    induction hz using Submonoid.closure_induction_left with
    | one => exact matrix_linear_le_lem_796
    | mul_left a ha b hb ih =>
      obtain ⟨k, rfl⟩ := ha
      exact hmul k _ ih
  have h : Subalgebra.toSubmodule (Algebra.adjoin ℚ (Set.range x)) ≤ S := by
    rw [Algebra.adjoin_eq_span]
    exact Submodule.span_le.2 polynomial_rings_eq_lem_148
  rw [hgen, Algebra.top_toSubmodule] at h
  exact eq_top_iff.2 h

private lemma norm_le_of_poly_coeff_lem_2 {E : Type*} [Field E] [NumberField E] {n m : ℕ}
    {g : Polynomial ℤ} {x : Fin m → E} {B : ℝ} (hg : g.Monic) (IsPolyCoeffNatDegLePred6 : g.natDegree = n)
    (hx : ∀ k, Polynomial.aeval (x k) g = 0) (hB0 : 0 ≤ B) (hB : ∀ i < n, |(g.coeff i : ℝ)| ≤ B)
    (σ : E →ₐ[ℚ] ℂ) (α : Fin m → Fin n) :
    ‖σ (matrixLinearDef_246 x α)‖ ≤ (1 + n * B) ^ (n * m) := by
  have h1 : (1 : ℝ) ≤ 1 + n * B := by
    have : (0 : ℝ) ≤ n * B := mul_nonneg (Nat.cast_nonneg n) hB0
    linarith
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ k, ‖σ (x k)‖ ≤ 1 + n * B := fun k =>
    norm_le_of_poly_coeff_lem hg IsPolyCoeffNatDegLePred6 hB0 hB (by
      simpa [hx k] using Polynomial.aeval_algHom_apply (σ.restrictScalars ℤ) (x k) g)
  calc ‖σ (matrixLinearDef_246 x α)‖ = ∏ k, ‖σ (x k)‖ ^ (α k : ℕ) := by
        simp [matrixLinearDef_246, map_prod, norm_prod, norm_pow]
    _ ≤ ∏ _k : Fin m, (1 + n * B) ^ n := by
        refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
        exact (pow_le_pow_left₀ (norm_nonneg _) (witt_subspace_prop_of_mvpoly_poly_lem_138 k) _).trans
          (pow_le_pow_right₀ h1 (α k).isLt.le)
    _ = (1 + n * B) ^ (n * m) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

private lemma discr_abs_le_lem_32 {E : Type*} [Field E] [NumberField E]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ ℚ E) (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(discr E : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let e := (integralBasis E).reindex ((integralBasis E).indexEquiv b)
  have he : Algebra.discr ℚ e = discr E := by
    rw [coe_discr, Basis.coe_reindex, Algebra.discr_reindex]
  have hd : Algebra.discr ℚ b = (e.toMatrix b).det ^ 2 * discr E := by
    rw [← he, ← Algebra.discr_of_matrix_vecMul]
    congr 1
    exact (e.toMatrix_map_vecMul b).symm
  have hint : ∀ i j, IsIntegral ℤ (e.toMatrix b i j) := by
    intro i j
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply]
    let y : 𝓞 E := ⟨b j, (mem_integralClosure_iff ℤ E).2 (hb j)⟩
    have hy : algebraMap (𝓞 E) E y = b j := rfl
    have key := integralBasis_repr_apply (K := E) y (((integralBasis E).indexEquiv b).symm i)
    rw [hy] at key
    rw [key]
    exact isIntegral_algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det hint)
  have coeff_ne_zero_of_val_lem : Algebra.discr ℚ b ≠ 0 := Algebra.discr_not_zero_of_basis ℚ b
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [hd, ← hr] at coeff_ne_zero_of_val_lem
    simp at coeff_ne_zero_of_val_lem
  have hr1 : (1 : ℚ) ≤ (r : ℚ) ^ 2 := by
    have : (1 : ℤ) ≤ r ^ 2 := by
      have := Int.one_le_abs hr0
      nlinarith [abs_mul_abs_self r, sq_abs r]
    exact_mod_cast this
  rw [hd, ← hr, abs_mul, algebraMap_int_eq, eq_intCast,
    abs_of_nonneg (by positivity : (0 : ℚ) ≤ (r : ℚ) ^ 2)]
  exact le_mul_of_one_le_left (abs_nonneg _) hr1

theorem discr_finrank_le_of_poly_coeff_lem {E : Type} [Field E] [NumberField E] {n m : ℕ} {g : Polynomial ℤ}
    {x : Fin m → E} {B : ℝ} (hg : g.Monic) (IsPolyCoeffNatDegLePred6 : g.natDegree = n)
    (hx : ∀ k, Polynomial.aeval (x k) g = 0) (hgen : Algebra.adjoin ℚ (Set.range x) = ⊤)
    (hB0 : 0 ≤ B) (hB : ∀ i < n, |(g.coeff i : ℝ)| ≤ B) :
    finrank ℚ E ≤ n ^ m ∧
      Real.log |(discr E : ℝ)| ≤
        2 * (n ^ m : ℝ) * (Real.log (n ^ m : ℝ) + n * m * Real.log (1 + n * B)) := by
  classical
  have h_mem_hyp_2074 := submodule_prop_of_poly_nat_deg_lem hg IsPolyCoeffNatDegLePred6 hx hgen
  have hrank : finrank ℚ E ≤ n ^ m := by
    have h := finrank_range_le_card (R := ℚ) (matrixLinearDef_246 (n := n) x)
    rw [Set.finrank, h_mem_hyp_2074, finrank_top] at h
    simpa using h
  refine ⟨hrank, ?_⟩
  obtain ⟨t, ht, primeSpectrumIdealPrimeDef, hli⟩ :=
    exists_linearIndependent ℚ (Set.range (matrixLinearDef_246 (n := n) x))
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : t → E)) := by
    rw [Subtype.range_coe, primeSpectrumIdealPrimeDef, h_mem_hyp_2074]
  let b := Basis.mk hli htop
  have : Finite t := (Set.finite_range _).subset ht
  let _ : Fintype t := Fintype.ofFinite t
  have h_exists_hyp_286 : ∀ i, ∃ α, matrixLinearDef_246 x α = b i := fun i => by
    obtain ⟨α, hα⟩ := ht i.2
    exact ⟨α, by rw [hα, Basis.mk_apply]⟩
  have h_step_hyp_19872 : ∀ k, IsIntegral ℤ (x k) := fun k =>
    ⟨g, hg, by rw [← Polynomial.aeval_def]; exact hx k⟩
  have h_integral_eq_hyp : ∀ i, IsIntegral ℤ (b i) := by
    intro i
    obtain ⟨α, hα⟩ := h_exists_hyp_286 i
    rw [← hα, matrixLinearDef_246]
    exact IsIntegral.prod _ fun k _ => (h_step_hyp_19872 k).pow _
  set d := Fintype.card t with hd
  have h_finrank_lt_hyp_2 : finrank ℚ E = d := finrank_eq_card_basis b
  let e : t ≃ (E →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, h_finrank_lt_hyp_2])
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  set c : ℝ := (1 + n * B) ^ (n * m) with hc
  have h1 : (1 : ℝ) ≤ 1 + n * B := by
    have : (0 : ℝ) ≤ n * B := mul_nonneg (Nat.cast_nonneg n) hB0
    linarith
  have hc0 : 0 < c := pow_pos (by linarith) _
  let abv : AbsoluteValue ℂ ℝ := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)
  have hentry : ∀ i j, abv (Algebra.embeddingsMatrixReindex ℚ ℂ b e i j) ≤ c := by
    intro i j
    obtain ⟨α, hα⟩ := h_exists_hyp_286 i
    simp only [abv, IsAbsoluteValue.toAbsoluteValue_apply, Algebra.embeddingsMatrixReindex,
      Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.symm_symm, Matrix.of_apply, ← hα]
    exact norm_le_of_poly_coeff_lem_2 hg IsPolyCoeffNatDegLePred6 hx hB0 hB _ α
  have diff_det_eq_of_matrix_lem_6 := Matrix.det_le hentry
  simp only [abv, IsAbsoluteValue.toAbsoluteValue_apply, nsmul_eq_mul] at diff_det_eq_of_matrix_lem_6
  rw [← hd] at diff_det_eq_of_matrix_lem_6
  have h2 : ((|Algebra.discr ℚ b| : ℚ) : ℝ) =
      ‖(Algebra.embeddingsMatrixReindex ℚ ℂ b e).det‖ ^ 2 := by
    rw [← norm_pow, ← hdisc]
    simp
  have hD : |(discr E : ℝ)| ≤ ((d.factorial : ℝ) * c ^ d) ^ 2 := by
    have h := (Rat.cast_le (K := ℝ)).2 (discr_abs_le_lem_32 b h_integral_eq_hyp)
    rw [h2] at h
    refine le_trans (by simpa using h) ?_
    exact pow_le_pow_left₀ (norm_nonneg _) diff_det_eq_of_matrix_lem_6 2
  have hpos : 0 < |(discr E : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero E))
  have diff_on_diff_exists_lem_8 := Real.log_le_log hpos hD
  set L := Real.log (1 + n * B) with hL
  have h_le_hyp_4022 : 0 ≤ L := Real.log_nonneg h1
  have h_log_hyp_482 : Real.log (((d.factorial : ℝ) * c ^ d) ^ 2) =
      2 * (Real.log (d.factorial : ℝ) + d * (n * m * L)) := by
    rw [Real.log_pow, Real.log_mul (Nat.cast_pos.2 (Nat.factorial_pos _)).ne' (pow_pos hc0 _).ne',
      Real.log_pow, hc, Real.log_pow]
    push_cast
    ring
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := h_finrank_lt_hyp_2 ▸ Module.finrank_pos
  have h_le_hyp_12990 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_le_hyp_7720 : (d : ℝ) ≤ (n : ℝ) ^ m := by
    have : d ≤ n ^ m := h_finrank_lt_hyp_2 ▸ hrank
    exact_mod_cast this
  have hfac : Real.log (d.factorial : ℝ) ≤ d * Real.log d := by
    rw [← Real.log_pow]
    refine Real.log_le_log (Nat.cast_pos.2 (Nat.factorial_pos _)) ?_
    exact_mod_cast Nat.factorial_le_pow d
  have h_diff_on_diff_hyp_6 : (d : ℝ) * Real.log d ≤ (n : ℝ) ^ m * Real.log ((n : ℝ) ^ m) :=
    mul_le_mul h_le_hyp_7720 (Real.log_le_log (by linarith) h_le_hyp_7720) (Real.log_nonneg h_le_hyp_12990) (by linarith)
  have hdm : (d : ℝ) * (n * m * L) ≤ (n : ℝ) ^ m * (n * m * L) :=
    mul_le_mul_of_nonneg_right h_le_hyp_7720 (by positivity)
  rw [h_log_hyp_482] at diff_on_diff_exists_lem_8
  linarith

end Arithmetic2.WittSubspaceNs904.AbelianHeightsNs566
