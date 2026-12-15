module
public import Proofs.MatrixLinear.CurveReductionSubmoduleEq24
public import Proofs.MatrixLinear.CurveReductionMatrixLinearEqPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L]

variable {ι : Type} [Fintype ι] {x : K} {y : ι → K}

omit [IsScalarTower F K L] [Algebra.IsPushout F K k L] in
private theorem mvpoly_poly_supp_exists_lem (π : k →ₗ[F] F) (p : k[X]) : ∃ q : F[X], ∀ i, q.coeff i = π (p.coeff i) := by
  classical
  refine ⟨∑ i ∈ p.support, monomial i (π (p.coeff i)), fun n => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [notMem_support_iff.mp hn, map_zero]

omit [Algebra F L] [IsScalarTower F k L] [IsScalarTower F K L] [Algebra.IsPushout F K k L] in
private theorem matrix_linear_eq_of_coeff_lem_10 {π : k →ₗ[F] F} {ρ : L →ₗ[K] K}
    (hρ : ∀ c : k, ρ (algebraMap k L c) = algebraMap F K (π c)) (p : k[X]) (q : F[X])
    (hq : ∀ i, q.coeff i = π (p.coeff i)) (x u : K) :
    ρ (aeval (algebraMap K L x) p * algebraMap K L u) = aeval x q * u := by
  have IsPolyCoeffNatDegLePred6 : q.natDegree < p.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_)
    rw [hq, coeff_eq_zero_of_natDegree_lt hN, map_zero]
  rw [aeval_eq_sum_range' (Nat.lt_succ_self _), aeval_eq_sum_range' IsPolyCoeffNatDegLePred6, Finset.sum_mul, Finset.sum_mul,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq, Algebra.smul_def, Algebra.smul_def, mul_assoc, mul_assoc, ← map_pow, ← map_mul, mul_comm,
    ← Algebra.smul_def, LinearMap.map_smul, hρ, smul_eq_mul, mul_comm]

variable (F) in
theorem IsFrame.matrix_linear_prop_lem [CoreArithmeticNs2252 k L] (h : R.IsFrame (algebraMap K L x) fun j => algebraMap K L (y j))
    (f : K) : ∃ (B : F[X]) (c : ι → F[X]), B ≠ 0 ∧ aeval x B * f = ∑ j, aeval x (c j) * y j := by
  classical
  set abelianHeightsDef_238 := algebraMap K L x
  have hmem : algebraMap K L f ∈ Submodule.span k⟮abelianHeightsDef_238⟯ (Set.range fun j => algebraMap K L (y j)) := by
    rw [h.submodule_eq_lem_234]
    trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
  have h_eq_hyp_7502 : ∀ j, ∃ r s : k[X], s ≠ 0 ∧ aeval abelianHeightsDef_238 s * (a j : L) = aeval abelianHeightsDef_238 r := by
    intro j
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k _).mp (a j).2
    by_cases hs : aeval abelianHeightsDef_238 s = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hrs, hs]⟩
    · exact ⟨r, s, fun h0 => hs (by rw [h0, map_zero]), by rw [hrs, mul_div_cancel₀ _ hs]⟩
  choose r s hs hrs using h_eq_hyp_7502
  have hB0 : (∏ j, s j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs j
  have e0 : aeval abelianHeightsDef_238 (∏ j, s j) * algebraMap K L f =
      ∑ j, aeval abelianHeightsDef_238 (r j * ∏ i ∈ Finset.univ.erase j, s i) * algebraMap K L (y j) := by
    rw [← ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ← Finset.mul_prod_erase _ s (Finset.mem_univ j),
      map_mul, map_mul, ← hrs j]
    ring
  set b := (∏ j, s j).leadingCoeff
  have hb : b ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  have e1 : aeval abelianHeightsDef_238 (C b⁻¹ * ∏ j, s j) * algebraMap K L f =
      ∑ j, aeval abelianHeightsDef_238 (C b⁻¹ * (r j * ∏ i ∈ Finset.univ.erase j, s i)) * algebraMap K L (y j) := by
    simp only [map_mul (aeval abelianHeightsDef_238) (C b⁻¹), aeval_C, mul_assoc, e0, Finset.mul_sum]
  have h1 : (C b⁻¹ * ∏ j, s j).coeff (∏ j, s j).natDegree = 1 := by
    rw [coeff_C_mul, ← leadingCoeff, inv_mul_cancel₀ hb]
  obtain ⟨π, ρ, h_step_hyp_15080, hρ⟩ := sum_eventually_lem_16 F K k L
  obtain ⟨B, hB⟩ := mvpoly_poly_supp_exists_lem π (C b⁻¹ * ∏ j, s j)
  choose c hc using fun j => mvpoly_poly_supp_exists_lem π (C b⁻¹ * (r j * ∏ i ∈ Finset.univ.erase j, s i))
  refine ⟨B, c, fun h0 => ?_, ?_⟩
  · have := hB (∏ j, s j).natDegree
    rw [h0, coeff_zero, h1, h_step_hyp_15080] at this
    exact zero_ne_one this
  · have e2 := congrArg ρ e1
    rw [matrix_linear_eq_of_coeff_lem_10 hρ _ B hB x f, map_sum] at e2
    rw [e2]
    exact Finset.sum_congr rfl fun j _ => matrix_linear_eq_of_coeff_lem_10 hρ _ (c j) (hc j) x (y j)

variable (F) in
theorem IsFrame.witt_subspace_exists_of_supp_lem (h : R.IsFrame (algebraMap K L x) fun j => algebraMap K L (y j)) {f : K}
    {c : ι → k[X]} (hc : algebraMap K L f = ∑ j, aeval (algebraMap K L x) (c j) * algebraMap K L (y j)) :
    ∃ c' : ι → F[X], ∀ j, (c' j).map (algebraMap F k) = c j := by
  classical
  have hli : LinearIndependent k fun q : ℕ × ι => algebraMap K L (x ^ q.1 * y q.2) := by
    simpa only [map_mul, map_pow] using h.lin_indep_eq_lem_102.lin_indep_eq_lem_90
  obtain ⟨N, hN⟩ : ∃ N, ∀ j, (c j).natDegree < N :=
    ⟨Finset.univ.sup (fun j => (c j).natDegree) + 1,
      fun j => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (c j).natDegree) (Finset.mem_univ j))⟩
  have hsum : algebraMap K L f = ∑ q ∈ Finset.range N ×ˢ Finset.univ,
      (c q.2).coeff q.1 • algebraMap K L (x ^ q.1 * y q.2) := by
    rw [hc, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_eq_sum_range' (hN j), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, smul_mul_assoc]
  have hcoeff : ∀ j n, (c j).coeff n ∈ Set.range (algebraMap F k) := by
    intro j n
    by_cases hn : n < N
    · exact matrix_linear_mem_of_lin_indep_sum_lem_2 F hli (c := fun q => (c q.2).coeff q.1) (i := (n, j)) hsum
        (Finset.mk_mem_product (Finset.mem_range.mpr hn) (Finset.mem_univ j))
    · rw [coeff_eq_zero_of_natDegree_lt ((hN j).trans_le (not_lt.mp hn))]
      exact ⟨0, map_zero _⟩
  choose c' hc' using fun j => (mem_lifts (c j)).mp ((lifts_iff_coeff_lifts (c j)).mpr (hcoeff j))
  exact ⟨c', hc'⟩

variable (F) in
theorem IsFrame.matrix_linear_eq_lem_2412 [CoreArithmeticNs2252 k L]
    (h : R.IsFrame (algebraMap K L x) fun j => algebraMap K L (y j)) {f : K} (hf : f ≠ 0) :
    ∃ c : F, R.artinGaloisDef_2 (algebraMap K L (c • f)) = 1 := by
  classical
  obtain ⟨B, c, hB, e⟩ := h.matrix_linear_prop_lem F f
  have matrix_linear_mem_lem_1702 : Transcendental k (algebraMap K L x) := matrix_linear_eq_lem_2086 h.val_fld_4866.transcendental
  have e' : aeval (algebraMap K L x) (B.map (algebraMap F k)) * algebraMap K L f =
      ∑ j, aeval (algebraMap K L x) ((c j).map (algebraMap F k)) * algebraMap K L (y j) := by
    simpa only [aeval_map_algebraMap, aeval_algebraMap_apply, map_mul, map_sum] using
      congrArg (algebraMap K L) e
  have hB' : B.map (algebraMap F k) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F k).injective).mpr hB
  have h_ne_zero_hyp_872 : aeval (algebraMap K L x) (B.map (algebraMap F k)) ≠ 0 :=
    fun h0 => hB' (transcendental_iff.mp matrix_linear_mem_lem_1702 _ h0)
  have h_le_hyp_8228 : algebraMap K L f ≠ 0 := (_root_.map_ne_zero _).mpr hf
  have mvpoly_poly_tot_deg_le_lem_206 := mul_ne_zero h_ne_zero_hyp_872 h_le_hyp_8228
  have coeff_ne_zero_of_val_lem : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    rw [Finset.univ_eq_empty, Finset.sum_empty] at e'
    exact mvpoly_poly_tot_deg_le_lem_206 e'
  obtain ⟨-, i, hi⟩ := coeff_exists_lem_12 h.val_fld_4866.transcendental (B.map (algebraMap F k))
  obtain ⟨j, i', hj⟩ := h.coeff_sum_exists_lem_16 fun j => (c j).map (algebraMap F k)
  have hj' : R.artinGaloisDef_2 (aeval (algebraMap K L x) (B.map (algebraMap F k)) * algebraMap K L f) =
      R.artinGaloisDef_2 (algebraMap k L (((c j).map (algebraMap F k)).coeff i')) := by
    rw [e']
    exact hj
  simp only [coeff_map, ← IsScalarTower.algebraMap_apply] at hi hj'
  have h1 : R.artinGaloisDef_2 (algebraMap F L (B.coeff i)) * R.artinGaloisDef_2 (algebraMap K L f) =
      R.artinGaloisDef_2 (algebraMap F L ((c j).coeff i')) := by
    rw [← hi, ← map_mul, hj']
  have hd : R.artinGaloisDef_2 (algebraMap F L ((c j).coeff i')) ≠ 0 := by
    rw [← hj']
    exact (Valuation.ne_zero_iff _).mpr mvpoly_poly_tot_deg_le_lem_206
  refine ⟨B.coeff i / (c j).coeff i', ?_⟩
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, map_div₀, map_mul, map_div₀,
    div_mul_eq_mul_div, h1, div_self hd]

variable (F) in
theorem ArtinGaloisNs2934.matrix_linear_eq_lem_2412 [CoreArithmeticNs2252 k L] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] (h : R.ArtinGaloisNs2934 K) {f : K} (hf : f ≠ 0) :
    ∃ c : F, R.artinGaloisDef_2 (algebraMap K L (c • f)) = 1 := by
  obtain ⟨x, n, y, hy⟩ := h.finrank_matrix_exists_of_submodule_lem
  exact hy.matrix_linear_eq_lem_2412 F hf

theorem ArtinGaloisNs1984.matrix_linear_eq_lem_2412 [CoreArithmeticNs2252 k L] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] {t : L} (h : R.ArtinGaloisNs1984 t) {f : L}
    (hf : f ≠ 0) : ∃ c : k, R.artinGaloisDef_2 (c • f) = 1 := by
  obtain ⟨n, y, hy⟩ := h.finrank_matrix_exists_of_submodule_lem
  have hy' : R.IsFrame (algebraMap L L t) fun j => algebraMap L L (y j) := hy
  obtain ⟨c, hc⟩ := hy'.matrix_linear_eq_lem_2412 k (K := L) hf
  exact ⟨c, hc⟩

end MatrixLinearNs112

end Arithmetic2.CurveReduction
