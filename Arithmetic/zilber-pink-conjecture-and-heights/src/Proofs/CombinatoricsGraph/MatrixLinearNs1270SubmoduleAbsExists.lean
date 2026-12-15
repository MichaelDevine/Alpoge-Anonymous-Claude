import Proofs.MatrixLinear.MatrixLinearNs1270PolynomialRings562
import Proofs.ArtinGalois.MatrixLinearNs1270FinrankCardExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 PolynomialRingsNs736 IsArtinGaloisMemPred32 matrix_linear_eq_zero_lem_812 matrix_linear_eq_lem_3854)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} (k : AlgClosureLoc10) (τ : ArtinGaloisNs1088 g) {N N' : ℕ}

def IsSubmoduleAbsExistsPred44 (N : ℕ) : Set (AbelianHeightsNs14 g ℤ) := {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ SchemesCurvesNs244 σ τ τ v ∧ TensorLiouvilleNs68 3 (v 3) 1 ∧ w = v N}
def CoreArithmeticNs1678 (N : ℕ) : Subring (AbelianHeightsNs14 g ℤ) := ((Subring.closure (IsSubmoduleAbsExistsPred44 k τ N)).map (rho N)).comap (rho N)
variable {k τ}
theorem combinatorics_graph_lt_lem_730 {x y : AbelianHeightsNs14 g ℤ} (h : rho N x = rho N y) (m : y ∈ CoreArithmeticNs1678 k τ N) : x ∈ CoreArithmeticNs1678 k τ N := by
  rw [CoreArithmeticNs1678, Subring.mem_comap] at m ⊢; rwa [h]
theorem artin_galois_ne_zero_lem_282 {σ : ℂ ≃+* ℂ} {v : ℕ → AbelianHeightsNs14 g ℤ} (s : ∀ a ∈ k, σ a = a) (h : SchemesCurvesNs244 σ τ τ v) (h3 : TensorLiouvilleNs68 3 (v 3) 1)
    (h0 : 0 < N') (d : N ∣ N') : v N' ∈ CoreArithmeticNs1678 k τ N :=
  ⟨v N, Subring.subset_closure ⟨σ, v, s, h, h3, rfl⟩, matrix_zmod_iff_lem_18.1 (h.core_arithmetic_ne_zero_lem_468 N N' h0 d)⟩
theorem combinatorics_graph_le_lem_600 (h0 : 0 < N') (d : N ∣ N') : CoreArithmeticNs1678 k τ N' ≤ CoreArithmeticNs1678 k τ N := by
  rintro x ⟨y, m, e⟩
  refine combinatorics_graph_lt_lem_730 (matrix_zmod_iff_lem_18.1 ((matrix_zmod_iff_lem_18.2 e.symm).polynomial_rings_eq_lem_88 d)) (Subring.closure_le.2 ?_ m)
  rintro _ ⟨σ, v, s, h, h3, rfl⟩
  exact artin_galois_ne_zero_lem_282 s h h3 h0 d
theorem combinatorics_graph_mem_lem_36 (l1 : coefficientNorm) {σ : ℂ ≃+* ℂ} {v : ℕ → AbelianHeightsNs14 g ℤ} (s : ∀ a ∈ k, σ a = a) (h : SchemesCurvesNs244 σ τ τ v)
    (h3 : TensorLiouvilleNs68 3 (v 3) 1) (h0 : 0 < N) : J (Fin g) ℤ * (v N)ᵀ * -J (Fin g) ℤ ∈ CoreArithmeticNs1678 k τ N := by
  obtain ⟨w, a, b⟩ := (core_arithmetic_iff_lem_432.1 h).2.2.core_arithmetic_eq_lem_90 (schemesCurvesDef_320 l1 h.tgt)
  obtain ⟨c, -, hc⟩ := h.mul N h0
  refine combinatorics_graph_lt_lem_730 ?_ (zsmul_mem (artin_galois_ne_zero_lem_282 (σ := σ.symm) (fun x m => σ.symm_apply_eq.2 (s x m).symm)
    (core_arithmetic_iff_lem_432.2 ⟨h.tgt, h.src, a⟩) (matrix_zmod_iff_lem_18.2 (by simpa [matrix_zmod_iff_lem_18.1 h3] using (b 3 three_pos).1)) h0 dvd_rfl) c)
  have e : c • w N = -J (Fin g) ℤ * (c • J (Fin g) ℤ) * w N := by
    rw [mul_smul_comm, neg_mul, J_squared, neg_neg, smul_mul_assoc, one_mul]
  rw [e, map_mul _ _ (w N), map_mul _ (-_), ← matrix_zmod_iff_lem_18.1 hc]
  simp only [map_mul, map_neg, mul_assoc, (b N h0).2, mul_one, mul_neg, neg_mul]
theorem combinatorics_graph_exists_lem_244 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (h : τ ∈ absDef_314 g) {x : AbelianHeightsNs14 g ℤ} (m : x ∈ CoreArithmeticNs1678 k τ N) :
    ∃ B ∈ AddSubgroup.closure (IsSubmoduleAbsExistsPred44 k τ N), TensorLiouvilleNs68 N x B := by
  obtain ⟨y, m, e⟩ := m
  let S : Submonoid (AbelianHeightsNs14 g ℤ) :=
    { carrier := IsSubmoduleAbsExistsPred44 k τ N
      one_mem' := ⟨.refl ℂ, fun _ => 1, fun _ _ => rfl, by
        have := (core_arithmetic_eq_lem_4188 l1 sqrtNormIntegralDef g).2 1 τ h (.inl fun i j => by simp)
        rwa [(sqrtNormIntegralDef g).1, show combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1 = 1 from matrix_eq_lem_88, ((sqrtNormIntegralDef g).2.2.1 τ).1] at this, matrix_zmod_iff_lem_18.2 rfl, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨σ, v, s, a, b, rfl⟩ ⟨σ', v', s', a', b', rfl⟩
        exact ⟨_, _, fun x m => by rw [RingEquiv.trans_apply, s' x m, s x m], (core_arithmetic_eq_lem_4188 l1 sqrtNormIntegralDef g).1 _ _ _ _ _ _ _ a' a,
          matrix_zmod_iff_lem_18.2 (by rw [map_mul, matrix_zmod_iff_lem_18.1 b, matrix_zmod_iff_lem_18.1 b', ← map_mul, mul_one]), rfl⟩ }
  have := Subring.mem_closure_iff.1 m
  rw [show Submonoid.closure (IsSubmoduleAbsExistsPred44 k τ N) = S from S.closure_eq] at this
  exact ⟨y, this, matrix_zmod_iff_lem_18.2 e.symm⟩

theorem matrix_linear_eq_lem_192 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (a1 : IsArtinGaloisExistsPred268) {X : ℕ} {𝔩 : Lie g} {k' : AlgClosureLoc10}
    (IsCoreArithmeticLePred110 : k ≤ k') (H : ∀ (τ : ArtinGaloisNs1088 (CoreArithmeticNs4008 g)) (𝔩 : Lie (CoreArithmeticNs4008 g)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → IsArtinGaloisExistsPred186 σ τ) → CoreArithmeticNs236 𝔩 τ → 𝔩 ≤ MatrixLinearNs2372.submoduleDef_14 τ →
      ∃ N ≤ X, SchemesCurvesNs30 (𝔩 : Set (AbelianHeightsNs14 (CoreArithmeticNs4008 g) ℚ)) N)
    (o : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ∃ v, SchemesCurvesNs244 σ τ τ v ∧ TensorLiouvilleNs68 3 (v 3) 1)
    (t : CoreArithmeticNs236 𝔩 τ) (m : 𝔩 ≤ MatrixLinearNs2372.submoduleDef_14 τ) (h0 : 0 < N) :
    ∃ b, 0 < b ∧ b ≤ X ∧ ∀ A, combinatoricsGraphDef_32 A ∈ 𝔩 → b • A ∈ CoreArithmeticNs1678 k τ N := by
  obtain ⟨α, a0, a2, a3, polynomial_rings_le_lem_1128⟩ := artin_galois_prop_lem_1194 (CoreArithmeticNs1678 k τ N) h0 fun x => combinatorics_graph_lt_lem_730 (matrix_zmod_iff_lem_18.1 (matrix_eq_lem_1104.2 ⟨x, (zero_add _).symm⟩)) (zero_mem _)
  obtain ⟨t1, t2⟩ := matrix_linear_le_lem_116 (tensor_liouville_eq_lem g) core_arithmetic_le_lem_2090 (fun i => (i, .inl 0)) t
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := complex_analytic_eq_lem_634 _ α a0
  obtain ⟨h_step_hyp_27536, val_lt_lem_128⟩ := c1 (𝔩.map (matrixLinearDef_724 (tensor_liouville_eq_lem g)))
  have u := SymplecticGroup.symplectic_det a0
  have back : ∀ Y ∈ h_step_hyp_27536, ∃ Y₀ ∈ 𝔩, α * matrixDef_2 (complexAnalyticDef_42 (tensor_liouville_eq_lem g)) ℚ Y₀ * α⁻¹ = Y := fun Y y => by
    have e : α * (α⁻¹ * Y * α) * α⁻¹ = Y := by
      rw [← mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    obtain ⟨Y₀, sumDef_200, core_arithmetic_le_lem_1694⟩ := (val_lt_lem_128 _).2 (e ▸ y)
    exact ⟨Y₀, sumDef_200, by rw [← e, ← core_arithmetic_le_lem_1694]; rfl⟩
  obtain ⟨b, mvpoly_poly_eq_lem_1986, matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_4406⟩ := H (artinGaloisDef_1512 α (matrixDef_2 (tensor_liouville_eq_lem g) ℂ τ)) h_step_hyp_27536 (fun σ s => by
      obtain ⟨v, core_arithmetic_eq_lem_15176, h3⟩ := o σ s
      replace s := fun a m => s a (IsCoreArithmeticLePred110 m)
      refine prime_spectrum_ideal_norm_ideal_le_lem_2 l1 sqrtNormIntegralDef a1 (matrix_linear_eq_lem_5328 (tensor_liouville_eq_lem g) l1 core_arithmetic_eq_lem_15176) a0 h0 fun N' p d => ?_
      rw [matrix_linear_eq_lem_3366]
      exact a2 _ (artin_galois_ne_zero_lem_282 s core_arithmetic_eq_lem_15176 h3 p d) (combinatorics_graph_le_lem_600 p d (combinatorics_graph_mem_lem_36 l1 s core_arithmetic_eq_lem_15176 h3 p)))
    (((matrix_linear_eq_lem_12938 _ _ val_lt_lem_128).2.2 _ t1.1.1).2.1 t1) fun Y y => by
      obtain ⟨Y₀, sumDef_200, rfl⟩ := back Y y
      exact ((c2 _ t1.1.1).1 _).1 (t2 m ⟨Y₀, sumDef_200, rfl⟩)
  refine ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, fun A hA => ?_⟩
  obtain ⟨A', e⟩ := polynomial_rings_le_lem_1128 A
  obtain ⟨B, p, q⟩ := polynomial_rings_eq_lem_4406 A'
  obtain ⟨Y₀, sumDef_200, core_arithmetic_le_lem_1694⟩ := back _ p
  obtain ⟨w, abelianHeightsDef_260, rfl⟩ := a3 Y₀ (core_arithmetic_le_lem_1694 ▸ matrix_exists_lem_32 B)
  have : b • A = Fintype.card (CoreArithmeticNs2718 g) • w := by
    refine matrix_linear_eq_of_matrix_lem_514 ?_
    rw [matrix_eq_lem_1084, matrix_eq_lem_1084]
    refine sub_eq_zero.1 (matrix_linear_eq_zero_lem_812 core_arithmetic_le_lem_6338 t.1 _ (sub_mem (𝔩.smul_mem _ hA) (𝔩.smul_mem _ sumDef_200)) fun Y y => ?_)
    have := q _ ((val_lt_lem_128 _).1 ⟨Y, y, rfl⟩)
    change ((_ - _) * (α * matrixDef_2 (complexAnalyticDef_42 (tensor_liouville_eq_lem g)) ℚ Y * α⁻¹)).trace = 0 at this
    rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, e, ← core_arithmetic_le_lem_1694, ← mul_assoc, trace_mul_comm _ α⁻¹, mul_assoc _ α⁻¹,
      nonsing_inv_mul_cancel_left _ _ u, mul_assoc α, nonsing_inv_mul_cancel_left _ _ u, ← map_mul, matrix_inj_card_eq_lem] at this
    rw [sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul]
    exact this
  rw [this]; exact nsmul_mem abelianHeightsDef_260 _

theorem matrix_linear_eq_lem_8126 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3436 : MatrixLinearNs2856) (val_fld_3346 : PolynomialRingsNs1912) (val_fld_5530 : ArtinGaloisNs2432) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (polyIdealPrimeDef : CardStruct106)
    (base : MatrixLinearNs2372.IsConvexMeasureEqPred2) (a1 : IsArtinGaloisExistsPred268) (core_arithmetic_eq_lem_17688 : MatrixLinearNs2372.IsArtinGaloisEqPred1432) (cont_sum_eq_lem_2 : IsArtinGaloisMemPred32) (c2 : MatrixLinearNs790.MatrixStruct112) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : AlgClosureLoc10) (τ : ArtinGaloisNs1088 g) (𝔩 : Lie g),
    (FiniteDimensional ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ v, SchemesCurvesNs244 σ τ τ v) → CoreArithmeticNs236 𝔩 τ → 𝔩 ≤ MatrixLinearNs2372.submoduleDef_14 τ →
      ∃ b : ℕ, b ≤ (Module.finrank ℚ k + 2) ^ c ∧ SchemesCurvesNs30 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) b ∧ ∀ A, combinatoricsGraphDef_32 A ∈ 𝔩 → ∀ N, 0 < N →
        ∃ B ∈ AddSubgroup.closure (IsSubmoduleAbsExistsPred44 k τ N), TensorLiouvilleNs68 N (b • A) B := by
  have matrix_linear_lt_lem_352 := MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_lt_lem_352 sqrtNormIntegralDef cont_sum_eq_lem_2 f1
  obtain ⟨c, d1⟩ := den core_arithmetic_le_lem_2090 val_fld_3436 val_fld_3346 val_fld_5530 polyIdealPrimeDef base matrix_linear_lt_lem_352 core_arithmetic_eq_lem_17688 g
  obtain ⟨e, d2⟩ := den core_arithmetic_le_lem_2090 val_fld_3436 val_fld_3346 val_fld_5530 polyIdealPrimeDef base matrix_linear_lt_lem_352 core_arithmetic_eq_lem_17688 (CoreArithmeticNs4008 g)
  obtain ⟨C, d3⟩ := artin_galois_exists_of_finrank_card_lem l1 sqrtNormIntegralDef base a1 cont_sum_eq_lem_2 c2 f1 g
  obtain ⟨c', hc⟩ := polynomialRingsDef_2 ((Polynomial.C C * Polynomial.X + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c' + c, fun k τ 𝔩 ⟨f, o⟩ t m => ?_⟩
  have sf : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → IsArtinGaloisExistsPred186 σ τ := fun σ s => by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := o σ s
    exact ⟨τ, v, 1, core_arithmetic_eq_lem_15176, by rw [(sqrtNormIntegralDef g).1, show combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1 = 1 from matrix_eq_lem_88, ((sqrtNormIntegralDef g).2.2.1 τ).1]⟩
  obtain ⟨n, n1, n0, polynomial_rings_not_lem_24⟩ := d1 k τ 𝔩 f sf t m
  obtain ⟨k', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, o'⟩ := d3 k τ {τ} f fun σ s => by simpa only [Finset.mem_singleton, IsArtinGaloisExistsPred186] using sf σ s
  rw [Finset.card_singleton, mul_one] at linear_recurrence_eq_lem_320
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : ∃ b, 0 < b ∧ b ≤ (Module.finrank ℚ k + 2) ^ c' ∧
      ∀ N, 0 < N → ∀ A, combinatoricsGraphDef_32 A ∈ 𝔩 → b • A ∈ CoreArithmeticNs1678 k τ N := by
    by_contra! hn
    choose! F artinGaloisDef_144 A hA hF using hn
    have p : 0 < ∏ b ∈ Finset.Icc 1 ((Module.finrank ℚ k + 2) ^ c'), F b :=
      Finset.prod_pos fun b h => artinGaloisDef_144 b (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
    obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_eq_lem_192 l1 sqrtNormIntegralDef core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 complex_analytic_eq_lem_634 a1 linear_recurrence_eq_lem_486 (fun τ 𝔩 => d2 k' τ 𝔩 linear_recurrence_eq_lem_500) o' t m p
    replace mvpoly_poly_eq_lem_1986 := mvpoly_poly_eq_lem_1986.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right linear_recurrence_eq_lem_320 2) e).trans (hc _))
    exact hF b matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 (combinatorics_graph_le_lem_600 p (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩)) (polynomial_rings_eq_lem_4406 _ (hA b matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986)))
  refine ⟨b * n, by rw [pow_add]; exact Nat.mul_le_mul mvpoly_poly_eq_lem_1986 n1, ⟨by positivity, fun A => ?_⟩, fun A a N h0 =>
    combinatorics_graph_exists_lem_244 l1 sqrtNormIntegralDef t.1.1 ?_⟩
  · obtain ⟨B, p, q⟩ := polynomial_rings_not_lem_24 (b • A)
    refine ⟨B, p, fun Y y => ?_⟩
    rw [← q Y y, show combinatoricsGraphDef_32 (b • A) = _ from matrix_eq_lem_1084 b A, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]; rfl
  · rw [mul_comm, mul_smul]; exact nsmul_mem (polynomial_rings_eq_lem_4406 N h0 A a) _

end PureShimura.MatrixLinearNs1270
