import Proofs.MatrixLinear.MatrixLinearNs856CoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.CoreArithmetic.LCoreArithmeticEqPart4
import Proofs.MatrixLinear.LMatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs856
open Matrix Finset Complex PureShimura.L PureShimura.LT PureShimura.PolynomialRingsNs606.R ArtinGaloisNs2884 CoreArithmeticNs3164 PureShimura.E.MatrixLinearNs1048
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open PolynomialRingsNs606 (coreArithmeticDef_62 prod_eq_of_matrix_sum_lem IsLinearRecurrenceLePred2 artinGaloisDef_426)
variable {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {t : IsPolynomialRingsEqPred490 D.n ℤ} {a : IsPolynomialRingsEqPred490 D.n ℚ}
theorem matrix_linear_eq_lem_2186 (h : a ∈ D.cen U) : ∀ b ∈ coreArithmeticDef_62 D U, ad D.L ℚ a *ᵥ b = 0 :=
  (matrix_linear_le_of_card_lem_2 (V := LinearMap.ker (ad D.L ℚ a).mulVecLin)).2 fun ω m b u => by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, ← mvpoly_poly_eq_lem_914.1 m, ← mulVec_mulVec, matrix_eq_lem_1910, matrix_linear_iff_lem_1120.1 h b u, neg_zero, mulVec_zero]
theorem matrix_linear_eq_zero_lem_686 {n : ℕ} {x : IsPolynomialRingsEqPred490 n ℂ} (h : x ∈ core_arithmetic_le_lem ⊥) : x = 0 := (submodule_le_lem_38 (S := ⊥)).2 (fun a m => by rw [m]; exact map_zero _) h
theorem matrix_linear_eq_lem_14116 {n N : ℕ} {A : CoreArithmeticNs1920 n ℤ} {α : CoreArithmeticNs1920 n ℚ} (h : PolynomialRingsNs1684.matrixMatrixDef_106 A = (N : ℚ) • α) : PolynomialRingsNs1866 N (polynomial_rings_eq_of_matrix_lem_166 α) := fun i j => by
  rw [show ((N : ℂ) • polynomial_rings_eq_of_matrix_lem_166 α) i j = (A i j : ℂ) by simpa [polynomial_rings_eq_of_matrix_lem_166, PolynomialRingsNs1684.matrixMatrixDef_106] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ h i j).symm]
  exact isIntegral_intCast _

set_option maxHeartbeats 800000 in
theorem surj_iff_lem_2 (ty : IsLinearRecurrenceLePred2) (el : artinGaloisDef_426) (pl : IsFinrankLogPrimeExistsPred) : IsArtinGaloisExistsPred156 := by
  intro D
  have core_arithmetic_le_lem_6338 := complex_analytic_eq_lem_476 matrix_linear_eq_lem_10916 submodule_eq_lem_448 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478
  have val_fld_3346 := matrix_linear_exists_lem_1212 matrix_linear_eq_lem_10916 submodule_eq_lem_448 core_arithmetic_le_lem_6338 (matrix_linear_le_lem_2076 matrix_linear_eq_lem_10916 submodule_eq_lem_448 core_arithmetic_eq_lem_4782)
  obtain ⟨c₀, el⟩ := el D
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ i, ∑ j, (matrix_linear_mem_lem_2370 D.L ℤ i j).natAbs := ⟨_, rfl⟩
  refine ⟨(K + 2 + 1 + 1) * c₀ + 1, fun y U t B E q e x 𝔱 δ R F gp fa tr IsMvpolyPolyCoeffNeZeroPred => ?_⟩
  have h_mem_hyp_1832 := gp.IsSumPrimeExistsPred2.1.1
  have s := matrix_linear_mem_lem_1614 val_fld_3346 h_mem_hyp_1832
  have h := submodule_iff_lem_190.1 fa
  obtain ⟨⟨t1, t2⟩, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := gp.core_arithmetic_eq_lem_13896
  have tt : submoduleDef_248 t ∈ prod_eq_of_matrix_sum_lem D U t := ⟨t1, matrix_linear_eq_zero_lem_986 _⟩
  have tV : ∀ a ∈ prod_eq_of_matrix_sum_lem D U t, ∀ b ∈ coreArithmeticDef_62 D U ⊔ prod_eq_of_matrix_sum_lem D U t, ad D.L ℚ a *ᵥ b = 0 := fun a m =>
    sup_le (c := LinearMap.ker (ad D.L ℚ a).mulVecLin) (matrix_linear_eq_lem_2186 m.1) fun b k => matrix_linear_lt_lem_352 a m b k.2
  have h_ne_hyp_412 : ∀ a ∈ coreArithmeticDef_62 D U ⊔ prod_eq_of_matrix_sum_lem D U t, ∀ b ∈ coreArithmeticDef_62 D U ⊔ prod_eq_of_matrix_sum_lem D U t, ad D.L ℚ a *ᵥ b ∈ coreArithmeticDef_62 D U := fun a m b k => by
    obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 m
    rw [matrix_linear_eq_lem_7480, add_mulVec, tV a' a2 b k, add_zero]
    obtain ⟨b, mvpoly_poly_eq_lem_1986, b', polynomial_rings_eq_lem_4406, rfl⟩ := Submodule.mem_sup.1 k
    rw [mulVec_add, matrix_eq_lem_1910 a b', matrix_linear_eq_lem_2186 polynomial_rings_eq_lem_4406.1 a a1, neg_zero, add_zero]
    exact (matrix_linear_eq_lem_5026 h_mem_hyp_1832.1).2.1 a a1 b mvpoly_poly_eq_lem_1986
  have h_le_hyp_9362 : prod_eq_of_matrix_sum_lem D U t ≤ 𝔱 := fun a m => tr.tor.2.1 ▸ matrix_linear_iff_lem_1120.2 fun b k => by rw [matrix_eq_lem_1910, tV a m b (tr.sub.2 k), neg_zero]
  have PolynomialRingsNs2228 : ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 := t2 _ t1 (matrix_linear_eq_zero_lem_986 _)
  have artin_galois_eq_lem_1714 := fun e fa => (ty D U y gp.IsSumPrimeExistsPred2.1).2 e (coreArithmeticDef_62 D U ⊔ prod_eq_of_matrix_sum_lem D U t) x 𝔱 fa ⟨h_mem_hyp_1832.1.1, fun a m b k => Submodule.mem_sup_left (h_ne_hyp_412 a m b k), by
    obtain ⟨a, a1, a2⟩ := (core_arithmetic_le_lem_6338 D U y h_mem_hyp_1832.1).2.2.1
    rw [matrix_linear_eq_lem_5590, ← add_sub_cancel a y]
    refine Submodule.add_mem_sup (matrix_linear_iff_lem_238.2 matrix_linear_le_lem_1296 a1) (submodule_eq_lem_226.ge ⟨a2, matrix_linear_iff_lem_1258.2 fun φ => ?_⟩)
    rw [LinearMap.mem_ker, mulVecLin_apply, matrix_eq_lem_1910, ← submodule_mem_lem_92, matrix_linear_eq_lem_7996, sub_mulVec, PolynomialRingsNs2228, matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 t1) a a1, sub_zero,
      neg_eq_zero]
    exact funext fun _ => map_zero φ⟩ (fun a m b k => h_ne_hyp_412 a m b (Submodule.mem_sup_left k))
    ⟨tr.sub.1.1, matrix_linear_iff_lem_238.2 le_sup_left tr.sub.1.2⟩ tr.tor.1 tr.tor.2.1 tr.sub.2
  obtain ⟨matrix_linear_le_lem_1950, ε, σ, μ, ν, h_eq_hyp_8616, h_eq_hyp_6226, h_step_hyp_36126, h_step_hyp_27570, hμ, sl, val_fld_3136, h_eq_hyp_9326, h_le_hyp_15272, matrixLinearDef_510, kind⟩ := artin_galois_eq_lem_1714 e fa
  have h_step_hyp_17078 : ∀ a ∈ core_arithmetic_le_lem 𝔱, ∀ b ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U), matrix_linear_le_of_matrix_lem_2 D.L a b ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U) :=
    matrix_linear_mem_lem_540 fun a m b k => h_ne_hyp_412 a (tr.sub.2 m) b (Submodule.mem_sup_left k)
  have sumDef_266 : ∀ a ∈ core_arithmetic_le_lem (prod_eq_of_matrix_sum_lem D U t), ∀ b ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U), matrix_linear_le_of_matrix_lem_2 D.L a b = 0 := fun a m b k =>
    matrix_linear_eq_zero_lem_686 (matrix_linear_mem_lem_540 (V := prod_eq_of_matrix_sum_lem D U t) (W' := ⊥) (fun a m => matrix_linear_eq_lem_2186 m.1) a m b k)
  have h_step_hyp_23944 : ∀ P : Submodule ℂ (CoreArithmeticNs1920 D.n ℂ), (∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, polynomial_rings_eq_of_matrix_lem_166 ω ∈ P) → ε ∈ P := fun P k =>
    Submodule.span_le.2 (by rintro _ ⟨ω, m, rfl⟩; exact k ω m) h_step_hyp_36126
  have h_mem_hyp_382 : ε ∈ cen D.L ℂ := fun a => h_step_hyp_23944 (LinearMap.eqLocus (LinearMap.mulRight ℂ _) (LinearMap.mulLeft ℂ _)) fun ω m =>
    (submodule_le_lem_38 (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (polynomial_rings_eq_of_matrix_lem_166 ω) ∘ₗ matrixDef_478 D.L ℂ) (LinearMap.mulRight ℂ (polynomial_rings_eq_of_matrix_lem_166 ω) ∘ₗ matrixDef_478 D.L ℂ))).2
      (fun b _ => by
        change polynomial_rings_eq_of_matrix_lem_166 ω * ad D.L ℂ (matrixLinearDef_828 _ b) = ad D.L ℂ (matrixLinearDef_828 _ b) * polynomial_rings_eq_of_matrix_lem_166 ω
        rw [matrix_linear_eq_lem_13454]; exact (matrix_eq_lem_2202 _ _).symm.trans ((congrArg polynomial_rings_eq_of_matrix_lem_166 (m b)).trans (matrix_eq_lem_2202 _ _))) (convex_measure_iff_lem_52.2 fun _ => trivial)
  have h_step_hyp_20680 : ∀ a b, matrix_linear_le_of_matrix_lem_2 D.L a (ε *ᵥ b) = ε *ᵥ matrix_linear_le_of_matrix_lem_2 D.L a b := fun a b => by rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, mulVec_mulVec, mulVec_mulVec, h_mem_hyp_382]
  have h_step_hyp_20110 : ∀ V : MatrixLinearNs1520 D.n, (∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, ∀ a ∈ V, ω *ᵥ a ∈ V) → ∀ a ∈ core_arithmetic_le_lem V, ε *ᵥ a ∈ core_arithmetic_le_lem V := fun V k a m =>
    h_step_hyp_23944 ((core_arithmetic_le_lem V).comap ((mulVecBilin ℂ ℂ).flip a)) fun ω o => artin_galois_iff_lem_156 (fun b u => submodule_matrix_mem_lem_24 ω b ▸ submodule_le_lem_132 (k ω o b u)) a m
  have h_mem_hyp_806 : ∀ a ∈ core_arithmetic_le_lem 𝔱, ε *ᵥ a ∈ core_arithmetic_le_lem 𝔱 := fun a m => matrix_linear_mem_lem_1450 R fun b k => by rw [h_step_hyp_20680, matrix_linear_le_of_matrix_lem_2, (R.norm_le_of_matrix_abs_lem_2 b k).1 a m, mulVec_zero]
  have h_eq_hyp_8654 := h_step_hyp_20110 _ fun ω o => matrix_linear_mem_lem_2596 (U := U) (mvpoly_poly_eq_lem_914.2 o)
  have complexAnalyticDef_58 := finrank_submodule_matrix_exists_lem R h.id fun a m => h.matrix_linear_mem_lem_14 s (h_step_hyp_17078 a m)
  obtain ⟨i, hi⟩ : ∃ i, e *ᵥ R.z i = R.z i := by_contra fun d => by
    have k : ∀ b, e *ᵥ b ∈ core_arithmetic_le_lem 𝔱 := fun b => by
      rw [← sub_add_cancel b (∑ j, R.π j *ᵥ b), mulVec_add, mulVec_sum]
      refine add_mem (matrix_linear_mem_lem_1450 R fun a m => by rw [← h.matrix_linear_mem_lem_14 s (h_step_hyp_17078 a m), matrix_linear_le_of_matrix_lem_2, (R.norm_le_of_matrix_abs_lem_2 a m).1 _ (R.dec b).1, mulVec_zero])
        (sum_mem fun j _ => ?_)
      obtain ⟨r, k⟩ := core_arithmetic_eq_zero_lem_70 R j b
      rw [← k, mulVec_smul, (complexAnalyticDef_58 j).resolve_left fun k => d ⟨j, k⟩, smul_zero]
      exact zero_mem _
    obtain ⟨a, a1, a0⟩ := h.ex
    exact a0 (h.matrix_linear_exists_lem_604 s a1 fun b m => (R.norm_le_of_matrix_abs_lem_2 _ (m ▸ k b)).1 _ (a1 ▸ k a))
  have coreArithmeticDef_570 : ∀ τ : ℂ ≃+* ℂ, e *ᵥ τ ∘ R.z i = τ ∘ R.z i → e.map τ = e := fun τ k => by_contra fun d => (R.matrix_linear_iff_of_submodule_lem_24 i).1 (by
    rw [← hi, matrix_linear_eq_lem_10968, mulVec_mulVec, h.matrix_linear_eq_zero_lem_1342 s (h.map τ fun τ _ => matrix_linear_mem_lem_1146 τ) (Ne.symm d), zero_mulVec, ← matrix_linear_eq_lem_10968, hi] at k
    exact funext fun j => (map_eq_zero τ).1 (congrFun k j).symm)
  have h_step_hyp_46394 : μ ∈ core_arithmetic_le_lem 𝔱 := hμ ▸ h_mem_hyp_806 _ (matrix_linear_mem_lem_1146 σ (Submodule.smul_mem _ _ (matrix_linear_iff_lem_426 tr.tor.1.2.2)))
  have h_step_hyp_8880 : ε *ᵥ μ = μ := by rw [hμ, mulVec_mulVec, h_eq_hyp_8616]
  refine ⟨⟨fun a m => IsMatrixLinearLePred76 fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (h.matrix_linear_mem_lem_14 s (h_step_hyp_17078 a m) _).symm,
    fun i j hi d d' => ?_, le_trans (by omega) matrix_linear_le_lem_1950⟩, fun a b => have := IsMvpolyPolyCoeffNeZeroPred.pt.2.2.1; ArtinGaloisNs2498.artin_galois_mem_lem_222 fun τ complex_analytic_eq_lem_432 => congrFun₂ (coreArithmeticDef_570 τ (by
      rwa [show τ ∘ R.z i = R.z i from funext fun j => complex_analytic_eq_lem_432 _ ((IsMvpolyPolyCoeffNeZeroPred.pr i).2.2.2.1 j)])) a b, coreArithmeticDef_570 starRingAut ?_, ε, μ, ?_⟩
  · by_cases m : matrix_linear_le_of_matrix_lem_2 D.L (R.z i) (R.z j) ∈ core_arithmetic_le_lem 𝔱
    · refine by_contra fun z => d' (R.inj _ _ fun a k => ?_)
      have := (R.norm_le_of_matrix_abs_lem_2 a k).1 _ m
      rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_128, ((R.norm_le_of_matrix_abs_lem_2 a k).2 i).1, ((R.norm_le_of_matrix_abs_lem_2 a k).2 j).1, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, ← add_smul, smul_eq_zero] at this
      rw [((R.norm_le_of_matrix_abs_lem_2 a k).2 i).2, eq_neg_iff_add_eq_zero, add_comm]
      exact this.resolve_right fun o => z (by rw [o, mulVec_zero])
    · exact sl _ _ _ (by rw [← hi, mulVec_mulVec, h_eq_hyp_6226]) (fun a k => ⟨⟨_, Module.End.mem_eigenspace_iff.2 ((R.norm_le_of_matrix_abs_lem_2 a k).2 i).1⟩, _,
        Module.End.mem_eigenspace_iff.2 ((R.norm_le_of_matrix_abs_lem_2 a k).2 j).1⟩) (matrix_linear_mem_lem_2576 R i) rfl m
  · obtain ⟨r, k⟩ := core_arithmetic_eq_zero_lem_70 R (R.matrix_linear_eq_lem_8260 i) (starRingAut ∘ R.z i)
    rw [← (IsMvpolyPolyCoeffNeZeroPred.pr i).2.2.2.2.1, show (R.π i).map star *ᵥ _ = _ from (matrix_linear_eq_lem_10968 starRingAut _ _).symm, (R.matrix_linear_iff_of_submodule_lem_24 i).2.1] at k
    rw [← k, mulVec_smul, (complexAnalyticDef_58 _).resolve_right fun o => (R.matrix_linear_iff_of_submodule_lem_24 i).1 ?_]
    have := h.arithmeticAction s (h_step_hyp_17078 _ (R.co i).1) hi
    rw [show e *ᵥ ad D.L ℂ _ *ᵥ _ = _ from h.matrix_linear_mem_lem_14 s (s.sub _ (hi ▸ h.le _)) _, o, matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, mulVec_zero, sum_eq_zero_lem_176, zero_mulVec,
      ((R.norm_le_of_matrix_abs_lem_2 _ (R.co i).1).2 i).1, polynomial_rings_le_lem_2] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  suffices ∃ (w : GL (Fin D.n) ℂ) (q' : ℕ), q' ≤ _ ∧ μ - e *ᵥ μ ∈ core_arithmetic_le_lem (prod_eq_of_matrix_sum_lem D U t) ∧ w ∈ G D.L ℂ ∧ (∀ b, e *ᵥ b = b → w.1 *ᵥ b = b) ∧
      (∀ a ∈ core_arithmetic_le_lem 𝔱, w.1 *ᵥ a = a) ∧ 0 < q' ∧ PolynomialRingsNs1866 q' w.1 ∧ PolynomialRingsNs1866 q' w⁻¹.1 ∧ (∀ σ : ℂ ≃+* ℂ, e.map σ = e → w.1.map σ = w.1) ∧
      (∀ k ∈ G D.L ℂ, k ∈ sum_iff_lem {e} → (∀ a ∈ core_arithmetic_le_lem (prod_eq_of_matrix_sum_lem D U t), k ∈ abs_exists_lem a) → w.1 * k.1 = k.1 * w.1) ∧
      ∀ v, w.1 *ᵥ v = v → ε *ᵥ v = v → ∀ b, e *ᵥ b = b → e *ᵥ matrix_linear_le_of_matrix_lem_2 D.L v b = matrix_linear_le_of_matrix_lem_2 D.L v b by
    obtain ⟨w, q', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, artin_galois_le_lem_2288, h_step_hyp_32394, h_eq_hyp_9562⟩ := this
    refine ⟨w, q', a1, ⟨h_eq_hyp_8616, h_eq_hyp_6226, h_mem_hyp_382, fun ω m => ?_⟩, ⟨h_step_hyp_46394, h_step_hyp_8880, matrix_linear_eq_lem_8910 ?_, fun z => ?_, a2, h_le_hyp_9362⟩, a3,
      IsMatrixLinearLePred76 fun j => (mulVec_mulVec _ _ _).symm.trans (polynomial_rings_le_lem_1128 _ (h.complexAnalyticDef_42 _)), fun a m => ⟨polynomial_rings_le_lem_1056 a m, ?_⟩, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, artin_galois_le_lem_2288, fun k g =>
        ⟨fun p p' => submodule_exists_lem_18.2 fun _ m => m ▸ h_step_hyp_32394 k g p p', fun a a0 matrix_linear_eq_lem_13958 p => submodule_exists_lem_18.2 fun _ m => m ▸ IsMatrixLinearLePred76 fun j => s.ext fun b => ?_⟩⟩
    · exact (Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap (LinearMap.mulLeft ℂ ε))).2 (by
        rintro _ ⟨ω, m, rfl⟩; exact Submodule.mem_span_singleton.2 ((h_step_hyp_27570 ω m).imp fun _ => Eq.symm)) (submodule_mem_lem_236 m))).imp fun _ => Eq.symm
    · have : ad D.L ℂ (σ ∘ (-I • mvpoly_poly_eq_lem_10 x)) = σ.mapMatrix (-I • ad D.L ℂ (mvpoly_poly_eq_lem_10 x)) := by
        rw [← matrix_linear_eq_zero_lem_1314]; exact ext fun i j => by simp [ad, Matrix.sum_apply]
      rw [hμ, submodule_eq_zero_lem_22 h_mem_hyp_382, Commute.mul_pow (h_mem_hyp_382 _), this, ← map_pow, smul_pow, matrix_linear_eq_lem_2648 (matrix_linear_mem_lem_2604 tr.tor.1.1), pow_three ε, h_eq_hyp_8616, h_eq_hyp_8616,
        neg_pow, I_pow_three]
      norm_num
    · obtain ⟨v, ⟨⟨v, rfl⟩, v2⟩, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (mt Submodule.finrank_eq_zero.2 ((Nat.zero_le _).trans_lt matrixLinearDef_510).ne')
      have := (h.arithmeticAction s (h_step_hyp_17078 μ h_step_hyp_46394) (h.complexAnalyticDef_42 v)).symm.trans (Module.End.mem_eigenspace_iff.1 v2)
      rw [z, matrix_linear_le_of_matrix_lem_2, sum_eq_zero_lem_176, zero_mulVec, one_smul] at this
      exact v0 this.symm
    · change w⁻¹.1 *ᵥ a = a
      nth_rw 1 [← polynomial_rings_le_lem_1056 a m]
      rw [mulVec_mulVec, w.inv_mul, one_mulVec]
    have abs_ne_zero_lem_140 : ∀ k ∈ G D.L ℂ, k ∈ sum_iff_lem {w.1} ⊓ abs_exists_lem a → ∀ b, e *ᵥ k.1 *ᵥ e *ᵥ b = k.1 *ᵥ e *ᵥ b := fun k g p =>
      core_arithmetic_prop_of_tendsto_lem_2 h s g a0 matrix_linear_eq_lem_13958 p.2.1 fun x => h_eq_hyp_9562 _ (by rw [mulVec_mulVec, submodule_exists_lem_18.1 p.1 _ rfl, ← mulVec_mulVec, polynomial_rings_le_lem_1128 _ (h.complexAnalyticDef_42 _)]) (by
        rw [mulVec_mulVec, submodule_exists_lem_18.1 g.2 _ h_mem_hyp_382, ← mulVec_mulVec, mulVec_mulVec x, h_eq_hyp_6226])
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← abs_ne_zero_lem_140 k g p, h.polynomialRingsDef_692, h.polynomialRingsDef_692, prime_spectrum_ideal_norm_ideal_le_lem_2 g, prime_spectrum_ideal_norm_ideal_le_lem_2 g, h.polynomialRingsDef_692, abs_ne_zero_lem_140 _ (inv_mem g) (inv_mem p)]
  rcases kind with ⟨⟨μ, rfl⟩, ev⟩ | ⟨ev, prop_fld_1418⟩
  · obtain ⟨c', h_step_hyp_2132⟩ := matrix_linear_lt_lem_312 R val_fld_3136 h_le_hyp_15272
    obtain ⟨g, hg⟩ := tor pl IsMvpolyPolyCoeffNeZeroPred dvd_rfl IsMvpolyPolyCoeffNeZeroPred.pt.2.1 val_fld_3136 h_step_hyp_2132
    obtain ⟨co, f1, ⟨w, g1, e1, h_step_hyp_50370⟩, ⟨⟨k, hk⟩, -⟩, -⟩ := hg (-1) (by norm_num)
    rw [inv_neg_one, ← e1] at h_step_hyp_50370
    rw [← e1] at co f1 hk
    have ww : ∀ a, w.1 *ᵥ w.1 *ᵥ a = a := fun a => by
      nth_rw 1 [← h_step_hyp_50370]
      rw [mulVec_mulVec, w.inv_mul, one_mulVec]
    have h_step_hyp_28862 : ∀ b, w.1 *ᵥ b = b ↔ ∃ u v, u + v = b ∧ e *ᵥ u = u ∧ ∀ a, matrix_linear_le_of_matrix_lem_2 D.L (e *ᵥ a) v = 0 := fun b => by
      refine Iff.trans ?_ ((SetLike.ext_iff.1 ev b).trans (Submodule.mem_sup.trans ⟨fun ⟨_, ⟨u, rfl⟩, v, m, k⟩ =>
        ⟨_, v, k, h.complexAnalyticDef_42 u, fun a => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m _) ⟨a, rfl⟩⟩, fun ⟨u, v, k, p, m⟩ =>
        ⟨u, ⟨u, p⟩, v, (Submodule.mem_iInf _).2 fun _ => (Submodule.mem_iInf _).2 fun ⟨a, o⟩ => o ▸ m a, k⟩⟩))
      refine ⟨fun p => ?_, fun m => iSup_le (a := LinearMap.eqLocus w.1.mulVecLin LinearMap.id) (fun i v m => (co (2 * i) v
        (coeff_iff_lem_68.2 (by push_cast; exact Module.End.mem_eigenspace_iff.1 m))).trans (by
          rw [(even_two_mul i).neg_one_zpow]; exact one_smul _ _)) m⟩
      rw [← Submodule.smul_mem_iff _ (two_ne_zero' ℂ), two_smul]
      nth_rw 2 [← p]
      refine (Submodule.mem_comap (f := LinearMap.id + w.1.mulVecLin) (x := b)).1 (h_le_hyp_15272.ge.trans (iSup_le fun i v m => ?_) (Submodule.mem_top (x := b)))
      rw [Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply, mulVecLin_apply, co i v m]
      rcases i.even_or_odd' with ⟨j, rfl | rfl⟩
      · exact Submodule.mem_iSup_of_mem j (by push_cast at m; exact add_mem m (Submodule.smul_mem _ _ m))
      · rw [(odd_two_mul_add_one j).neg_one_zpow, neg_one_smul, add_neg_cancel]; exact zero_mem _
    have val_exists_of_deriv_coeff_lem : ∀ f : IsPolynomialRingsEqPred490 D.n ℂ →+ IsPolynomialRingsEqPred490 D.n ℂ, Function.Surjective f → (∀ a, f (e *ᵥ a) = e *ᵥ f a) →
        (∀ a b, f (matrix_linear_le_of_matrix_lem_2 D.L a b) = matrix_linear_le_of_matrix_lem_2 D.L (f a) (f b)) → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ f b = f b := fun f o p r b m => by
      obtain ⟨u, v, rfl, k, k'⟩ := (h_step_hyp_28862 b).1 m
      exact (h_step_hyp_28862 _).2 ⟨_, _, (map_add f u v).symm, by rw [← p, k], o.forall.2 fun a => by rw [← p, ← r, k', map_zero]⟩
    have polynomialRingsDef_692 : ∀ a b, matrixLinearDef_2 D.L (w.1 *ᵥ a) b = matrixLinearDef_2 D.L a (w.1 *ᵥ b) := fun a b => h_step_hyp_50370 ▸ prime_spectrum_ideal_norm_ideal_le_lem_2 g1 a b
    have h_step_hyp_21232 : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ σ ∘ b = σ ∘ b := fun σ m =>
      val_exists_of_deriv_coeff_lem (σ.toAddMonoidHom.compLeft _) (matrix_linear_eq_lem_8118 σ fun a => ⟨a, rfl⟩) (fun a => (matrix_linear_eq_lem_10968 σ e a).trans (by rw [m]; rfl)) fun a b =>
        (matrix_linear_eq_lem_10968 σ _ b).trans (congrArg (· *ᵥ _) (ext fun i j => by simp [ad, Matrix.sum_apply]))
    have core_arithmetic_ne_zero_lem_632 : ∀ k ∈ G D.L ℂ, k ∈ sum_iff_lem {e} → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ k.1 *ᵥ b = k.1 *ᵥ b := fun k g p =>
      val_exists_of_deriv_coeff_lem k.1.mulVecLin.toAddMonoidHom (fun a => ⟨k⁻¹.1 *ᵥ a, (mulVec_mulVec a k.1 k⁻¹.1).trans (by rw [k.mul_inv, one_mulVec])⟩)
        (fun a => (mulVec_mulVec a k.1 e).trans (by rw [← submodule_exists_lem_18.1 p e rfl, ← mulVec_mulVec]; rfl)) (MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (show MatrixLinearNs2814 D.L k.1 from g.1.1))
    have coreArithmeticDef_610 : PolynomialRingsNs1866 q w.1 := fun a b => by
      rw [hk, smul_add, smul_sum, Matrix.add_apply, Matrix.sum_apply]
      refine IsIntegral.add (by
        rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [isIntegral_natCast, isIntegral_zero]) (IsIntegral.sum _ fun j _ => ?_)
      rw [smul_comm]
      refine (IsIntegral.sub ?_ isIntegral_one).mul ((IsMvpolyPolyCoeffNeZeroPred.pr j).2.1 a b)
      rcases (k j).even_or_odd with o | o <;> rw [o.neg_one_zpow]
      exacts [isIntegral_one, isIntegral_one.neg]
    refine ⟨w, q, (by omega : q ≤ B + q + 2).trans (Nat.le_self_pow (by omega) _), (sub_eq_zero.2 (h.complexAnalyticDef_42 μ).symm).symm ▸ zero_mem _,
      g1, fun b m => (h_step_hyp_28862 b).2 ⟨b, 0, add_zero b, m, fun _ => mulVec_zero _⟩, f1, IsMvpolyPolyCoeffNeZeroPred.pt.2.1, coreArithmeticDef_610, h_step_hyp_50370.symm ▸ coreArithmeticDef_610, fun σ m =>
        IsMatrixLinearLePred76 fun j => matrix_linear_eq_lem_8118 σ (P := fun a => w.1.map σ *ᵥ a = w.1 *ᵥ a) (fun a => (matrix_linear_eq_lem_10968 σ _ a).symm.trans (matrix_linear_eq_lem_2018 s ww polynomialRingsDef_692
          (f := σ.toAddMonoidHom.compLeft _) (f' := (σ.symm ∘ ·)) (fun a b k => ?_) (h_step_hyp_21232 σ m) (h_step_hyp_21232 σ.symm ?_) a).symm) _,
      fun k g p _ => IsMatrixLinearLePred76 fun j => by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact matrix_linear_eq_lem_2018 s ww polynomialRingsDef_692 (f := k.1.mulVecLin.toAddMonoidHom) (fun a b => (prime_spectrum_ideal_norm_ideal_le_lem_2 g a b).trans) (core_arithmetic_ne_zero_lem_632 k g p)
          (core_arithmetic_ne_zero_lem_632 _ (inv_mem g) (inv_mem p)) _, fun v m _ b k => ?_⟩
    · have := matrix_linear_mem_lem_2692 (L := D.L) σ a (σ.symm ∘ b)
      rwa [k, map_zero, show σ ∘ σ.symm ∘ b = b from funext fun _ => σ.apply_symm_apply _] at this
    · exact ext fun a b => σ.symm_apply_eq.2 (congrFun₂ m a b).symm
    · obtain ⟨u, v, rfl, p, p'⟩ := (h_step_hyp_28862 v).1 m
      rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_7480, add_mulVec, matrix_eq_lem_1910 v, show ad D.L ℂ b *ᵥ v = 0 from k ▸ p' b, neg_zero, add_zero]
      exact h.polyIdealPrimeDef u (p ▸ h.le u) b k
  have one : ∀ a ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U), e *ᵥ ε *ᵥ a = ε *ᵥ a := fun a m => by
    obtain ⟨T, -, T1, MatrixLinearNs352⟩ := s.matrix_linear_exists_lem_22
    refine (sum_eq_single e (fun e' m' d => by_contra fun z => ?_) fun d => (d ((T1 e).2 h)).elim).symm.trans (MatrixLinearNs352 _ (h_eq_hyp_8654 a m))
    have h' := (T1 e').1 m'
    obtain ⟨r, r1, r2⟩ := h'.cen s (mvpoly_poly_eq_lem_914.2 h_mem_hyp_382) h_eq_hyp_8654
    have matrix_linear_le_lem_238 : ε * e' = e' := by
      have := congrArg (· * ε) r2
      simp only [mul_assoc, h_eq_hyp_8616, smul_mul_assoc] at this
      rw [r1, ← smul_left_injective ℂ (fun o => z (by rw [mulVec_mulVec, o, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
    have k := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range e.mulVecLin ⊓ core_arithmetic_le_lem 𝔱) (LinearMap.range e'.mulVecLin ⊓ core_arithmetic_le_lem 𝔱)
    have le : ∀ e, ε * e = e → LinearMap.range (mulVecLin e) ⊓ core_arithmetic_le_lem 𝔱 ≤ (core_arithmetic_le_lem 𝔱).map ε.mulVecLin := fun e p _ ⟨⟨v, o⟩, m⟩ =>
      ⟨_, m, o ▸ (mulVec_mulVec v ε e).trans (by rw [p]; rfl)⟩
    rw [(Submodule.eq_bot_iff (LinearMap.range e.mulVecLin ⊓ core_arithmetic_le_lem 𝔱 ⊓ (LinearMap.range e'.mulVecLin ⊓ core_arithmetic_le_lem 𝔱))).2
      fun _ ⟨⟨⟨v, o⟩, _⟩, ⟨v', o'⟩, _⟩ => by
      rw [← o', mulVecLin_apply, ← h'.complexAnalyticDef_42, show e' *ᵥ v' = e *ᵥ v from o'.trans o.symm, mulVec_mulVec, h'.matrix_linear_eq_zero_lem_1342 s h d, zero_mulVec],
      finrank_bot] at k
    have := Submodule.finrank_mono (sup_le (le e h_eq_hyp_6226) (le e' matrix_linear_le_lem_238))
    have := (artin_galois_eq_lem_1714 e' (submodule_iff_lem_190.2 h')).1
    omega
  have abs_exists_lem_12 : ∀ a ∈ core_arithmetic_le_lem 𝔱, ε *ᵥ a = a → (∀ b, e *ᵥ b = b → matrix_linear_le_of_matrix_lem_2 D.L a b = 0) → a ∈ core_arithmetic_le_lem (prod_eq_of_matrix_sum_lem D U t) := fun a m p k => by
    obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 ((submodule_le_lem_38 (S := core_arithmetic_le_lem (coreArithmeticDef_62 D U) ⊔ core_arithmetic_le_lem (prod_eq_of_matrix_sum_lem D U t))).2 (fun a m => by
      obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 (tr.sub.2 m)
      exact map_add (matrixLinearDef_828 _) u v ▸ Submodule.add_mem_sup (submodule_le_lem_132 u1) (submodule_le_lem_132 v1)) m)
    have v2 := h_step_hyp_20110 (prod_eq_of_matrix_sum_lem D U t) (fun ω o a m => ⟨matrix_linear_iff_lem_1120.2 fun b k => by
      rw [mulVec_mulVec, ← o, ← mulVec_mulVec, matrix_linear_iff_lem_1120.1 m.1 b k, mulVec_zero], (mulVec_mulVec a (ad D.L ℚ (submoduleDef_248 t)) ω).trans (by
      rw [← o, ← mulVec_mulVec, show ad D.L ℚ (submoduleDef_248 t) *ᵥ a = 0 from m.2, mulVec_zero])⟩) v v1
    rw [← p, mulVec_add] at k ⊢
    rwa [h.matrix_linear_exists_lem_604 s (one u u1) fun b o => by
      have := k b o
      rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_7480, add_mulVec, show _ *ᵥ b = 0 from sumDef_266 _ v2 b (o ▸ h.le b), add_zero] at this
      rw [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910, this, neg_zero], zero_add]
  obtain ⟨α, N, hN, hm, ⟨MatrixLinearNs996, d0, A, A', hA, hA'⟩, derivMvpolyPolyDef_2, artin_galois_mem_lem_526⟩ := (el y h_mem_hyp_1832.1.1 t (K * B ^ 2) PolynomialRingsNs2228).2 (by
    simp only [dotProduct, mulVec, mul_sum, hK, Nat.cast_mul, Nat.cast_sum, sum_mul, Nat.cast_pow, Int.natCast_natAbs]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    rw [mul_left_comm, abs_mul, abs_mul, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (matrix_linear_le_lem_2088 i) (matrix_linear_le_lem_2088 j) (abs_nonneg _) (by positivity)) (abs_nonneg _))
  have core_arithmetic_iff_lem_206 : polynomial_rings_eq_of_matrix_lem_166 α * polynomial_rings_eq_of_matrix_lem_166 α⁻¹ = 1 := by rw [← matrix_eq_lem_2202, mul_nonsing_inv _ d0.isUnit, matrix_sum_mem_lem_12]
  have hh : MatrixLinearNs2814 D.L (polynomial_rings_eq_of_matrix_lem_166 α) := fun a => (submodule_le_lem_38 (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (polynomial_rings_eq_of_matrix_lem_166 α) ∘ₗ matrixDef_478 D.L ℂ)
    (LinearMap.mulRight ℂ (polynomial_rings_eq_of_matrix_lem_166 α) ∘ₗ matrixDef_478 D.L ℂ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 α).mulVecLin))).2 (fun b _ => by
      change polynomial_rings_eq_of_matrix_lem_166 α * ad D.L ℂ (matrixLinearDef_828 _ b) = ad D.L ℂ (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ matrixLinearDef_828 _ b) * polynomial_rings_eq_of_matrix_lem_166 α
      rw [submodule_matrix_mem_lem_24, matrix_linear_eq_lem_13454, matrix_linear_eq_lem_13454]; exact (matrix_eq_lem_2202 _ _).symm.trans ((congrArg polynomial_rings_eq_of_matrix_lem_166 (hm.1 b)).trans (matrix_eq_lem_2202 _ _))) (convex_measure_iff_lem_52.2 fun _ => trivial)
  have cα : ∀ k, k * ad D.L ℂ (matrixLinearDef_828 _ (submoduleDef_248 t)) = ad D.L ℂ (matrixLinearDef_828 _ (submoduleDef_248 t)) * k → k * polynomial_rings_eq_of_matrix_lem_166 α = polynomial_rings_eq_of_matrix_lem_166 α * k := fun k p =>
    Algebra.adjoin_le (S := (Subalgebra.centralizer ℚ {k}).comap (Algebra.ofId ℚ ℂ).mapMatrix) (by
      rintro _ rfl _ rfl; rwa [matrix_linear_eq_lem_13454] at p) derivMvpolyPolyDef_2 k rfl
  have m1 : polynomial_rings_eq_of_matrix_lem_166 (α - 1) = polynomial_rings_eq_of_matrix_lem_166 α - 1 := matrix_sum_mem_lem_12 ▸ Matrix.map_sub _ Rat.cast_sub _ _
  have f1 : ∀ b, matrix_linear_le_of_matrix_lem_2 D.L (matrixLinearDef_828 _ (submoduleDef_248 t)) b = 0 → polynomial_rings_eq_of_matrix_lem_166 α *ᵥ b = b := fun b p => by
    have := submodule_abs_eq_zero_of_matrix_lem (B := α - 1) (fun b o => by rw [sub_mulVec, (artin_galois_mem_lem_526 b).2 o, one_mulVec, sub_self]) 
      ((congrArg (· *ᵥ b) (matrix_linear_eq_lem_13454 (submoduleDef_248 t))).symm.trans p)
    rwa [m1, sub_mulVec, one_mulVec, sub_eq_zero] at this
  refine ⟨⟨_, _, core_arithmetic_iff_lem_206, mul_eq_one_comm.1 core_arithmetic_iff_lem_206⟩, N, hN.trans ((CoreArithmeticNs1486.artin_galois_le_of_nat_deg_lem (CoreArithmeticNs1486.matrix_linear_le_lem_944 (a := K + 2) (b := 1) (by omega) (pow_add (B + q + 2) K 2 ▸
    Nat.mul_le_mul (CoreArithmeticNs1486.core_arithmetic_le_lem_1066 (by omega) K) (Nat.pow_le_pow_left (by omega) 2)) (by rw [pow_one]; omega)) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))), abs_exists_lem_12 _ (sub_mem h_step_hyp_46394 (matrix_linear_mem_lem_1450 R fun a m => by
        rw [← h.matrix_linear_mem_lem_14 s (h_step_hyp_17078 a m), matrix_linear_le_of_matrix_lem_2, (R.norm_le_of_matrix_abs_lem_2 a m).1 μ h_step_hyp_46394, mulVec_zero])) (by rw [mulVec_sub, h_step_hyp_8880, mulVec_mulVec, h_eq_hyp_6226]) fun b p => by
      rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_7996, sub_mulVec]; exact sub_eq_zero.2 (h.arithmeticAction s (h_step_hyp_17078 μ h_step_hyp_46394) p), ⟨⟨hh, hh.core_arithmetic_eq_lem_90 core_arithmetic_iff_lem_206⟩, submodule_exists_lem_18.2 fun k p => cα k (p _)⟩,
    fun b p => f1 b (sumDef_266 _ (submodule_le_lem_132 tt) b (p ▸ h.le b)), fun a m => f1 a ((R.norm_le_of_matrix_abs_lem_2 _ (submodule_le_lem_132 (h_le_hyp_9362 tt))).1 a m), MatrixLinearNs996, matrix_linear_eq_lem_14116 hA, matrix_linear_eq_lem_14116 hA',
    fun σ _ => matrix_eq_lem_1334 σ α, fun k g _ p => (cα _ (by
      have : k.1 *ᵥ _ = _ := (p _ (submodule_le_lem_132 tt)).1
      rw [show MatrixLinearNs2814 D.L k.1 from g.1.1, this])).symm, fun v p p' b k => ?_⟩
  have h_eq_hyp_2216 := abs_exists_lem_12 ν val_fld_3136 h_eq_hyp_9326 fun b o => by
    obtain ⟨v, m, r⟩ := ev.ge (Submodule.mem_sup_left ⟨b, o⟩)
    rw [← show ε *ᵥ v = b from r, h_step_hyp_20680, show matrix_linear_le_of_matrix_lem_2 D.L ν v = _ from Module.End.mem_eigenspace_iff.1 m, zero_smul, mulVec_zero]
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨a, m, rfl⟩, r⟩ := Submodule.mem_sup.1 (ev.le ⟨v, Module.End.mem_eigenspace_iff.2
    ((linear_recurrence_eq_zero_lem_28 (S := ⊥) (fun a m => (congrArg (· *ᵥ v) (matrix_linear_eq_lem_13454 a)).trans (submodule_abs_eq_zero_of_matrix_lem (A := α - 1) (fun b o => matrix_linear_lt_lem_352 a m b ((artin_galois_mem_lem_526 b).1 (by
      rwa [sub_mulVec, one_mulVec, sub_eq_zero] at o))) (by rw [m1, sub_mulVec, one_mulVec]; exact sub_eq_zero.2 p))) ν h_eq_hyp_2216).trans
        (zero_smul _ _).symm), p'⟩)
  exact h.matrix_linear_prop_lem_2132 s (fun z o => by rw [← r, matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_7480, add_mulVec]; exact add_mem (s.sub _ (h.le u) z o) (h_step_hyp_17078 _ (h_mem_hyp_806 a m) z o)) k

end PureShimura.CoreArithmeticNs2568.MatrixLinearNs856
