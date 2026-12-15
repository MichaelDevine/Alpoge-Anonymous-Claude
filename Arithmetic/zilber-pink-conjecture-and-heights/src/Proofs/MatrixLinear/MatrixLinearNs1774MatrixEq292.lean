import Proofs.CombinatoricsGraph.PolynomialRingsNs606ExpNormPrimeLt
import Proofs.MatrixLinear.MatrixLinearNs1282MatrixLinearEqPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs1774
open Matrix IsUltrametricDist PureShimura.E.MatrixLinearNs1720 PureShimura.L

theorem matrix_eq_lem_292 {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] (f : E →ₗ[K] F) :
    ∃ g : F →ₗ[K] E, ∀ x, f (g (f x)) = f x := by
  obtain ⟨a, ha⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨b, hb⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  exact ⟨a ∘ₗ b, fun x => congrArg Subtype.val ((LinearMap.congr_fun ha _).trans (LinearMap.congr_fun hb (f.rangeRestrict x)))⟩
theorem artin_galois_exists_lem_670 {K E F G : Type} [NontriviallyNormedField K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace K F] [NormedAddCommGroup G] [NormedSpace K G] [FiniteDimensional K F] [FiniteDimensional K G]
    (Φ : E →ₗ[K] F) (Λ : F →ₗ[K] G) (h : ∀ D, Λ D = 0 → ∃ e, Φ e = D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D, ∃ e, ‖e‖ ≤ C * ‖D‖ ∧ ‖D - Φ e‖ ≤ C * ‖Λ D‖ := by
  obtain ⟨P, p⟩ := matrix_eq_lem_292 Λ
  obtain ⟨Q, q⟩ := matrix_eq_lem_292 Φ
  obtain ⟨a, a0, ha⟩ := (Q ∘ₗ (.id - P ∘ₗ Λ)).toContinuousLinearMap.bound
  obtain ⟨b, matrix_linear_eq_lem_4104, hb⟩ := P.toContinuousLinearMap.bound
  refine ⟨1 + a + b, by linarith, fun D => ⟨Q (D - P (Λ D)), (ha D).trans (by gcongr; linarith), ?_⟩⟩
  obtain ⟨e, k⟩ := h (D - P (Λ D)) (by rw [map_sub, p, sub_self])
  rw [← k, q, k, sub_sub_cancel]
  exact (hb _).trans (by gcongr; linarith)
theorem norm_le_lem_872 {A : Type} [SeminormedAddCommGroup A] [IsUltrametricDist A] {a b : A} {r : ℝ} (p : ‖a‖ ≤ r) (q : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (norm_add_le_max a b).trans (max_le p q)
theorem det_eq_lem_342 {𝔸 : Type} [NormedRing 𝔸] [IsUltrametricDist 𝔸] {A B a b : 𝔸} {ε η : ℝ} (l : ε ≤ η) (s : η * η ≤ ε) (p : ‖A - 1 - a‖ ≤ ε)
    (q : ‖B - 1 - b‖ ≤ ε) (p' : ‖a‖ ≤ η) (q' : ‖b‖ ≤ η) : ‖A * B - 1 - (a + b)‖ ≤ ε := by
  rw [show A * B - 1 - (a + b) = A - 1 - a + (B - 1 - b) + (A - 1 - a + a) * (B - 1 - b + b) by noncomm_ring]
  exact norm_le_lem_872 (norm_le_lem_872 p q) ((norm_mul_le _ _).trans ((mul_le_mul (norm_le_lem_872 (p.trans l) p') (norm_le_lem_872 (q.trans l) q') (norm_nonneg _)
    ((norm_nonneg _).trans p')).trans s))

variable {l : ℕ} [Fact l.Prime] {n : ℕ} {L : MatrixMatrixSumStruct n} {T : CoreArithmeticNs1920 n ℚ_[l]}
theorem matrixLinearDef_1116 (N : CoreArithmeticNs2466 n ℚ_[l]) (s : ∀ x ∈ N, T *ᵥ x ∈ N) (h : ∃ a, T *ᵥ a - a ∉ N) : ∃ (d : ℕ) (β : (Fin d → ℚ_[l]) →ₗ[ℚ_[l]] IsPolynomialRingsEqPred490 n ℚ_[l]),
    d < Module.finrank ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l] ⧸ N) ∧ (∀ t, T *ᵥ β t = β t ∧ ‖β t‖ ≤ IsNormPrimeLtPred l ^ 2 * ‖t‖) ∧ ∀ y, T *ᵥ y = y → ∃ t, y - β t ∈ N := by
  obtain ⟨W, w⟩ : ∃ W : CoreArithmeticNs2466 n ℚ_[l], ∀ y, y ∈ W ↔ T *ᵥ y = y := ⟨LinearMap.eqLocus T.mulVecLin .id, fun _ => Iff.rfl⟩
  obtain ⟨a, ha⟩ := (N.mkQ ∘ₗ W.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have e := (Module.finBasis ℚ_[l] (LinearMap.range (N.mkQ ∘ₗ W.subtype))).equivFun
  obtain ⟨C, -, c⟩ := (W.subtype ∘ₗ a ∘ₗ e.symm.toLinearMap).toContinuousLinearMap.bound
  obtain ⟨k, hk⟩ := (matrixLinearDef_60 (l := l) C (pow_pos (abelianHeightsDef_526 (l := l)) 2)).exists
  refine ⟨_, (l : ℚ_[l]) ^ k • W.subtype ∘ₗ a ∘ₗ e.symm.toLinearMap, Submodule.finrank_lt fun t => ?_,
    fun t => ⟨(w _).1 (W.smul_mem _ (Subtype.prop _)), ?_⟩,
    fun y p => ⟨((l : ℚ_[l]) ^ k)⁻¹ • e ((N.mkQ ∘ₗ W.subtype).rangeRestrict ⟨y, (w y).2 p⟩), ?_⟩⟩
  · obtain ⟨x, h⟩ := h
    obtain ⟨y, p⟩ := t.ge (Submodule.mem_top (x := N.mkQ x))
    replace p : y.1 - x ∈ N := (Submodule.Quotient.eq N).1 p
    exact h (by simpa [mulVec_sub, (w _).1 y.2] using sub_mem p (s _ p))
  · rw [LinearMap.smul_apply, norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (c t) (by positivity)).trans (mul_assoc _ C _ ▸ mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
  · rw [map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ convexMeasureDef_642), one_smul, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    exact (Submodule.Quotient.eq N).1 (congrArg Subtype.val (LinearMap.congr_fun ha
      ((N.mkQ ∘ₗ W.subtype).rangeRestrict ⟨y, (w y).2 p⟩))).symm
theorem artinGaloisDef_1474 (hT : MatrixLinearNs2814 L T) {y : IsPolynomialRingsEqPred490 n ℚ_[l]} (h : ‖y‖ ≤ IsNormPrimeLtPred l ^ 2) (f : T *ᵥ y = y) : matrixDef_514 L (IsNormSumLePred8 (ad L _ y)) ∧
    (IsNormSumLePred8 (ad L _ y))⁻¹ = IsNormSumLePred8 (-ad L _ y) ∧ IsNormSumLePred8 (ad L _ y) * IsNormSumLePred8 (-ad L _ y) = 1 ∧ Commute (IsNormSumLePred8 (ad L _ y)) T :=
  have k := (norm_le_lem_990 L y).trans h
  have a := combinatorics_graph_eq_of_norm_lem_4 L k fun x => (matrix_linear_eq_lem_4996 y x).symm
  ⟨a.1, a.2, combinatorics_graph_eq_of_norm_lem_2 k, combinatorics_graph_eq_of_norm_lem_18 k ((hT y).trans (by rw [f])).symm⟩

theorem matrix_linear_eq_lem_3298 : IsCardNcardAbsIffPred := by
  classical
  intro n L l _ 𝔥 T ⟨J, matrix_eq_zero_lem_168⟩ hT _ hh ha
  obtain ⟨d, β, hd, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrixLinearDef_1116 _ (combinatorics_graph_mem_lem_192 L hT hh) ha
  obtain ⟨K, K1, A⟩ := artin_galois_exists_lem_670 (matrixDef_478 L ℚ_[l] ∘ₗ β.coprod (matrix_linear_prop_lem_2132 L 𝔥 ⊓ LinearMap.eqLocus T.mulVecLin .id).subtype)
    (LinearMap.prod (LinearMap.pi fun i => LinearMap.mulRight ℚ_[l] (ad L _ (Pi.single i 1)) - LinearMap.mulLeft ℚ_[l] (ad L _ (Pi.single i 1)) -
      matrixDef_478 L _ ∘ₗ combinatoricsGraphDef_128 (Pi.single i 1)) (LinearMap.mulRight ℚ_[l] T - LinearMap.mulLeft ℚ_[l] T)) fun D z => by
    obtain ⟨y, e⟩ := matrix_linear_exists_of_matrix_lem_38 matrix_eq_zero_lem_168 (δ := D) (CoreArithmeticNs2568.MatrixLinearNs1282.matrix_linear_prop_of_mvpoly_poly_lem_16 _ (by simp [sum_eq_zero_lem_176]) (fun x y p q => by
      rw [mulVec_add, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, p, q]; noncomm_ring) fun i t => by
        rw [mulVec_smul, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        exact congrArg _ (sub_eq_zero.1 (congrFun (congrArg Prod.fst z) i)).symm)
    subst e
    have f : T *ᵥ y = y := matrix_inj_exists_lem matrix_eq_zero_lem_168 (hT.1.mul_right_cancel ((hT.2 y).symm.trans (sub_eq_zero.1 (congrArg Prod.snd z)).symm))
    obtain ⟨t, m⟩ := polynomial_rings_eq_lem_4406 y f
    exact ⟨(t, ⟨_, m, show T *ᵥ _ = _ by rw [mulVec_sub, f, (mvpoly_poly_eq_lem_1986 t).1]; rfl⟩), congrArg (ad L _) (add_sub_cancel _ _)⟩
  have p0 := combinatorics_graph_lt_lem_732 (l := l)
  have p1 := (norm_le_lem_104 (l := l)).le
  obtain ⟨δ₀, d0, d1⟩ : ∃ δ₀, 0 < δ₀ ∧ K * (K * δ₀) = IsNormPrimeLtPred l ^ 2 * IsNormPrimeLtPred l := ⟨IsNormPrimeLtPred l ^ 2 * IsNormPrimeLtPred l / K / K, by positivity, by field_simp⟩
  have p2 : IsNormPrimeLtPred l ^ 2 ≤ 1 := pow_le_one₀ p0.le p1
  have d2 : K * δ₀ ≤ IsNormPrimeLtPred l ^ 2 := (le_mul_of_one_le_left (by positivity) K1).trans (d1.trans_le (mul_le_of_le_one_right (by positivity) p1))
  have mvpolyPolyDef_504 {t} (h : ‖t‖ ≤ 1) : ‖β t‖ ≤ IsNormPrimeLtPred l ^ 2 := (mvpoly_poly_eq_lem_1986 t).2.trans (mul_le_of_le_one_right (by positivity) h)
  have core_arithmetic_eq_lem_2456 {t t' τ} (h_le_hyp_8912 : τ ≤ 1) (h : ‖t‖ ≤ τ) (h' : ‖t'‖ ≤ τ) : ‖ad L _ (β (t - t'))‖ ≤ ‖t - t'‖ ∧
      ‖IsNormSumLePred8 (-ad L _ (β t')) * IsNormSumLePred8 (ad L _ (β t)) - 1 - ad L _ (β (t - t'))‖ ≤ τ * ‖t - t'‖ := by
    have k := (norm_le_lem_990 L _).trans ((mvpoly_poly_eq_lem_1986 (t - t')).2.trans (mul_le_of_le_one_left (norm_nonneg _) p2))
    have := norm_le_lem_640 (mul_le_of_le_one_right (by positivity) h_le_hyp_8912) ((norm_le_lem_990 L _).trans ((mvpoly_poly_eq_lem_1986 t').2.trans (by gcongr)))
      ((norm_le_lem_990 L _).trans ((mvpoly_poly_eq_lem_1986 t).2.trans (by gcongr)))
    rw [← matrix_linear_eq_lem_7996, ← map_sub, inv_pow, inv_mul_cancel_left₀ (by positivity)] at this
    exact ⟨k, this.trans (mul_le_mul_of_nonneg_left k ((norm_nonneg _).trans h))⟩
  have I (g) (g1 : MatrixLinearNs2814 L g) (g2 : Commute g T) (coreArithmeticDef_2204 : ‖g - 1‖ ≤ δ₀) (m : ℕ) : ∃ t z h, ‖t‖ ≤ K * δ₀ ∧ MatrixLinearNs2814 L z ∧ Commute z T ∧
      ‖z - 1‖ ≤ IsNormPrimeLtPred l ^ m * δ₀ ∧ ‖h‖ ≤ 1 ∧ (∀ a ∈ 𝔥, h *ᵥ a ∈ 𝔥) ∧ g = IsNormSumLePred8 (ad L _ (β t)) * z * h := by
    induction m with
    | zero => exact ⟨0, g, 1, by rw [norm_zero]; positivity, g1, g2, by simpa using coreArithmeticDef_2204, matrix_norm_le_lem_14, by simp, by simp [sum_eq_zero_lem_176, norm_le_lem_218]⟩
    | succ m ih =>
      obtain ⟨t, z, h, t1, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, h1, h2, e⟩ := ih
      rw [pow_succ', mul_assoc]
      have δ0 : 0 < IsNormPrimeLtPred l ^ m * δ₀ := by positivity
      have h_step_hyp_59176 : K * (IsNormPrimeLtPred l ^ m * δ₀) ≤ K * δ₀ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left d0.le (pow_le_one₀ p0.le p1)) (by positivity)
      generalize IsNormPrimeLtPred l ^ m * δ₀ = δ at *
      obtain ⟨⟨s, w, abelianHeightsDef_260, complexAnalyticDef_38⟩, a1, a2⟩ := A (z - 1)
      obtain ⟨s1, complexAnalyticDef_128 : ‖w‖ ≤ _⟩ := norm_prod_le_iff.1 (a1.trans (mul_le_mul_of_nonneg_left matrix_linear_mem_lem_616 (by positivity)))
      have n1 : K * δ₀ * (K * δ) ≤ IsNormPrimeLtPred l ^ 2 * (IsNormPrimeLtPred l * δ) := le_of_eq (by linear_combination δ * d1)
      have polynomial_rings_not_lem_24 := n1.trans (mul_le_of_le_one_left (by positivity) p2)
      have convexMeasureDef_106 : K * δ * (K * δ) ≤ K * δ₀ * (K * δ) := by gcongr
      have polynomial_rings_le_lem_1608 : IsNormPrimeLtPred l * δ ≤ K * δ := by gcongr; exact p1.trans K1
      have t2 := norm_le_lem_872 t1 (s1.trans h_step_hyp_59176)
      have complexAnalyticDef_66 := complexAnalyticDef_128.trans (h_step_hyp_59176.trans d2)
      have h_le_hyp_11112 := (norm_le_lem_990 L w).trans complexAnalyticDef_128
      obtain ⟨x1, -, -, core_arithmetic_le_lem_5742⟩ := artinGaloisDef_1474 hT.2 (mvpolyPolyDef_504 (t1.trans (d2.trans p2))) (mvpoly_poly_eq_lem_1986 t).1
      obtain ⟨core_arithmetic_le_lem_1694, -, h_val_hyp_172, y2⟩ := artinGaloisDef_1474 hT.2 (y := -β (t + s)) (norm_neg (β _) ▸ mvpolyPolyDef_504 (t2.trans (d2.trans p2))) (by rw [mulVec_neg, (mvpoly_poly_eq_lem_1986 _).1])
      obtain ⟨u1, -, wittMvpolyPolyDef_84, core_arithmetic_eq_lem_20322⟩ := artinGaloisDef_1474 hT.2 (y := -w) (norm_neg w ▸ complexAnalyticDef_66) (by rw [mulVec_neg]; exact congrArg _ complexAnalyticDef_38)
      rw [matrix_linear_eq_lem_11984] at core_arithmetic_le_lem_1694 y2 h_val_hyp_172 u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
      rw [neg_neg] at h_val_hyp_172 wittMvpolyPolyDef_84
      obtain ⟨c1, c2⟩ := core_arithmetic_eq_lem_2456 (d2.trans p2) t1 t2
      rw [sub_add_cancel_left, norm_neg] at c1 c2
      refine ⟨t + s, IsNormSumLePred8 (-ad L _ (β (t + s))) * IsNormSumLePred8 (ad L _ (β t)) * z * IsNormSumLePred8 (-ad L _ w), IsNormSumLePred8 (ad L _ w) * h, t2,
        ((MatrixLinearNs2814.mul core_arithmetic_le_lem_1694.1.2 x1.1.2).mul matrix_linear_mem_lem_1776).mul u1.1.2, ((y2.mul_left core_arithmetic_le_lem_5742).mul_left matrix_linear_ne_zero_lem_38).mul_left core_arithmetic_eq_lem_20322, ?_,
        (matrixLinearDef_216 (norm_le_lem_828 (h_le_hyp_11112.trans (h_step_hyp_59176.trans d2))) h).trans h1, fun a m => ?_, ?_⟩
      · have k : ‖z - 1 - ad L _ (β s + w)‖ ≤ IsNormPrimeLtPred l * δ := a2.trans (le_trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2
          ⟨(pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ * (K * δ))).2 fun i => ?_, ?_⟩) (by positivity))
          (mul_assoc K δ _ ▸ convexMeasureDef_106.trans polynomial_rings_not_lem_24))
        · have := det_eq_lem_342 polynomial_rings_le_lem_1608 (convexMeasureDef_106.trans polynomial_rings_not_lem_24) (c2.trans ((by gcongr : _ ≤ K * δ₀ * (K * δ)).trans polynomial_rings_not_lem_24)) k (c1.trans s1)
            ((norm_le_lem_990 L _).trans (norm_le_lem_872 ((mvpoly_poly_eq_lem_1986 s).2.trans ((mul_le_of_le_one_left (norm_nonneg _) p2).trans s1)) complexAnalyticDef_128))
          rw [← matrix_linear_eq_lem_7480, map_neg, neg_add_cancel_left] at this
          simpa only [add_neg_cancel, sub_zero] using det_eq_lem_342 polynomial_rings_le_lem_1608 (convexMeasureDef_106.trans polynomial_rings_not_lem_24) this ((norm_le_lem_1070 (A := -ad L _ w)
            (norm_neg (ad L _ w) ▸ h_le_hyp_11112.trans (h_step_hyp_59176.trans d2))).trans (by
              rw [norm_neg, inv_pow, inv_mul_le_iff₀ (by positivity), sq ‖_‖]
              exact (mul_self_le_mul_self (norm_nonneg _) h_le_hyp_11112).trans (convexMeasureDef_106.trans n1))) h_le_hyp_11112 (norm_neg (ad L _ w) ▸ h_le_hyp_11112)
        · change ‖(z - 1) * ad L _ (Pi.single i 1) - ad L _ (Pi.single i 1) * (z - 1) - ad L _ ((z - 1) *ᵥ Pi.single i 1)‖ ≤ _
          rw [show (z - 1) * ad L _ (Pi.single i 1) - ad L _ (Pi.single i 1) * (z - 1) - ad L _ ((z - 1) *ᵥ Pi.single i 1) =
            ad L _ ((z - 1) *ᵥ Pi.single i 1) * (z - 1) by rw [sub_mulVec, one_mulVec, matrix_linear_eq_lem_7996, sub_mul z, matrix_linear_mem_lem_1776]; noncomm_ring]
          exact (norm_mul_le _ _).trans (mul_le_mul ((norm_le_lem_990 L _).trans ((matrix_norm_le_lem_26 _ _).trans (by simpa [Pi.norm_single] using matrix_linear_mem_lem_616)))
            (matrix_linear_mem_lem_616.trans (le_mul_of_one_le_left δ0.le K1)) (norm_nonneg _) δ0.le)
        · change ‖(z - 1) * T - T * (z - 1)‖ ≤ _
          rw [(matrix_linear_ne_zero_lem_38.sub_left (Commute.one_left T)).eq, sub_self, norm_zero]; positivity
      · rw [← mulVec_mulVec]
        refine combinatorics_graph_mem_of_submodule_norm_lem (h_le_hyp_11112.trans (h_step_hyp_59176.trans d2)) 𝔥 (fun v p => ?_) _ (h2 a m)
        rw [matrix_eq_lem_1910]; exact neg_mem ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 abelianHeightsDef_260 v) p)
      · simp only [← mul_assoc]
        rw [mul_eq_one_comm.1 h_val_hyp_172, one_mul, mul_assoc _ _ (IsNormSumLePred8 (ad L _ w)), wittMvpolyPolyDef_84, mul_one, e]
  obtain ⟨s₀, s1, s2, witt_subspace_eq_lem_2272⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall (0 : CoreArithmeticNs1920 n ℚ_[l]) 1).totallyBounded.subset
    (s₁ := {g | matrixDef_514 L g ∧ Commute g T}) fun g m => mem_closedBall_zero_iff.2 ((norm_le_lem_1184 zero_le_one).2 m.1.2.1)) δ₀ d0
  refine ⟨s2.toFinset.card, fun m => ⟨(s2.toFinset ×ˢ Finset.univ).image fun p : _ × (Fin d → Fin (l ^ m)) =>
    p.1 * IsNormSumLePred8 (ad L _ (β fun i => (p.2 i : ℕ))), Finset.card_image_le.trans ?_, fun g g1 g2 => ?_⟩⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨u, m₀, wittMvpolyPolyDef_84⟩ := Set.mem_iUnion₂.1 (witt_subspace_eq_lem_2272 ⟨g1, g2⟩)
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := s1 m₀
  have u4 := mul_nonsing_inv u ((isUnit_iff_isUnit_det u).1 u1.1.1)
  have h_lt_hyp_1872 := (norm_le_lem_1184 zero_le_one).2 u1.2.2
  obtain ⟨t, z, h, t1, -, -, matrix_linear_mem_lem_616, h1, h2, e⟩ := I (u⁻¹ * g) ((MatrixLinearNs2814.core_arithmetic_eq_lem_90 u1.1.2 u4).mul g1.1.2) (Commute.mul_left
    (Commute.units_inv_left (u := ⟨u, u⁻¹, u4, mul_eq_one_comm.1 u4⟩) core_arithmetic_eq_lem_20322) g2) (by
      rw [← mul_eq_one_comm.1 u4, ← mul_sub]; exact (matrixLinearDef_216 h_lt_hyp_1872 _).trans (mem_ball_iff_norm.1 wittMvpolyPolyDef_84).le) m
  replace t1 := t1.trans (d2.trans p2)
  replace matrix_linear_mem_lem_616 := matrix_linear_mem_lem_616.trans (mul_le_of_le_one_right (by positivity) ((le_mul_of_one_le_left d0.le K1).trans (d2.trans p2)))
  choose a a1 using fun i => show ∃ a : Fin (l ^ m), ‖t i - (a : ℕ)‖ ≤ IsNormPrimeLtPred l ^ m from ⟨⟨_, PadicInt.appr_lt
    ⟨t i, (norm_le_pi_norm t i).trans t1⟩ m⟩, combinatorics_graph_eq_lem_2690 (l := l) m ▸ (PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 (PadicInt.appr_spec m _)⟩
  have a2 : ‖fun i => ((a i : ℕ) : ℚ_[l])‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => norm_le_lem_154 _
  have a3 : ‖t - fun i => ((a i : ℕ) : ℚ_[l])‖ ≤ IsNormPrimeLtPred l ^ m := (pi_norm_le_iff_of_nonneg (by positivity)).2 a1
  obtain ⟨x1, core_arithmetic_le_lem_5742, -, -⟩ := artinGaloisDef_1474 hT.2 (mvpolyPolyDef_504 a2) (mvpoly_poly_eq_lem_1986 _).1
  obtain ⟨c1, c2⟩ := core_arithmetic_eq_lem_2456 le_rfl t1 a2
  have o {y : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖y - 1‖ ≤ IsNormPrimeLtPred l ^ m) : ‖y‖ ≤ 1 := sub_add_cancel y 1 ▸ norm_le_lem_872 (h.trans (pow_le_one₀ p0.le p1)) matrix_norm_le_lem_14
  have matrix_linear_eq_lem_12938 := norm_le_lem_872 (c2.trans ((one_mul _).trans_le a3)) (c1.trans a3)
  rw [sub_add_cancel] at matrix_linear_eq_lem_12938
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product (s2.mem_toFinset.2 m₀) (Finset.mem_univ a)),
    ⟨⟨u1.1.1.mul x1.1.1, MatrixLinearNs2814.mul u1.1.2 x1.1.2⟩, (norm_le_lem_1184 zero_le_one).1 ((matrixLinearDef_216 ((norm_le_lem_1184 zero_le_one).2 u1.2.1) _).trans ((norm_le_lem_1184 zero_le_one).2 x1.2.1)),
      (norm_le_lem_1184 zero_le_one).1 ?_⟩, ?_⟩ <;> rw [Matrix.mul_inv_rev]
  · exact (norm_sum_eq_lem_28 h_lt_hyp_1872 _).trans ((norm_le_lem_1184 zero_le_one).2 x1.2.2)
  · rw [core_arithmetic_le_lem_5742, mul_assoc, e, mul_assoc, ← mul_assoc]
    exact combinatorics_graph_prop_of_norm_lem_12 (o matrix_linear_eq_lem_12938) ((norm_sum_eq_lem_28 h1 z).trans (o matrix_linear_mem_lem_616)) (combinatorics_graph_eq_of_norm_lem_10 _ matrix_linear_eq_lem_12938) (combinatorics_graph_prop_of_norm_lem_12 (o matrix_linear_mem_lem_616) h1 (combinatorics_graph_eq_of_norm_lem_10 _ matrix_linear_mem_lem_616) (norm_le_lem_596 _ _ h2))

theorem card_le_of_mvpoly_poly_lem_20 : TensorLiouvilleNs22 := IsMatrixLinearEqPred1772 matrix_linear_eq_lem_3298
end PureShimura.PolynomialRingsNs606.MatrixLinearNs1774
