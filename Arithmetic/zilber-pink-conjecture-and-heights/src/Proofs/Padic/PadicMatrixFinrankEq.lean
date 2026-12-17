import Proofs.Padic.PadicMatrixFinrank2
import Proofs.Padic.PadicPolyMatrixEq12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.PadicMatrixNs2
open Matrix IsUltrametricDist aux_sym_6671.E.AuxNs4262 aux_sym_6671.L

theorem aux_lem_2822 {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] (f : E →ₗ[K] F) :
    ∃ g : F →ₗ[K] E, ∀ x, f (g (f x)) = f x := by
  obtain ⟨a, ha⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨b, hb⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  exact ⟨a ∘ₗ b, fun x => congrArg Subtype.val ((LinearMap.congr_fun ha _).trans (LinearMap.congr_fun hb (f.rangeRestrict x)))⟩
theorem aux_sym_7138 {K E F G : Type} [NontriviallyNormedField K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace K F] [NormedAddCommGroup G] [NormedSpace K G] [FiniteDimensional K F] [FiniteDimensional K G]
    (Φ : E →ₗ[K] F) (Λ : F →ₗ[K] G) (h : ∀ D, Λ D = 0 → ∃ e, Φ e = D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D, ∃ e, ‖e‖ ≤ C * ‖D‖ ∧ ‖D - Φ e‖ ≤ C * ‖Λ D‖ := by
  obtain ⟨P, p⟩ := aux_lem_2822 Λ
  obtain ⟨Q, q⟩ := aux_lem_2822 Φ
  obtain ⟨a, a0, ha⟩ := (Q ∘ₗ (.id - P ∘ₗ Λ)).toContinuousLinearMap.bound
  obtain ⟨b, aux_sym_3389, hb⟩ := P.toContinuousLinearMap.bound
  refine ⟨1 + a + b, by linarith, fun D => ⟨Q (D - P (Λ D)), (ha D).trans (by gcongr; linarith), ?_⟩⟩
  obtain ⟨e, k⟩ := h (D - P (Λ D)) (by rw [map_sub, p, sub_self])
  rw [← k, q, k, sub_sub_cancel]
  exact (hb _).trans (by gcongr; linarith)
theorem norm_le_lem_217 {A : Type} [SeminormedAddCommGroup A] [IsUltrametricDist A] {a b : A} {r : ℝ} (p : ‖a‖ ≤ r) (q : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (norm_add_le_max a b).trans (max_le p q)
theorem aux_sym_9805 {𝔸 : Type} [NormedRing 𝔸] [IsUltrametricDist 𝔸] {A B a b : 𝔸} {ε η : ℝ} (l : ε ≤ η) (s : η * η ≤ ε) (p : ‖A - 1 - a‖ ≤ ε)
    (q : ‖B - 1 - b‖ ≤ ε) (p' : ‖a‖ ≤ η) (q' : ‖b‖ ≤ η) : ‖A * B - 1 - (a + b)‖ ≤ ε := by
  rw [show A * B - 1 - (a + b) = A - 1 - a + (B - 1 - b) + (A - 1 - a + a) * (B - 1 - b + b) by noncomm_ring]
  exact norm_le_lem_217 (norm_le_lem_217 p q) ((norm_mul_le _ _).trans ((mul_le_mul (norm_le_lem_217 (p.trans l) p') (norm_le_lem_217 (q.trans l) q') (norm_nonneg _)
    ((norm_nonneg _).trans p')).trans s))

variable {l : ℕ} [Fact l.Prime] {n : ℕ} {L : MatrixSumStruct n} {T : aux_sym_5046 n ℚ_[l]}
theorem aux_sym_7649 (N : aux_sym_6650 n ℚ_[l]) (s : ∀ x ∈ N, T *ᵥ x ∈ N) (h : ∃ a, T *ᵥ a - a ∉ N) : ∃ (d : ℕ) (β : (Fin d → ℚ_[l]) →ₗ[ℚ_[l]] aux_sym_3583 n ℚ_[l]),
    d < Module.finrank ℚ_[l] (aux_sym_3583 n ℚ_[l] ⧸ N) ∧ (∀ t, T *ᵥ β t = β t ∧ ‖β t‖ ≤ aux_sym_4543 l ^ 2 * ‖t‖) ∧ ∀ y, T *ᵥ y = y → ∃ t, y - β t ∈ N := by
  obtain ⟨W, w⟩ : ∃ W : aux_sym_6650 n ℚ_[l], ∀ y, y ∈ W ↔ T *ᵥ y = y := ⟨LinearMap.eqLocus T.mulVecLin .id, fun _ => Iff.rfl⟩
  obtain ⟨a, ha⟩ := (N.mkQ ∘ₗ W.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have e := (Module.finBasis ℚ_[l] (LinearMap.range (N.mkQ ∘ₗ W.subtype))).equivFun
  obtain ⟨C, -, c⟩ := (W.subtype ∘ₗ a ∘ₗ e.symm.toLinearMap).toContinuousLinearMap.bound
  obtain ⟨k, hk⟩ := (aux_decl_442 (l := l) C (pow_pos (aux_sym_6612 (l := l)) 2)).exists
  refine ⟨_, (l : ℚ_[l]) ^ k • W.subtype ∘ₗ a ∘ₗ e.symm.toLinearMap, Submodule.finrank_lt fun t => ?_,
    fun t => ⟨(w _).1 (W.smul_mem _ (Subtype.prop _)), ?_⟩,
    fun y p => ⟨((l : ℚ_[l]) ^ k)⁻¹ • e ((N.mkQ ∘ₗ W.subtype).rangeRestrict ⟨y, (w y).2 p⟩), ?_⟩⟩
  · obtain ⟨x, h⟩ := h
    obtain ⟨y, p⟩ := t.ge (Submodule.mem_top (x := N.mkQ x))
    replace p : y.1 - x ∈ N := (Submodule.Quotient.eq N).1 p
    exact h (by simpa [mulVec_sub, (w _).1 y.2] using sub_mem p (s _ p))
  · rw [LinearMap.smul_apply, norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (c t) (by positivity)).trans (mul_assoc _ C _ ▸ mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
  · rw [map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ aux_sym_7933), one_smul, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    exact (Submodule.Quotient.eq N).1 (congrArg Subtype.val (LinearMap.congr_fun ha
      ((N.mkQ ∘ₗ W.subtype).rangeRestrict ⟨y, (w y).2 p⟩))).symm
theorem aux_sym_9900 (hT : aux_sym_10576 L T) {y : aux_sym_3583 n ℚ_[l]} (h : ‖y‖ ≤ aux_sym_4543 l ^ 2) (f : T *ᵥ y = y) : aux_sym_5717 L (sumDef_66 (ad L _ y)) ∧
    (sumDef_66 (ad L _ y))⁻¹ = sumDef_66 (-ad L _ y) ∧ sumDef_66 (ad L _ y) * sumDef_66 (-ad L _ y) = 1 ∧ Commute (sumDef_66 (ad L _ y)) T :=
  have k := (norm_le_lem_255 L y).trans h
  have a := eq_of_norm_lem_9 L k fun x => (aux_eq_lem_5927 y x).symm
  ⟨a.1, a.2, eq_of_norm_lem_7 k, of_norm_lem_48 k ((hT y).trans (by rw [f])).symm⟩

theorem aux_sym_2755 : finsetCardDef_69 := by
  classical
  intro n L l _ 𝔥 T ⟨J, aux_sym_5952⟩ hT _ hh ha
  obtain ⟨d, β, hd, aux_sym_8407, aux_sym_6691⟩ := aux_sym_7649 _ (aux_mem_lem_1329 L hT hh) ha
  obtain ⟨K, K1, A⟩ := aux_sym_7138 (aux_sym_5248 L ℚ_[l] ∘ₗ β.coprod (aux_sym_9307 L 𝔥 ⊓ LinearMap.eqLocus T.mulVecLin .id).subtype)
    (LinearMap.prod (LinearMap.pi fun i => LinearMap.mulRight ℚ_[l] (ad L _ (Pi.single i 1)) - LinearMap.mulLeft ℚ_[l] (ad L _ (Pi.single i 1)) -
      aux_sym_5248 L _ ∘ₗ linearMapDef_17 (Pi.single i 1)) (LinearMap.mulRight ℚ_[l] T - LinearMap.mulLeft ℚ_[l] T)) fun D z => by
    obtain ⟨y, e⟩ := eq_of_matrix_lem_467 aux_sym_5952 (δ := D) (aux_sym_6929.aux_sym_4990.aux_sym_378 _ (by simp [aux_eq_zero_lem_1359]) (fun x y p q => by
      rw [mulVec_add, aux_sym_5935, aux_sym_5935, p, q]; noncomm_ring) fun i t => by
        rw [mulVec_smul, aux_sym_8511, aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        exact congrArg _ (sub_eq_zero.1 (congrFun (congrArg Prod.fst z) i)).symm)
    subst e
    have f : T *ᵥ y = y := aux_injective_lem_139 aux_sym_5952 (hT.1.mul_right_cancel ((hT.2 y).symm.trans (sub_eq_zero.1 (congrArg Prod.snd z)).symm))
    obtain ⟨t, m⟩ := aux_sym_6691 y f
    exact ⟨(t, ⟨_, m, show T *ᵥ _ = _ by rw [mulVec_sub, f, (aux_sym_8407 t).1]; rfl⟩), congrArg (ad L _) (add_sub_cancel _ _)⟩
  have p0 := aux_lt_lem_1210 (l := l)
  have p1 := (aux_lt_lem_122 (l := l)).le
  obtain ⟨δ₀, d0, d1⟩ : ∃ δ₀, 0 < δ₀ ∧ K * (K * δ₀) = aux_sym_4543 l ^ 2 * aux_sym_4543 l := ⟨aux_sym_4543 l ^ 2 * aux_sym_4543 l / K / K, by positivity, by field_simp⟩
  have p2 : aux_sym_4543 l ^ 2 ≤ 1 := pow_le_one₀ p0.le p1
  have d2 : K * δ₀ ≤ aux_sym_4543 l ^ 2 := (le_mul_of_one_le_left (by positivity) K1).trans (d1.trans_le (mul_le_of_le_one_right (by positivity) p1))
  have aux_sym_3823 {t} (h : ‖t‖ ≤ 1) : ‖β t‖ ≤ aux_sym_4543 l ^ 2 := (aux_sym_8407 t).2.trans (mul_le_of_le_one_right (by positivity) h)
  have aux_sym_1265 {t t' τ} (h_step_31902 : τ ≤ 1) (h : ‖t‖ ≤ τ) (h' : ‖t'‖ ≤ τ) : ‖ad L _ (β (t - t'))‖ ≤ ‖t - t'‖ ∧
      ‖sumDef_66 (-ad L _ (β t')) * sumDef_66 (ad L _ (β t)) - 1 - ad L _ (β (t - t'))‖ ≤ τ * ‖t - t'‖ := by
    have k := (norm_le_lem_255 L _).trans ((aux_sym_8407 (t - t')).2.trans (mul_le_of_le_one_left (norm_nonneg _) p2))
    have := norm_le_lem_154 (mul_le_of_le_one_right (by positivity) h_step_31902) ((norm_le_lem_255 L _).trans ((aux_sym_8407 t').2.trans (by gcongr)))
      ((norm_le_lem_255 L _).trans ((aux_sym_8407 t).2.trans (by gcongr)))
    rw [← aux_sym_6328, ← map_sub, inv_pow, inv_mul_cancel_left₀ (by positivity)] at this
    exact ⟨k, this.trans (mul_le_mul_of_nonneg_left k ((norm_nonneg _).trans h))⟩
  have I (g) (g1 : aux_sym_10576 L g) (g2 : Commute g T) (aux_sym_8244 : ‖g - 1‖ ≤ δ₀) (m : ℕ) : ∃ t z h, ‖t‖ ≤ K * δ₀ ∧ aux_sym_10576 L z ∧ Commute z T ∧
      ‖z - 1‖ ≤ aux_sym_4543 l ^ m * δ₀ ∧ ‖h‖ ≤ 1 ∧ (∀ a ∈ 𝔥, h *ᵥ a ∈ 𝔥) ∧ g = sumDef_66 (ad L _ (β t)) * z * h := by
    induction m with
    | zero => exact ⟨0, g, 1, by rw [norm_zero]; positivity, g1, g2, by simpa using aux_sym_8244, norm_le_lem_114, by simp, by simp [aux_eq_zero_lem_1359, aux_eq_lem_3059]⟩
    | succ m ih =>
      obtain ⟨t, z, h, t1, aux_sym_7014, aux_sym_619, aux_sym_2634, h1, h2, e⟩ := ih
      rw [pow_succ', mul_assoc]
      have δ0 : 0 < aux_sym_4543 l ^ m * δ₀ := by positivity
      have h_step_52365 : K * (aux_sym_4543 l ^ m * δ₀) ≤ K * δ₀ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left d0.le (pow_le_one₀ p0.le p1)) (by positivity)
      generalize aux_sym_4543 l ^ m * δ₀ = δ at *
      obtain ⟨⟨s, w, aux_sym_3055, aux_sym_2416⟩, a1, a2⟩ := A (z - 1)
      obtain ⟨s1, aux_sym_9490 : ‖w‖ ≤ _⟩ := norm_prod_le_iff.1 (a1.trans (mul_le_mul_of_nonneg_left aux_sym_2634 (by positivity)))
      have n1 : K * δ₀ * (K * δ) ≤ aux_sym_4543 l ^ 2 * (aux_sym_4543 l * δ) := le_of_eq (by linear_combination δ * d1)
      have aux_sym_6544 := n1.trans (mul_le_of_le_one_left (by positivity) p2)
      have aux_sym_1186 : K * δ * (K * δ) ≤ K * δ₀ * (K * δ) := by gcongr
      have aux_sym_9071 : aux_sym_4543 l * δ ≤ K * δ := by gcongr; exact p1.trans K1
      have t2 := norm_le_lem_217 t1 (s1.trans h_step_52365)
      have aux_sym_4648 := aux_sym_9490.trans (h_step_52365.trans d2)
      have h_step_39768 := (norm_le_lem_255 L w).trans aux_sym_9490
      obtain ⟨x1, -, -, aux_sym_9368⟩ := aux_sym_9900 hT.2 (aux_sym_3823 (t1.trans (d2.trans p2))) (aux_sym_8407 t).1
      obtain ⟨aux_sym_2778, -, h_step_28263, y2⟩ := aux_sym_9900 hT.2 (y := -β (t + s)) (norm_neg (β _) ▸ aux_sym_3823 (t2.trans (d2.trans p2))) (by rw [mulVec_neg, (aux_sym_8407 _).1])
      obtain ⟨u1, -, aux_sym_10939, aux_sym_8753⟩ := aux_sym_9900 hT.2 (y := -w) (norm_neg w ▸ aux_sym_4648) (by rw [mulVec_neg]; exact congrArg _ aux_sym_2416)
      rw [aux_eq_lem_14178] at aux_sym_2778 y2 h_step_28263 u1 aux_sym_8753 aux_sym_10939
      rw [neg_neg] at h_step_28263 aux_sym_10939
      obtain ⟨c1, c2⟩ := aux_sym_1265 (d2.trans p2) t1 t2
      rw [sub_add_cancel_left, norm_neg] at c1 c2
      refine ⟨t + s, sumDef_66 (-ad L _ (β (t + s))) * sumDef_66 (ad L _ (β t)) * z * sumDef_66 (-ad L _ w), sumDef_66 (ad L _ w) * h, t2,
        ((aux_sym_10576.mul aux_sym_2778.1.2 x1.1.2).mul aux_sym_7014).mul u1.1.2, ((y2.mul_left aux_sym_9368).mul_left aux_sym_619).mul_left aux_sym_8753, ?_,
        (aux_sym_1545 (norm_le_lem_202 (h_step_39768.trans (h_step_52365.trans d2))) h).trans h1, fun a m => ?_, ?_⟩
      · have k : ‖z - 1 - ad L _ (β s + w)‖ ≤ aux_sym_4543 l * δ := a2.trans (le_trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2
          ⟨(pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ * (K * δ))).2 fun i => ?_, ?_⟩) (by positivity))
          (mul_assoc K δ _ ▸ aux_sym_1186.trans aux_sym_6544))
        · have := aux_sym_9805 aux_sym_9071 (aux_sym_1186.trans aux_sym_6544) (c2.trans ((by gcongr : _ ≤ K * δ₀ * (K * δ)).trans aux_sym_6544)) k (c1.trans s1)
            ((norm_le_lem_255 L _).trans (norm_le_lem_217 ((aux_sym_8407 s).2.trans ((mul_le_of_le_one_left (norm_nonneg _) p2).trans s1)) aux_sym_9490))
          rw [← aux_sym_5935, map_neg, neg_add_cancel_left] at this
          simpa only [add_neg_cancel, sub_zero] using aux_sym_9805 aux_sym_9071 (aux_sym_1186.trans aux_sym_6544) this ((norm_le_lem_284 (A := -ad L _ w)
            (norm_neg (ad L _ w) ▸ h_step_39768.trans (h_step_52365.trans d2))).trans (by
              rw [norm_neg, inv_pow, inv_mul_le_iff₀ (by positivity), sq ‖_‖]
              exact (mul_self_le_mul_self (norm_nonneg _) h_step_39768).trans (aux_sym_1186.trans n1))) h_step_39768 (norm_neg (ad L _ w) ▸ h_step_39768)
        · change ‖(z - 1) * ad L _ (Pi.single i 1) - ad L _ (Pi.single i 1) * (z - 1) - ad L _ ((z - 1) *ᵥ Pi.single i 1)‖ ≤ _
          rw [show (z - 1) * ad L _ (Pi.single i 1) - ad L _ (Pi.single i 1) * (z - 1) - ad L _ ((z - 1) *ᵥ Pi.single i 1) =
            ad L _ ((z - 1) *ᵥ Pi.single i 1) * (z - 1) by rw [sub_mulVec, one_mulVec, aux_sym_6328, sub_mul z, aux_sym_7014]; noncomm_ring]
          exact (norm_mul_le _ _).trans (mul_le_mul ((norm_le_lem_255 L _).trans ((norm_le_lem_310 _ _).trans (by simpa [Pi.norm_single] using aux_sym_2634)))
            (aux_sym_2634.trans (le_mul_of_one_le_left δ0.le K1)) (norm_nonneg _) δ0.le)
        · change ‖(z - 1) * T - T * (z - 1)‖ ≤ _
          rw [(aux_sym_619.sub_left (Commute.one_left T)).eq, sub_self, norm_zero]; positivity
      · rw [← mulVec_mulVec]
        refine mem_of_submodule_norm_lem_2 (h_step_39768.trans (h_step_52365.trans d2)) 𝔥 (fun v p => ?_) _ (h2 a m)
        rw [aux_eq_lem_10312]; exact neg_mem ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 aux_sym_3055 v) p)
      · simp only [← mul_assoc]
        rw [mul_eq_one_comm.1 h_step_28263, one_mul, mul_assoc _ _ (sumDef_66 (ad L _ w)), aux_sym_10939, mul_one, e]
  obtain ⟨s₀, s1, s2, aux_sym_7098⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall (0 : aux_sym_5046 n ℚ_[l]) 1).totallyBounded.subset
    (s₁ := {g | aux_sym_5717 L g ∧ Commute g T}) fun g m => mem_closedBall_zero_iff.2 ((aux_sym_10707 zero_le_one).2 m.1.2.1)) δ₀ d0
  refine ⟨s2.toFinset.card, fun m => ⟨(s2.toFinset ×ˢ Finset.univ).image fun p : _ × (Fin d → Fin (l ^ m)) =>
    p.1 * sumDef_66 (ad L _ (β fun i => (p.2 i : ℕ))), Finset.card_image_le.trans ?_, fun g g1 g2 => ?_⟩⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨u, m₀, aux_sym_10939⟩ := Set.mem_iUnion₂.1 (aux_sym_7098 ⟨g1, g2⟩)
  obtain ⟨u1, aux_sym_8753⟩ := s1 m₀
  have u4 := mul_nonsing_inv u ((isUnit_iff_isUnit_det u).1 u1.1.1)
  have h_step_45198 := (aux_sym_10707 zero_le_one).2 u1.2.2
  obtain ⟨t, z, h, t1, -, -, aux_sym_2634, h1, h2, e⟩ := I (u⁻¹ * g) ((aux_sym_10576.aux_decl_130 u1.1.2 u4).mul g1.1.2) (Commute.mul_left
    (Commute.units_inv_left (u := ⟨u, u⁻¹, u4, mul_eq_one_comm.1 u4⟩) aux_sym_8753) g2) (by
      rw [← mul_eq_one_comm.1 u4, ← mul_sub]; exact (aux_sym_1545 h_step_45198 _).trans (mem_ball_iff_norm.1 aux_sym_10939).le) m
  replace t1 := t1.trans (d2.trans p2)
  replace aux_sym_2634 := aux_sym_2634.trans (mul_le_of_le_one_right (by positivity) ((le_mul_of_one_le_left d0.le K1).trans (d2.trans p2)))
  choose a a1 using fun i => show ∃ a : Fin (l ^ m), ‖t i - (a : ℕ)‖ ≤ aux_sym_4543 l ^ m from ⟨⟨_, PadicInt.appr_lt
    ⟨t i, (norm_le_pi_norm t i).trans t1⟩ m⟩, aux_eq_lem_7294 (l := l) m ▸ (PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 (PadicInt.appr_spec m _)⟩
  have a2 : ‖fun i => ((a i : ℕ) : ℚ_[l])‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => norm_le_lem_40 _
  have a3 : ‖t - fun i => ((a i : ℕ) : ℚ_[l])‖ ≤ aux_sym_4543 l ^ m := (pi_norm_le_iff_of_nonneg (by positivity)).2 a1
  obtain ⟨x1, aux_sym_9368, -, -⟩ := aux_sym_9900 hT.2 (aux_sym_3823 a2) (aux_sym_8407 _).1
  obtain ⟨c1, c2⟩ := aux_sym_1265 le_rfl t1 a2
  have o {y : aux_sym_5046 n ℚ_[l]} (h : ‖y - 1‖ ≤ aux_sym_4543 l ^ m) : ‖y‖ ≤ 1 := sub_add_cancel y 1 ▸ norm_le_lem_217 (h.trans (pow_le_one₀ p0.le p1)) norm_le_lem_114
  have aux_sym_10146 := norm_le_lem_217 (c2.trans ((one_mul _).trans_le a3)) (c1.trans a3)
  rw [sub_add_cancel] at aux_sym_10146
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product (s2.mem_toFinset.2 m₀) (Finset.mem_univ a)),
    ⟨⟨u1.1.1.mul x1.1.1, aux_sym_10576.mul u1.1.2 x1.1.2⟩, (aux_sym_10707 zero_le_one).1 ((aux_sym_1545 ((aux_sym_10707 zero_le_one).2 u1.2.1) _).trans ((aux_sym_10707 zero_le_one).2 x1.2.1)),
      (aux_sym_10707 zero_le_one).1 ?_⟩, ?_⟩ <;> rw [Matrix.mul_inv_rev]
  · exact (aux_sym_10648 h_step_45198 _).trans ((aux_sym_10707 zero_le_one).2 x1.2.2)
  · rw [aux_sym_9368, mul_assoc, e, mul_assoc, ← mul_assoc]
    exact of_norm_lem_50 (o aux_sym_10146) ((aux_sym_10648 h1 z).trans (o aux_sym_2634)) (of_norm_lem_21 _ aux_sym_10146) (of_norm_lem_50 (o aux_sym_2634) h1 (of_norm_lem_21 _ aux_sym_2634) (aux_lem_15983 _ _ h2))

theorem aux_sym_4293 : AuxNs539 := aux_decl_950 aux_sym_2755
end aux_sym_6671.aux_sym_2639.PadicMatrixNs2
