import Proofs.NumberField.NumberFieldPolyIdeal2
import Proofs.NumberField.NumberFieldPlaceMvpolyLe21
import Proofs.NumberField.NumberFieldMvpolyPolyEq15
import Proofs.NumberField.NumberFieldPlacePolyLe23
import Proofs.NumberField.NumberFieldPolyFinrankLe25

noncomputable section
namespace aux_sym_5167.AuxNs4750.AuxNs3829
open NumberField Polynomial aux_sym_5167.AuxNs4750.AuxNs400 aux_sym_5167.AuxNs4750.AuxNs3829.AuxNs400
open aux_sym_349 (aux_sym_2211)
open aux_sym_10058 (aux_sym_7889)

theorem exp_le_of_number_field_finrank_lem_2 {F : Type} [Field F] [NumberField F] {j : ℕ}
    (hj : j ≤ Module.finrank ℚ F) : 2 * ((j : ℝ) + 1) ≤ Real.exp (2 * aux_sym_7889 F) := by
  have aux_sym_1538 : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_35353 : (j : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast hj
  have aux_sym_5417 := Real.log_nonneg aux_sym_1538
  have hr := aux_sym_10058.aux_le_lem_9731 F
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have aux_sym_5187 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  calc 2 * ((j : ℝ) + 1) ≤ 4 * Module.finrank ℚ F := by linarith
    _ ≤ Real.exp 2 * Real.exp (Real.log (Module.finrank ℚ F)) := by
        rw [Real.exp_log (by linarith)]
        exact mul_le_mul_of_nonneg_right aux_sym_5187 (by linarith)
    _ = Real.exp (2 + Real.log (Module.finrank ℚ F)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 * aux_sym_7889 F) := by
        refine Real.exp_le_exp.2 ?_
        unfold aux_sym_7889
        linarith

theorem aux_lem_27946 : AuxNs400 := by
  intro a N l F _ _ G s t hD hirr hat
  classical
  have aux_sym_8921 := hD.shape.deg
  have hN2 := hD.N2
  have aux_sym_4153 := hD.a1
  have hN1 : 1 ≤ N := by omega
  have hD1 : AuxStruct29 a N 0 (aux_sym_4519 (l : F) G) := of_poly_lem_74 hD
  have aux_sym_3487 : D.aux_sym_7609 (aux_sym_4519 (l : F) G) t (s + l * t) = 0 := by rw [eq_of_poly_lem_202]; exact hat
  have h_step_49329 := of_poly_ring_hom_lem_3 (algebraMap F (AlgebraicClosure F)) hirr (l : F)
  obtain ⟨j, h_step_4516, -, hw⟩ := aux_sym_5167.D.AuxNs3742.aux_lem_3381 t (1 : F[X]) one_ne_zero
  have h_step_53974 : j ≤ Module.finrank ℚ F := by simpa using h_step_4516
  obtain ⟨m, y, hm0, hlm, hy⟩ := aux_sym_10058.aux_lem_27738 F ((_ : ℕ) × ℕ)
    (G.support.sigma fun i => (G.coeff i).support) (fun p => (G.coeff p.1).coeff p.2)
  have hsum : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support), aux_sym_4157.ht ((G.coeff p.1).coeff p.2) =
      auxDef_168 G := by
    rw [Finset.sum_sigma]
    rfl
  rw [hsum] at hlm hy
  have hfe := aux_sym_10058.aux_le_lem_6563 (F := F)
  have h_step_22461 : ∀ f : F[X], 0 ≤ aux_sym_5167.D.auxDef_24 f := fun f => Finset.sum_nonneg fun _ _ => aux_sym_5167.D.AuxNs6858.aux_le_lem_1098 _
  have h_step_17113 : 0 ≤ auxDef_168 G := Finset.sum_nonneg fun i _ => h_step_22461 _
  set aux_sym_9577 : ℝ := auxDef_168 G + 2 * aux_sym_7889 F with h_step_864
  have hB0 : 0 ≤ aux_sym_9577 := by rw [h_step_864]; linarith
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  set S := (algebraMap (𝓞 F) F).range with hS
  set c : F := (m : F) with h_step_47321
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  have hc : c ≠ 0 := fun h => hm0 (hinj (by rw [map_zero]; exact h))
  have h_step_19773 : c ∈ S := ⟨m, rfl⟩
  have h_step_15177 : house c ≤ Real.exp aux_sym_9577 := (aux_sym_5167.D.AuxNs6790.exp_le_lem_274 m).trans (Real.exp_le_exp.2 hlm)
  have h_step_32086 : ∀ i k, c * (G.coeff i).coeff k ∈ S ∧ house (c * (G.coeff i).coeff k) ≤ Real.exp aux_sym_9577 := by
    intro i k
    by_cases hmem : (⟨i, k⟩ : (_ : ℕ) × ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · obtain ⟨hy1, hy2⟩ := hy _ hmem
      have h_step_20705 : (y ⟨i, k⟩ : F) = c * (G.coeff i).coeff k := hy1
      rw [← h_step_20705]
      exact ⟨⟨y _, rfl⟩, (aux_sym_5167.D.AuxNs6790.exp_le_lem_274 _).trans (Real.exp_le_exp.2 hy2)⟩
    · have hz : (G.coeff i).coeff k = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, not_and_or, not_not] at hmem
        rcases hmem with h | h
        · rw [h, coeff_zero]
        · exact h
      rw [hz, mul_zero, h0]
      exact ⟨S.zero_mem, (Real.exp_pos _).le⟩
  have h_step_33541 : (C (C c) * G).natDegree ≤ N := (natDegree_C_mul_le _ _).trans aux_sym_8921.le
  have h_step_17991 : ∀ i k, c * ((aux_sym_4519 (l : F) G).coeff i).coeff k ∈ S ∧
      house (c * ((aux_sym_4519 (l : F) G).coeff i).coeff k) ≤ (N + 1) * ((2 * (l + 1)) ^ N * Real.exp aux_sym_9577) := by
    intro i k
    have h := coeff_le_of_poly_lem_28 (l := l) S h_step_33541 (Real.exp_pos aux_sym_9577).le
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (h_step_32086 i k).1)
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (h_step_32086 i k).2) i k
    rwa [aux_lem_30641, aux_eq_lem_11518, coeff_C_mul, coeff_C_mul] at h
  set aux_sym_10825 := aux_sym_4519 (l : F) G with aux_sym_4939
  have h_step_40436 := hD1.shape.deg
  have h_step_20147 := hD1.shape.monic
  set r : F := -(j : F) with hr
  set aux_sym_7260 : F[X][X] := (aux_sym_10825.map (shift r)).scaleRoots (C c) with hGf
  have hDf : AuxStruct29 a N 0 aux_sym_7260 := of_poly_lem_68 (of_poly_lem_264 hD1 r) hc
  have h_step_36023 : ∀ i k, (aux_sym_7260.coeff i).coeff k = (taylor r (aux_sym_10825.coeff i)).coeff k * c ^ (N - i) := by
    intro i k
    rw [hGf, coeff_scaleRoots, coeff_map, natDegree_map_eq_of_injective (aux_injective_lem_318 r), h_step_40436, ← C_pow,
      coeff_mul_C, aux_lem_30880]
  have hfac : ∀ i k, i < N → (aux_sym_7260.coeff i).coeff k = (taylor r (C c * aux_sym_10825.coeff i)).coeff k * c ^ (N - i - 1) := by
    intro i k hi
    have hp : c ^ (N - i) = c * c ^ (N - i - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h_step_36023, taylor_mul, taylor_C, coeff_C_mul, hp]
    ring
  have hrS : r ∈ S := S.neg_mem (natCast_mem S j)
  have hint' : ∀ i k, (aux_sym_7260.coeff i).coeff k ∈ S := by
    intro i k
    rcases lt_trichotomy i N with hi | hi | hi
    · rw [hfac i k hi]
      refine S.mul_mem (coeff_mem_of_poly_subring_lem_3 S hrS (fun n => ?_) k) (S.pow_mem h_step_19773 _)
      rw [coeff_C_mul]
      exact (h_step_17991 i n).1
    · have h1 : aux_sym_10825.coeff i = 1 := by rw [hi, ← h_step_40436]; exact h_step_20147.coeff_natDegree
      rw [h_step_36023, h1, taylor_one, hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · rw [h_step_36023, coeff_eq_zero_of_natDegree_lt (p := aux_sym_10825) (n := i) (by omega), map_zero, coeff_zero, zero_mul]
      exact S.zero_mem
  set aux_sym_10729 : ℝ := (N + 1) * ((2 * (l + 1)) ^ N * Real.exp aux_sym_9577) with hB1
  have h_step_4481 : 0 ≤ aux_sym_10729 := by positivity
  have h_step_6378 : ∀ i k, i < N → house ((aux_sym_7260.coeff i).coeff k) ≤
      ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * aux_sym_10729) * Real.exp aux_sym_9577 ^ (N - 1) := by
    intro i k hi
    rw [hfac i k hi]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · refine coeff_le_of_number_field_poly_lem_5 ?_ h_step_4481 (fun n => ?_) j k
      · exact (natDegree_C_mul_le _ _).trans ((hD1.shape.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      · rw [coeff_C_mul]
        exact (h_step_17991 i n).2
    · refine (house_pow _ _).le.trans ((pow_le_pow_left₀ (house_nonneg _) h_step_15177 _).trans ?_)
      exact pow_le_pow_right₀ (Real.one_le_exp hB0) (by omega)
  set X : ℝ := auxDef_168 G + Real.log (l + 1) + aux_sym_7889 F with hX
  have h_step_28299 : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have hbase : aux_sym_363 a N 1 = 30 * a * N ^ 2 * 1 := by unfold aux_sym_363; push_cast; ring
  have h_step_19706 : (1 : ℝ) ≤ a := by exact_mod_cast aux_sym_4153
  have h_step_42370 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hPR : (0 : ℝ) ≤ a * N := by positivity
  have h_step_208 : (N : ℝ) ≤ a * N := by nlinarith
  have h_step_30001 : 9 * ((a : ℝ) * N) ≤ aux_sym_363 a N 1 ^ 3 := by
    have hb1 : 9 * ((a : ℝ) * N) ≤ aux_sym_363 a N 1 := by rw [hbase]; nlinarith
    have h_step_37422 : (1 : ℝ) ≤ aux_sym_363 a N 1 := by linarith
    exact hb1.trans (le_self_pow₀ h_step_37422 (by norm_num))
  set E : ℝ := a * N + a * N * (2 * aux_sym_7889 F) + N + N * (1 + Real.log (l + 1)) + N * aux_sym_9577 with hE
  have h_step_37732 : E ≤ 9 * ((a : ℝ) * N) * X := by
    have hfX : aux_sym_7889 F ≤ X := by rw [hX]; linarith
    have h_step_43164 : Real.log ((l : ℝ) + 1) ≤ X := by rw [hX]; linarith
    have h_step_34477 : auxDef_168 G ≤ X := by rw [hX]; linarith
    have aux_sym_5336 : (a : ℝ) * N * 1 ≤ a * N * X := mul_le_mul_of_nonneg_left hX1 hPR
    have aux_sym_5555 : (a : ℝ) * N * aux_sym_7889 F ≤ a * N * X := mul_le_mul_of_nonneg_left hfX hPR
    have aux_sym_3657 : (N : ℝ) * X ≤ a * N * X := mul_le_mul_of_nonneg_right h_step_208 (by linarith)
    have aux_sym_9236 : (N : ℝ) * 1 ≤ N * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
    have aux_sym_4183 : (N : ℝ) * Real.log (l + 1) ≤ N * X := mul_le_mul_of_nonneg_left h_step_43164 (by linarith)
    have aux_sym_7150 : (N : ℝ) * auxDef_168 G ≤ N * X := mul_le_mul_of_nonneg_left h_step_34477 (by linarith)
    have aux_sym_9378 : (N : ℝ) * aux_sym_7889 F ≤ N * X := mul_le_mul_of_nonneg_left hfX (by linarith)
    rw [hE, h_step_864]
    nlinarith
  have aux_sym_8200 : ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * aux_sym_10729) * Real.exp aux_sym_9577 ^ (N - 1) ≤
      Real.exp (aux_sym_363 a N 1 ^ 3 * X) := by
    have e1 : ((a * N : ℕ) : ℝ) + 1 ≤ Real.exp (a * N) := by
      have := Real.add_one_le_exp ((a * N : ℕ) : ℝ)
      push_cast at this ⊢
      exact this
    have e2 : (2 * ((j : ℝ) + 1)) ^ (a * N) ≤ Real.exp (a * N * (2 * aux_sym_7889 F)) := by
      have h := pow_le_pow_left₀ (by positivity) (exp_le_of_number_field_finrank_lem_2 h_step_53974) (a * N)
      rw [← Real.exp_nat_mul] at h
      push_cast at h
      exact h
    have aux_sym_7858 : (N : ℝ) + 1 ≤ Real.exp N := Real.add_one_le_exp _
    have aux_sym_755 : (2 * ((l : ℝ) + 1)) ^ N ≤ Real.exp (N * (1 + Real.log (l + 1))) := by
      have h2 : 2 * ((l : ℝ) + 1) ≤ Real.exp (1 + Real.log (l + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact mul_le_mul_of_nonneg_right he1 (by positivity)
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) h2 N
    have aux_sym_6595 : Real.exp aux_sym_9577 * Real.exp aux_sym_9577 ^ (N - 1) = Real.exp (N * aux_sym_9577) := by
      rw [← pow_succ', Nat.sub_add_cancel hN1, Real.exp_nat_mul]
    calc ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * aux_sym_10729) * Real.exp aux_sym_9577 ^ (N - 1)
        = (((a * N : ℕ) : ℝ) + 1) * (2 * ((j : ℝ) + 1)) ^ (a * N) * ((N : ℝ) + 1) * (2 * ((l : ℝ) + 1)) ^ N *
            (Real.exp aux_sym_9577 * Real.exp aux_sym_9577 ^ (N - 1)) := by
          rw [hB1]
          ring
      _ ≤ Real.exp (a * N) * Real.exp (a * N * (2 * aux_sym_7889 F)) * Real.exp N *
            Real.exp (N * (1 + Real.log (l + 1))) * Real.exp (N * aux_sym_9577) := by
          rw [aux_sym_6595]
          gcongr
      _ = Real.exp E := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (aux_sym_363 a N 1 ^ 3 * X) := by
          refine Real.exp_le_exp.2 (h_step_37732.trans ?_)
          exact mul_le_mul_of_nonneg_right h_step_30001 (by linarith)
  have h_step_40726 : 0 ≤ aux_sym_363 a N 1 ^ 3 * X := by
    have : (0 : ℝ) ≤ aux_sym_363 a N 1 := by rw [hbase]; positivity
    exact mul_nonneg (pow_nonneg this 3) (by linarith)
  have h_step_26588 : ∀ i k, house ((aux_sym_7260.coeff i).coeff k) ≤ Real.exp (aux_sym_363 a N 1 ^ 3 * X) := by
    intro i k
    rcases lt_or_ge i N with hi | hi
    · exact (h_step_6378 i k hi).trans aux_sym_8200
    · have h1 : house ((aux_sym_7260.coeff i).coeff k) ≤ 1 := by
        rw [h_step_36023]
        rcases eq_or_lt_of_le hi with hi | hi
        · have h1 : aux_sym_10825.coeff i = 1 := by rw [← hi, ← h_step_40436]; exact h_step_20147.coeff_natDegree
          rw [h1, taylor_one, ← hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
          split_ifs
          · rw [← Nat.cast_one (R := F), aux_sym_5167.D.aux_eq_lem_12985, Nat.cast_one]
          · rw [h0]
            norm_num
        · rw [coeff_eq_zero_of_natDegree_lt (p := aux_sym_10825) (n := i) (by omega), map_zero, coeff_zero, zero_mul, h0]
          norm_num
      exact h1.trans (Real.one_le_exp h_step_40726)
  have hlift : aux_sym_7260 ∈ lifts (mapRingHom (algebraMap (𝓞 F) F)) := by
    refine (lifts_iff_coeff_lifts aux_sym_7260).2 fun i => ?_
    obtain ⟨q, hq⟩ := (mem_lifts (aux_sym_7260.coeff i)).1 ((lifts_iff_coeff_lifts _).2 fun k => RingHom.mem_range.1 (hint' i k))
    exact ⟨q, hq⟩
  obtain ⟨aux_sym_5294, h_step_28050⟩ := (mem_lifts aux_sym_7260).1 hlift
  have aux_sym_10764 : up aux_sym_5294 = aux_sym_7260 := h_step_28050
  have h_step_36169 : Function.Injective (mapRingHom (algebraMap (𝓞 F) F)) := map_injective _ hinj
  have h_step_19888 : AuxNs38 a N aux_sym_5294 := by
    have hs := hDf.shape
    rw [← h_step_28050] at hs
    refine ⟨monic_of_injective h_step_36169 hs.monic, ?_, fun i => ?_⟩
    · rw [← natDegree_map_eq_of_injective h_step_36169 aux_sym_5294]
      exact hs.deg
    · have h := hs.wt i
      rw [coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective hinj] at h
      exact h
  set ι := algebraMap F (AlgebraicClosure F) with hι
  have hcomm : (mapRingHom ι).comp (shift r) = (shift (ι r)).comp (mapRingHom ι) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, coe_mapRingHom, aux_lem_30880, map_taylor]
  have aux_sym_5060 : aux_sym_7260.map (mapRingHom ι) = ((aux_sym_10825.map (mapRingHom ι)).map (shift (ι r))).scaleRoots (C (ι c)) := by
    have hlc : (mapRingHom ι) (aux_sym_10825.map (shift r)).leadingCoeff ≠ 0 := by
      rw [(h_step_20147.map (shift r)).leadingCoeff, map_one]
      exact one_ne_zero
    rw [hGf, map_scaleRoots _ _ _ hlc, Polynomial.map_map, hcomm, ← Polynomial.map_map, coe_mapRingHom, map_C]
  have h_step_46238 : Irreducible (aux_sym_7260.map (mapRingHom ι)) := by
    rw [aux_sym_5060]
    exact of_poly_lem_197 (of_poly_lem_23 h_step_49329 _)
      (Polynomial.isUnit_C.2 (Ne.isUnit ((map_ne_zero ι).2 hc)))
  have aux_sym_2202 : D.aux_sym_7609 aux_sym_7260 (t + j) (c * (s + l * t)) = 0 := by
    have h_step_55888 : shift r (C (s + l * t)) = C (s + l * t) := taylor_C r _
    have h_step_41739 : (aux_sym_10825.eval (C (s + l * t))).eval t = 0 := aux_sym_3487
    show (aux_sym_7260.eval (C (c * (s + l * t)))).eval (t + j) = 0
    rw [hGf, C_mul, scaleRoots_eval_mul, eval_map, ← h_step_55888, eval₂_at_apply, eval_mul, aux_lem_30880, taylor_eval, hr,
      add_neg_cancel_right, h_step_41739, mul_zero]
  refine ⟨aux_sym_5294, j, c * (s + l * t), h_step_19888, aux_sym_10764 ▸ hDf, aux_sym_10764 ▸ h_step_46238, fun i k => ?_, aux_sym_10764 ▸ aux_sym_2202, h_step_53974, fun φ => ?_⟩
  · have aux_sym_6589 : (((aux_sym_5294.coeff i).coeff k : 𝓞 F) : F) = (aux_sym_7260.coeff i).coeff k := by
      rw [← aux_sym_10764]
      simp only [up, coeff_map, coe_mapRingHom]
    refine aux_sym_5167.D.AuxNs6790.aux_le_lem_2355 _ h_step_40726 ?_
    rw [aux_sym_6589]
    exact h_step_26588 i k
  · have h := hw (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h

end aux_sym_5167.AuxNs4750.AuxNs3829
