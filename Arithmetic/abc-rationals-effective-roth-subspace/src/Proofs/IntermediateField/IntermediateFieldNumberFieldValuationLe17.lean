import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs13
import Proofs.IntermediateField.IntermediateFieldPolySubmoduleMem4
import Proofs.IntermediateField.IntermediateFieldFinsuppEq2
import Proofs.IntermediateField.IntermediateFieldValuationDerivation61

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

private theorem exp_le_lem_127 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] [aux_sym_6463.V.aux_sym_6047 aux_sym_4014 Ω] {t : Ω}
    (ht : Transcendental aux_sym_4014 t) (v : aux_sym_6463.V.aux_sym_360 aux_sym_4014 Ω) (aux_sym_6589 : 0 ≤ v.aux_sym_61 t) :
    ∃ T : Ω, v.1 T = exp (-1) ∧ ∀ P : aux_sym_6463.V.aux_sym_360 aux_sym_4014 Ω, 0 ≤ P.aux_sym_61 t → 0 ≤ P.aux_sym_61 T := by
  classical
  set E : aux_sym_6463.V.aux_sym_4569 aux_sym_4014 Ω := (2 * aux_sym_6463.V.aux_sym_2928 aux_sym_4014 Ω + 1) • (aux_sym_6463.V.aux_sym_3308 aux_sym_4014 t)⁻ with h_step_50942
  have h_step_4308 : ∀ P : aux_sym_6463.V.aux_sym_360 aux_sym_4014 Ω, 0 ≤ P.aux_sym_61 t → E P = 0 := fun P hP => by
    have h1 : (aux_sym_6463.V.aux_sym_3308 aux_sym_4014 t)⁻ P = (aux_sym_6463.V.aux_sym_3308 aux_sym_4014 t P)⁻ := rfl
    rw [h_step_50942, Finsupp.smul_apply, h1, aux_sym_6463.V.aux_eq_lem_1001, negPart_eq_zero.2 hP, smul_zero]
  have hE : 2 * (aux_sym_6463.V.aux_sym_2928 aux_sym_4014 Ω : ℤ) + 1 ≤ E.degree := by
    have h1 := aux_sym_6463.V.finrank_eq_lem_58 (k := aux_sym_4014) ht
    have : FiniteDimensional aux_sym_4014⟮t⟯ Ω := aux_sym_6463.V.aux_lem_9664 ht
    have h2 : 0 < finrank aux_sym_4014⟮t⟯ Ω := finrank_pos
    rw [h_step_50942, map_nsmul, h1, nsmul_eq_mul]
    push_cast
    nlinarith
  have h2 := aux_sym_4781.AuxNs418.aux_eq_lem_5940 hE v v
  have h3 := (aux_sym_6463.V.aux_le_lem_4985 E v).2
  have hnle : ¬ aux_sym_6463.V.aux_sym_2217 (E - aux_sym_6463.V.aux_sym_283 v) ≤ aux_sym_6463.V.aux_sym_2217 (E - aux_sym_6463.V.aux_sym_283 v - aux_sym_6463.V.aux_sym_283 v) := fun h => by
    have := Submodule.finrank_mono h
    simp only [aux_sym_6463.V.aux_sym_284] at h2 h3
    omega
  obtain ⟨T, hT, hT'⟩ := SetLike.not_le_iff_exists.1 hnle
  refine ⟨T, ?_, fun P hP => ?_⟩
  · rw [aux_sym_6463.V.exp_eq_lem_103 hT hT', Finsupp.sub_apply, h_step_4308 v aux_sym_6589, Finsupp.single_eq_same]
    rfl
  · have h_step_42701 : T ∈ aux_sym_6463.V.aux_sym_2217 E :=
      aux_sym_6463.V.aux_le_lem_9854 (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hT
    have := aux_sym_6463.V.exp_iff_lem_10.1 h_step_42701 P
    rw [h_step_4308 P hP, WithZero.exp_zero] at this
    exact (aux_sym_6463.V.aux_sym_360.aux_lem_29087 P T).2 this

theorem aux_sym_5772 : AuxNs6724 := by
  intro K _ _ δ Λ M i Ω _ _ aux_sym_3836 y v b e hgen aux_sym_3171 aux_sym_5187
  classical
  have : aux_sym_6463.V.aux_sym_6047 aux_sym_4014 Ω := ⟨⟨aux_sym_3836.t, aux_sym_3836.transcendental, aux_sym_3836.finite⟩⟩
  have : FiniteDimensional aux_sym_4014⟮aux_sym_3836.t⟯ Ω := aux_sym_3836.finite
  have ht : aux_sym_4781.AuxNs418.auxDef_12956 aux_sym_4014 aux_sym_3836.t := ⟨aux_sym_3836.transcendental, inferInstance⟩
  let w : aux_sym_6463.V.aux_sym_360 aux_sym_4014 Ω := v
  set ψ : 𝓞 K →+* aux_sym_4014 := i.comp (algebraMap (𝓞 K) K) with hψ
  set ev : aux_sym_4014[X][X] →+* Ω := eval₂RingHom (aeval aux_sym_3836.t).toRingHom y with aux_sym_398
  have h_step_36023 : (aeval aux_sym_3836.t).toRingHom.comp (mapRingHom ψ) =
      eval₂RingHom (((algebraMap aux_sym_4014 Ω).comp i).comp (algebraMap (𝓞 K) K)) aux_sym_3836.t := by
    refine RingHom.ext fun q => ?_
    simp [aeval_def, eval₂_map, hψ, RingHom.comp_assoc]
  have aux_sym_1515 : ∀ P, aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) aux_sym_3836.t y P = ev (P.map (mapRingHom ψ)) := by
    intro P
    rw [aux_sym_398, coe_eval₂RingHom, eval₂_map, h_step_36023]
    rfl
  set aux_sym_3824 : aux_sym_4014[X][X] := M.g.map (mapRingHom ψ) with hgk
  set aux_sym_8534 : aux_sym_4014[X][X] := M.B.map (mapRingHom ψ) with h_step_23733
  set h_step_22066 : aux_sym_4014[X] := M.Δ.map ψ with h_step_3960
  set h_step_20497 : Ω := aeval aux_sym_3836.t h_step_22066 with h_step_16715
  have hgm : aux_sym_3824.Monic := M.monic.map _
  have hN : aux_sym_3824.natDegree = M.g.natDegree := M.monic.natDegree_map _
  have hg0 : ev aux_sym_3824 = 0 := by rw [← aux_sym_1515]; exact hgen.1
  have h_step_50026 : ∀ q : aux_sym_4014[X], ev (C q) = aeval aux_sym_3836.t q := fun q => by
    rw [aux_sym_398, coe_eval₂RingHom, eval₂_C]; rfl
  have h_step_21090 : aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) aux_sym_3836.t y (.C M.Δ) = h_step_20497 := by
    rw [aux_sym_1515, Polynomial.map_C, h_step_50026]; rfl
  have h_step_20222 : h_step_20497 = ev aux_sym_8534 * ev (derivative aux_sym_3824) := by
    obtain ⟨Q, hQ⟩ := M.aux_sym_1393
    have := congrArg (fun P => ev (P.map (mapRingHom ψ))) hQ
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, map_sub, map_mul] at this
    rw [← hgk, hg0, zero_mul, ← derivative_map, ← hgk, ← h_step_23733, h_step_50026, sub_eq_zero] at this
    rw [this]
    rfl
  have h_step_20690 : Function.Injective ψ := i.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have h_step_12971 : h_step_22066 ≠ 0 := (Polynomial.map_ne_zero_iff h_step_20690).2 M.ne_zero
  have h_step_6394 : h_step_20497 ≠ 0 := fun h => aux_sym_3836.transcendental ⟨h_step_22066, h_step_12971, h⟩
  have h_step_6147 : IsIntegral (Algebra.adjoin aux_sym_4014 {aux_sym_3836.t}) y := by
    let ρ : aux_sym_4014[X] →+* Algebra.adjoin aux_sym_4014 {aux_sym_3836.t} :=
      (aeval (⟨aux_sym_3836.t, Algebra.self_mem_adjoin_singleton aux_sym_4014 aux_sym_3836.t⟩ :
          Algebra.adjoin aux_sym_4014 {aux_sym_3836.t})).toRingHom
    refine ⟨aux_sym_3824.map ρ, hgm.map ρ, ?_⟩
    have hρ : (algebraMap (Algebra.adjoin aux_sym_4014 {aux_sym_3836.t}) Ω).comp ρ = (aeval aux_sym_3836.t).toRingHom :=
      RingHom.ext fun q => by simp [ρ, aeval_subalgebra_coe]
    rw [eval₂_map, hρ]
    exact hg0
  have hy := (aux_sym_4781.AuxNs418.aux_iff_lem_56 ht y).1 h_step_6147
  have hvt : w.1 aux_sym_3836.t ≤ 1 := by
    have h1 : w.1 (aux_sym_3836.t - algebraMap aux_sym_4014 Ω b) ≤ 1 := by
      rw [show w.1 _ = v.1 _ from rfl, aux_sym_3171.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    simpa using w.1.map_add_le h1 (aux_sym_6463.V.alg_hom_le_lem_19 w b)
  have hvy : w.1 y ≤ 1 := (aux_sym_6463.V.aux_sym_360.aux_lem_29087 w y).1 (hy w ((aux_sym_6463.V.aux_sym_360.aux_lem_29087 w _).2 hvt))
  obtain ⟨T, h_step_52567, h_step_8929⟩ := exp_le_lem_127 aux_sym_3836.transcendental w
      ((aux_sym_6463.V.aux_sym_360.aux_lem_29087 w _).2 hvt)
  let L := aux_sym_4014⟮aux_sym_3836.t⟯
  let aux_sym_4694 : aux_sym_4014[X] →+* L := (aeval (AdjoinSimple.gen aux_sym_4014 aux_sym_3836.t)).toRingHom
  have hcomp : (algebraMap L Ω).comp aux_sym_4694 = (aeval aux_sym_3836.t).toRingHom := RingHom.ext fun q => by
    simp [aux_sym_4694, ← aeval_algebraMap_apply]
  set gt : L[X] := aux_sym_3824.map aux_sym_4694 with hgt
  have h_step_47145 : aeval y gt = 0 := by rw [aeval_def, hgt, eval₂_map, hcomp]; exact hg0
  have hyL : IsIntegral L y := Algebra.IsIntegral.isIntegral y
  have h_step_16375 : L⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective aux_sym_4014
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen.2.1
  have aux_sym_2099 : minpoly L y = gt := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyL) (hgm.map aux_sym_4694)
      (minpoly.dvd L y h_step_47145) ?_).symm
    rw [hgm.natDegree_map, hN, ← hgen.2.2, ← IntermediateField.adjoin.finrank hyL, h_step_16375,
      IntermediateField.finrank_top']
    exact le_rfl
  have hgy : aeval y (derivative (minpoly L y)) = ev (derivative aux_sym_3824) := by
    rw [aux_sym_2099, hgt, derivative_map, aeval_def, eval₂_map, hcomp]
    rfl
  have hE := aux_sym_4781.AuxNs418.poly_aeval_mem_of_intermediate_field_lem_3 ht hy hgen.2.1 T h_step_8929
  rw [hgy] at hE
  have hrep : ∀ f ∈ Algebra.adjoin aux_sym_4014 {aux_sym_3836.t, y}, ∃ F : aux_sym_4014[X][X], ev F = f := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨Polynomial.C X, by rw [h_step_50026, aeval_X]⟩
      · exact ⟨X, by rw [aux_sym_398, coe_eval₂RingHom, eval₂_X]⟩
    | algebraMap r => exact ⟨Polynomial.C (Polynomial.C r), by rw [h_step_50026, aeval_C]⟩
    | add a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F + G, map_add _ _ _⟩
    | mul a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F * G, map_mul _ _ _⟩
  obtain ⟨aux_sym_849, hF0⟩ := hrep _ hE
  have hP : h_step_20497 * T = ev (aux_sym_8534 * aux_sym_849) := by rw [map_mul, hF0, h_step_20222]; ring
  have h_step_10518 : ∀ F : aux_sym_4014[X][X], w.1 (ev F) ≤ 1 := fun F => by
    rw [aux_sym_398, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (aux_sym_6463.V.aeval_le_of_poly_lem_7 w hvt _) (pow_le_one' hvy _)
  have hmem : ∀ F : aux_sym_4014[X][X], ev F ∈ Algebra.adjoin aux_sym_4014 {aux_sym_3836.t, y} := fun F => by
    rw [aux_sym_398, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
    · exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton aux_sym_4014 aux_sym_3836.t)
    · exact Algebra.subset_adjoin (by simp)
  have h_step_26621 : w.aux_sym_61 (aux_sym_3836.t - algebraMap aux_sym_4014 Ω b) = e := by
    rw [aux_sym_6463.V.eq_of_exp_lem_5 (n := -(e : ℤ)) aux_sym_3171.2, neg_neg]
  have h_step_10413 : w.aux_sym_61 T = 1 := by rw [aux_sym_6463.V.eq_of_exp_lem_5 h_step_52567, neg_neg]
  have aux_sym_4786 : T ≠ 0 := fun h => by simp [h, aux_sym_6463.V.aux_sym_360.aux_sym_61] at h_step_10413
  have h_step_27241 : h_step_22066.eval b = 0 := by
    by_contra aux_sym_989
    set aux_sym_1382 := aux_sym_4781.AuxNs418.aux_sym_1376 aux_sym_4014 w.u with hDz
    have h_step_16249 : w.1 h_step_20497 = 1 := by
      have h_step_31253 := modByMonic_add_div h_step_22066 (X - Polynomial.C b)
      rw [modByMonic_X_sub_C_eq_C_eval] at h_step_31253
      have hsplit : h_step_20497 = algebraMap aux_sym_4014 Ω (h_step_22066.eval b) +
          (aux_sym_3836.t - algebraMap aux_sym_4014 Ω b) * aeval aux_sym_3836.t (h_step_22066 /ₘ (X - Polynomial.C b)) := by
        conv_lhs => rw [h_step_16715, ← h_step_31253]
        simp
      have h1 : w.1 (algebraMap aux_sym_4014 Ω (h_step_22066.eval b)) = 1 := w.2.2 _ aux_sym_989
      rw [hsplit, Valuation.map_add_eq_of_lt_left, h1]
      rw [h1, map_mul, show w.1 _ = v.1 _ from rfl, aux_sym_3171.2]
      refine (mul_le_of_le_one_right' (aux_sym_6463.V.aeval_le_of_poly_lem_7 w hvt _)).trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have h_step_21322 : w.1 (aux_sym_1382 aux_sym_3836.t) < 1 := by
      have h0 : aux_sym_3836.t - algebraMap aux_sym_4014 Ω b ≠ 0 := fun h => by
        have := aux_sym_3171.2
        rw [h, map_zero] at this
        exact WithZero.exp_ne_zero this.symm
      have := aux_sym_4781.AuxNs418.exp_le_lem_306 w h0
      rw [map_sub, Derivation.map_algebraMap, sub_zero, h_step_26621] at this
      refine this.trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have h_step_12366 : ∀ q : aux_sym_4014[X], w.1 (aux_sym_1382 (aeval aux_sym_3836.t q)) < 1 := fun q => by
      rw [Derivation.map_aeval, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left' (aux_sym_6463.V.aeval_le_of_poly_lem_7 w hvt _)).trans_lt h_step_21322
    have h_step_12033 : w.1 (aux_sym_1382 y) < 1 := by
      have hd := aux_sym_4781.AuxNs418.poly_finset_mem_of_derivation_lem aux_sym_1382 gt y
      rw [h_step_47145, map_zero, zero_sub, ← aux_sym_2099, hgy, aux_sym_2099] at hd
      have hsum : w.1 (ev (derivative aux_sym_3824) * aux_sym_1382 y) < 1 := by
        rw [← Valuation.map_neg, hd]
        refine w.1.map_sum_lt one_ne_zero fun j _ => ?_
        have hc : ((gt.coeff j : L) : Ω) = aeval aux_sym_3836.t (aux_sym_3824.coeff j) := by
          rw [hgt, coeff_map]
          exact congrArg (fun f => f (aux_sym_3824.coeff j)) hcomp
        rw [hc, map_mul, map_pow]
        exact (mul_le_of_le_one_left' (pow_le_one' hvy _)).trans_lt (h_step_12366 _)
      have : w.1 (h_step_20497 * aux_sym_1382 y) < 1 := by
        rw [h_step_20222, mul_assoc, map_mul]
        exact (mul_le_of_le_one_left' (h_step_10518 _)).trans_lt hsum
      rwa [map_mul, h_step_16249, one_mul] at this
    let S : Subalgebra aux_sym_4014 Ω :=
      { carrier := {f | w.1 f ≤ 1 ∧ w.1 (aux_sym_1382 f) < 1}
        mul_mem' := fun {a c} ha hc => by
          refine ⟨by rw [map_mul]; exact mul_le_one' ha.1 hc.1, ?_⟩
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          refine w.1.map_add_lt ?_ ?_
          · rw [map_mul]; exact (mul_le_of_le_one_left' ha.1).trans_lt hc.2
          · rw [map_mul]; exact (mul_le_of_le_one_left' hc.1).trans_lt ha.2
        add_mem' := fun {a c} ha hc =>
          ⟨w.1.map_add_le ha.1 hc.1, by rw [map_add]; exact w.1.map_add_lt ha.2 hc.2⟩
        algebraMap_mem' := fun r =>
          ⟨aux_sym_6463.V.alg_hom_le_lem_19 w r, by rw [Derivation.map_algebraMap, map_zero]; exact zero_lt_one⟩ }
    have h_step_109 : Algebra.adjoin aux_sym_4014 {aux_sym_3836.t, y} ≤ S := Algebra.adjoin_le (by
      rintro f (rfl | rfl)
      · exact ⟨hvt, h_step_21322⟩
      · exact ⟨hvy, h_step_12033⟩)
    have h_step_32314 := h_step_109 (hmem (aux_sym_8534 * aux_sym_849))
    have h_step_40335 : h_step_20497 ∈ S := by rw [h_step_16715, ← h_step_50026]; exact h_step_109 (hmem _)
    rw [← hP] at h_step_32314
    have h_step_24382 : w.1 (aux_sym_1382 T) = 1 := by
      obtain ⟨h1, h2⟩ := aux_sym_4781.AuxNs418.aux_ne_zero_lem_743 w aux_sym_4786
          (by rw [h_step_10413, Int.cast_one]; exact one_ne_zero)
      rw [aux_sym_6463.V.aux_sym_360.aux_eq_lem_12141 w h1, h2, h_step_10413, sub_self, neg_zero, WithZero.exp_zero]
    have hlt : w.1 (T * aux_sym_1382 h_step_20497) < w.1 (h_step_20497 * aux_sym_1382 T) := by
      rw [map_mul, map_mul, h_step_16249, h_step_24382, one_mul]
      have aux_sym_9572 : w.1 T ≤ 1 := by rw [h_step_52567, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      exact (mul_le_of_le_one_left' aux_sym_9572).trans_lt h_step_40335.2
    have := h_step_32314.2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, w.1.map_add_eq_of_lt_left hlt, map_mul,
      h_step_16249, h_step_24382, one_mul] at this
    exact lt_irrefl _ this
  refine ⟨?_, ?_⟩
  · rw [aux_sym_42, eval₂_C, coe_eval₂RingHom, ← eval_map]
    exact h_step_27241
  set W : aux_sym_4014[X] := h_step_22066 * (X - Polynomial.C b) with hW
  have h_step_30850 : W ≠ 0 := mul_ne_zero h_step_12971 (X_sub_C_ne_zero b)
  have h_step_16 : W.natDegree ≤ 2 * δ ^ 3 + 1 := by
    rw [hW, natDegree_mul h_step_12971 (X_sub_C_ne_zero b), natDegree_X_sub_C]
    have h1 : h_step_22066.natDegree ≤ M.Δ.natDegree := natDegree_map_le
    have h2 := (M.sized.2.2.1.2 0).1
    rw [coeff_C_zero] at h2
    omega
  have h_step_25290 : aeval aux_sym_3836.t W = h_step_20497 * (aux_sym_3836.t - algebraMap aux_sym_4014 Ω b) := by simp [hW, h_step_16715]
  set R := (aux_sym_8534 * aux_sym_849) %ₘ aux_sym_3824 with hR
  have h_step_30009 : aux_sym_3824 ≠ 1 := fun h => by
    rw [h, map_one] at hg0
    exact one_ne_zero hg0
  have h_step_51560 : R.natDegree < aux_sym_3824.natDegree := natDegree_modByMonic_lt _ hgm h_step_30009
  have h_step_36172 : ev (aux_sym_8534 * aux_sym_849) = ev R := by
    conv_lhs => rw [← modByMonic_add_div (aux_sym_8534 * aux_sym_849) aux_sym_3824]
    rw [map_add, map_mul, hg0, zero_mul, add_zero]
  set s : Ω := ∑ j ∈ Finset.range aux_sym_3824.natDegree, aeval aux_sym_3836.t (R.coeff j % W) * y ^ j with hs
  set h : Ω := ∑ j ∈ Finset.range aux_sym_3824.natDegree, aeval aux_sym_3836.t (R.coeff j / W) * y ^ j with hh
  have hsplit : ev R = s + aeval aux_sym_3836.t W * h := by
    rw [aux_sym_398, coe_eval₂RingHom, eval₂_eq_sum_range' _ h_step_51560, hs, hh, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← EuclideanDomain.mod_add_div (R.coeff j) W]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul]
    ring
  have h_step_35226 : s / h_step_20497 = T + -((aux_sym_3836.t - algebraMap aux_sym_4014 Ω b) * h) := by
    have h1 : h_step_20497 * T = s + h_step_20497 * (aux_sym_3836.t - algebraMap aux_sym_4014 Ω b) * h := by rw [hP, h_step_36172, hsplit, h_step_25290]
    rw [div_eq_iff h_step_6394]
    linear_combination (-1 : Ω) * h1
  have h_step_41484 : w.1 h ≤ 1 := by
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (aux_sym_6463.V.aeval_le_of_poly_lem_7 w hvt _) (pow_le_one' hvy _)
  have aux_sym_4750 : w.1 (s / h_step_20497) = exp (-1) := by
    rw [h_step_35226, w.1.map_add_eq_of_lt_left, h_step_52567]
    rw [Valuation.map_neg, map_mul, show w.1 (aux_sym_3836.t - _) = v.1 _ from rfl, aux_sym_3171.2, h_step_52567]
    refine (mul_le_of_le_one_right' h_step_41484).trans_lt ?_
    rw [WithZero.exp_lt_exp]
    omega
  have h_step_48857 : s ∈ Submodule.span aux_sym_4014
      (Set.range fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => aux_sym_3836.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have h_step_47704 : j < δ := (Finset.mem_range.1 hj).trans_le (hN ▸ M.degree)
    have aux_sym_8921 : (R.coeff j % W).natDegree < 2 * δ ^ 3 + 1 := by
      by_cases h0 : R.coeff j % W = 0
      · rw [h0, natDegree_zero]; omega
      · exact (natDegree_lt_natDegree h0 (degree_mod_lt _ h_step_30850)).trans_le h_step_16
    rw [aeval_eq_sum_range' aux_sym_8921, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(⟨a, Finset.mem_range.1 ha⟩, ⟨j, h_step_47704⟩), rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun aux_sym_4014).1 h_step_48857
  refine ⟨c, ?_⟩
  rw [hc, h_step_21090]
  exact aux_sym_4750

end aux_sym_4781.AuxNs4211
