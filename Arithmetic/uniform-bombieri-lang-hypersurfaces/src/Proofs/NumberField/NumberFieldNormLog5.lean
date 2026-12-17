import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly72

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_4157 NumberField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938 aux_sym_5167.AuxNs890.aux_sym_7242

theorem aux_lem_11517 : auxDef_1017 := by
  intro present aux_sym_7738 G G' hL aux_sym_8186 values pair regular s n m X b E _ _ z w hs hm hz
  have hG := hL.1
  obtain ⟨r, x, T, h₀, hx, top, hT, aux_sym_9871⟩ := present.aux_decl_143 X hs
  have h₁ : s ≤ G^[2] s := hG.aux_sym_582 2 s
  have h₂ : 2 * s + 2 ≤ G^[2] s := aux_le_lem_7517 hG s
  have h₃ : G (G^[2] s) ≤ G' s := hL.le (hG.aux_le_lem_6 le_rfl) (by norm_num)
  obtain ⟨hP, hD⟩ := aux_sym_6047.aux_lem_20244 h₀ hx top hT (s := G^[2] s) ⟨aux_sym_9871.1.trans h₂, fun b => aux_sym_10705 h₂ (aux_sym_9871.2 b)⟩
  have gen : AuxNs1934.auxDef_12161 (G (G^[2] s)) (x ∘ T) (⟨z.A, z.φ⟩ : AuxStruct13 X.K E) := fun f hf =>
    hz f (aux_sym_10705 h₃ (hT ▸ hf))
  have val := (values (G^[2] s) n X E z (hs.2.1.trans h₁) fun f hf => hz f (aux_sym_10705 h₃ hf)).2.1 b
  have inv : aux_sym_9536 s X.τ b → aux_sym_9536 (G^[2] s) (x ∘ T) b⁻¹ := fun hb => hT ▸ aux_sym_10705
    (hG.up (i := 1) le_rfl (by norm_num)) (aux_sym_8186.1 ⟨X.K, Fin n, X.τ, X.basis.1⟩ s b b hb hb).2.2.2.1
  have le : ∀ (O : ValuationSubring X.K) u, b ≠ 0 → X.Le O m b u → 1 ≤ O.valuation (b⁻¹ * auxDef_13294 X.D u ^ m) :=
    fun O u hb h => by
      rwa [← div_eq_inv_mul, map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb))]
  obtain ⟨norm, bound, -⟩ := aux_sym_7738 E
  have mono : Real.log (w.bound (aux_decl_18 (G (G^[2] s)))) ≤ Real.log (w.bound (aux_decl_18 (G' s))) := by
    obtain ⟨c, hc⟩ : aux_decl_18 (G (G^[2] s)) ∣ aux_decl_18 (G' s) := PNat.dvd_iff.2 (Nat.factorial_dvd_factorial h₃)
    have a := (bound w (aux_decl_18 (G (G^[2] s))) c).1
    rw [hc, (bound w _ c).2.1]
    exact Real.log_le_log (zero_lt_one.trans_le a) (le_mul_of_one_le_right (zero_le_one.trans a) (bound w c c).1)
  refine ⟨fun ⟨hb, hsize, k, t, ht, hw, aux_sym_5417⟩ => ?_, fun ⟨hb, hsize, k, t, ht, hw, hreg⟩ => ?_⟩ <;>
    obtain ⟨aux_sym_6589, hinv⟩ := val hb (aux_sym_10705 h₁ hsize)
  · obtain ⟨u, i, hu, aux_sym_5952, h⟩ := pair _ (X.aux_sym_163 x h₀ hx top) T k 1 m t (fun _ => b⁻¹) hP hD (ht.1.trans h₁) (by omega)
      (hm.trans h₁) (fun j => hT ▸ aux_sym_10705 h₁ (ht.2 j)) (fun _ => inv hsize) ⟨0, inv_ne_zero hb⟩
      (fun O hO h_step_44625 => (aux_sym_5417 O hO h_step_44625).imp fun u hu => ⟨0, by rw [aux_sym_6047.aux_eq_lem_4955]; exact le O u hb hu⟩)
      E ⟨z.A, z.φ⟩ w gen fun j => by simpa only [aux_lem_503, aux_lem_23262, aux_lem_611] using (hw j).trans (bound w _ 1).1
    simp only [aux_sym_6047.aux_eq_lem_4955, aux_lem_503, aux_lem_23262, aux_lem_611, aux_eq_lem_13793] at aux_sym_5952 h
    refine ⟨u, ⟨fun l => aux_sym_10705 h₃ (hT ▸ hu l), aux_sym_5952⟩, ?_⟩
    have hpos : 0 < w.norm (z.val b) := (norm w _ 0).2.2.1.lt_of_ne' (mt (norm w _ 0).2.2.2.1.1 aux_sym_6589)
    rw [hinv, (norm w _ 0).2.1, mul_left_comm, ← div_eq_inv_mul, one_le_div hpos] at h
    have aux_sym_8036 := (hpos.trans_le h).ne'
    have hl := Real.log_le_log hpos h
    rw [Real.log_mul (left_ne_zero_of_mul aux_sym_8036) (right_ne_zero_of_mul aux_sym_8036), Real.log_pow] at hl
    have hc : w.normDef_23 (z.val ∘ u) ≤ w.aux_sym_4393 := by
      unfold aux_sym_9762.normDef_23
      split_ifs
      exacts [le_rfl, (bound w 1 1).2.2.1]
    have := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    unfold aux_sym_6047.normLogDef
    linarith
  · obtain ⟨u, hu, h⟩ := regular _ (X.aux_sym_163 x h₀ hx top) T m k t b⁻¹ ⟨hP, hD, ht.1.trans h₁, hm.trans h₁,
      fun j => hT ▸ aux_sym_10705 h₁ (ht.2 j), inv hsize, inv_ne_zero hb, fun O hO h_step_44625 => (hreg O hO h_step_44625).imp
        fun u hu => ⟨hu.1, by rw [aux_sym_6047.aux_eq_lem_4955]; exact le O u hb hu.2⟩⟩ E ⟨z.A, z.φ⟩ w gen
      fun j => by simpa only [aux_lem_503, aux_lem_611] using hw j
    refine ⟨u, ⟨fun l => aux_sym_10705 h₃ (hT ▸ hu.1 l), aux_sym_6047.aux_eq_lem_4955 h₀ hx top u ▸ hu.2⟩, ?_⟩
    have hτ : ∀ l, x (T l) = X.τ l := congrFun hT
    simp only [aux_sym_6047.aux_eq_lem_4955, aux_lem_503, aux_lem_23262, aux_eq_lem_4935, aux_lem_611, aux_eq_lem_13793, hτ] at h
    rw [hinv, (norm w _ 0).2.1, Real.log_inv, neg_neg, inv_inv] at h
    have hp : 0 ≤ X.aux_sym_889 z w m b := add_nonneg Real.posLog_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg))
    exact h.trans (add_le_add (add_le_add le_rfl mono)
      (div_le_div_of_nonneg_left hp (by positivity) (by exact_mod_cast Nat.succ_le_succ h₁)))

end aux_sym_5167.aux_sym_7962.Cone
