module
public import Proofs.NumberField.NumberFieldDerivationAlgHom
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs1800
open NumberField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open Fintype (card)

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, aux_sym_398⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, aux_sym_398⟩

private theorem aux_lem_32273 {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : AuxStruct13 K F} {e e' : ℕ}
    (h : e ≤ e') (hz : auxDef_12161 e' y z) : auxDef_12161 e y z := fun f hf => hz f (aux_sym_10705 h hf)

private theorem aux_sym_6400 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [AuxStruct13.val, hx]

private theorem aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem _)]; exact map_zero z.φ

private theorem aux_ne_zero_lem_794 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x : K}
    (h : z.val x ≠ 0) : x ≠ 0 := by
  rintro rfl; exact h (aux_sym_290 z)

private theorem aux_sym_63 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, aux_sym_290, inv_zero]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [aux_sym_6400 z hx, aux_sym_6400 z hx', ← map_mul]
    have h1 : (⟨x, hx⟩ * ⟨x⁻¹, hx'⟩ : z.A) = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    rw [h1, map_one]

private theorem aux_eq_lem_15196 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    {M N : ℕ} (hM : w (M.factorial : F) = 1) (hN : 0 < N) (hNM : N ≤ M) : w (N : F) = 1 := by
  have hle : ∀ n : ℕ, w (n : F) ≤ 1 := fun n =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hNM
  have hmul : w (N : F) * w (k : F) = 1 := by rw [← map_mul, ← Nat.cast_mul, ← hk, hM]
  refine le_antisymm (hle N) ?_
  nlinarith [hle k, w.nonneg (k : F), w.nonneg (N : F)]

private theorem aux_le_lem_6386 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) : 0 ≤ aux_decl_754 w n := by
  unfold aux_decl_754; split_ifs <;> positivity

private theorem aux_le_lem_2941 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {m n : ℕ} (h : m ≤ n) :
    aux_decl_754 w m ≤ aux_decl_754 w n := by
  unfold aux_decl_754; split_ifs
  · exact le_rfl
  · exact_mod_cast h

private theorem of_derivation_card_lem_2 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (aux_sym_5952 : AuxNs3001 G^[4]) {E : AuxNs1828}
    {g s : ℕ} {D : Fin s → Derivation ℚ E.K E.K} {τ : Fin s → E.K} (b : Fin s) {f : E.K} (h_step_20004 : card E.τ ≤ g)
    (hs : s ≤ g) (hD : ∀ a i, aux_sym_9536 g E.y (D a (E.y i))) (hτ : ∀ a, aux_sym_9536 (G g) E.y (τ a))
    (hf : aux_sym_9536 (G g) E.y f) :
    aux_sym_9536 (G^[6] g) E.y (derivationDef_7 D τ b f) ∧ aux_sym_9536 (G^[7] g) E.y (derivationDef_7 D τ b f)⁻¹ := by
  have hg : g ≤ G g := (hG.aux_sym_117 g).le
  have h_step_4656 : ∀ u : Fin s → E.K, (∀ a, aux_sym_9536 (G g) E.y (u a)) →
      aux_sym_9536 (G^[5] g) E.y (aux_sym_7846 D u) ∧ aux_sym_9536 (G^[5] g) E.y (aux_sym_7846 D u)⁻¹ := fun u hu =>
    aux_sym_5952 E (G g) s D u (h_step_20004.trans hg) (hs.trans hg) (fun a i => aux_sym_10705 hg (hD a i)) hu
  have aux_sym_10764 : ∀ a, aux_sym_9536 (G g) E.y (Function.update τ b f a) := by
    intro a
    rcases eq_or_ne a b with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact hτ a
  have aux_sym_8197 : G^[6] g = G (G^[5] g) := Function.iterate_succ_apply' G 5 g
  have h_step_33036 : G^[7] g = G (G^[6] g) := Function.iterate_succ_apply' G 6 g
  have hρ : aux_sym_9536 (G^[6] g) E.y (derivationDef_7 D τ b f) := by
    rw [derivationDef_7, div_eq_mul_inv, aux_sym_8197]
    exact (hL.1 E (G^[5] g) _ _ (h_step_4656 _ aux_sym_10764).1 (h_step_4656 τ hτ).2).2.1
  exact ⟨hρ, by rw [h_step_33036]; exact (hL.1 E _ _ _ hρ hρ).2.2.2.1⟩

theorem aux_lem_11001 : auxDef_7464 := by
  intro G hG hL hC h_step_43910 h_step_51366 aux_sym_5952 E g s γ _ c D τ b hc hs hD hτ h_step_41477 F _ _ z w hz hzJ h_step_6270 x h_step_10291 hx
  have hg : g ≤ G g := (hG.aux_sym_117 g).le
  have hA : ∀ {i : ℕ} {f : E.K}, i ≤ 12 → aux_sym_9536 (G^[i] g) E.y f → f ∈ z.A := fun hi hf =>
    hz _ (aux_sym_10705 (hG.aux_sym_3857 hi le_rfl) hf)
  have hsize := fun f (hf : aux_sym_9536 (G g) E.y f) =>
    of_derivation_card_lem_2 hG hL aux_sym_5952 b hc.1 hs hD (fun a => (hτ a).2) hf
  obtain ⟨hρ, h_step_31008⟩ := hsize x (aux_sym_10705 hg hx)
  have h_step_32397 : derivationDef_7 D τ b x ∈ z.A := hA (by norm_num) hρ
  have h_step_9674 : (derivationDef_7 D τ b x)⁻¹ ∈ z.A := hA (by norm_num) h_step_31008
  let S : Set E.K := {f | f ∈ gen c ∧ aux_sym_9536 (G g) E.y f}
  have hS : ∀ f : S, f.1 ∈ gen c ∧ aux_sym_9536 (G g) E.y f.1 := fun f => f.2
  have h_step_6354 := hC E (G g) (hc.1.trans hg)
  have h_step_39743 : S.Finite := h_step_6354.1.subset fun f hf => hf.2
  let _ : Fintype S := h_step_39743.fintype
  have h_step_15706 : card S ≤ G^[2] g := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun f hf => hf.2) h_step_6354.1).trans h_step_6354.2
  have h7 : ∀ {i : ℕ}, i ≤ 7 → G^[i] g ≤ G^[7] g := fun hi => hG.aux_sym_3857 hi le_rfl
  have h_step_20004 : card E.τ ≤ G^[7] g := hc.1.trans (hG.aux_sym_582 7 g)
  have h_step_28292 : ∀ f : S, aux_sym_9536 (G^[7] g) E.y (derivationDef_7 D τ b f) := fun f =>
    aux_sym_10705 (h7 (by norm_num)) (hsize f.1 (hS f).2).1
  have aux_sym_8291 : G^[8] g = G (G^[7] g) := Function.iterate_succ_apply' G 7 g
  have hgen : auxDef_12161 (G (G^[7] g)) E.y z := by
    rw [← aux_sym_8291]; exact aux_lem_32273 (hG.aux_sym_3857 (by norm_num) le_rfl) hz
  have h_step_41110 : ∀ {N : ℕ}, N ≤ G (G^[7] g) → N ≤ G^[12] g := fun h =>
    h.trans (by rw [← aux_sym_8291]; exact hG.aux_sym_3857 (by norm_num) le_rfl)
  have aux_sym_1515 : ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
      ∀ strict : Prop, (∀ f : S, auxDef_5839 O strict (algebraMap E.K _ (derivationDef_7 D τ b f)) (algebraMap E.K _ f)) →
        auxDef_5839 O strict (algebraMap E.K _ (derivationDef_7 D τ b x)) (algebraMap E.K _ x) :=
    fun O hO strict h => h_step_51366 E g s γ c D τ b hc h_step_41477 O hO strict
      (fun f hf aux_sym_6822 => h ⟨f, (⟨hf, aux_sym_6822⟩ : f ∈ gen c ∧ aux_sym_9536 (G g) E.y f)⟩) x h_step_10291 hx
  have aux_sym_9800 : ∃ N : ℕ, 0 < N ∧ N ≤ G^[12] g ∧
      w (N : F) * w (z.val (derivationDef_7 D τ b x)) ≤ aux_decl_754 w (G^[12] g) := by
    by_cases h0 : z.val (derivationDef_7 D τ b x) = 0
    · refine ⟨1, one_pos, by have := hG.aux_le_lem_9459 12 g; omega, ?_⟩
      rw [h0, map_zero, mul_zero]; exact aux_le_lem_6386 w _
    have aux_sym_8036 : derivationDef_7 D τ b x ≠ 0 := aux_ne_zero_lem_794 z h0
    have hr0 : algebraMap E.K (AlgebraicClosure E.K) (derivationDef_7 D τ b x) ≠ 0 := (map_ne_zero _).2 aux_sym_8036
    obtain ⟨N, hN, aux_sym_6804, k, hk⟩ := h_step_43910 E (G^[7] g) S Unit (fun f => derivationDef_7 D τ b f)
      (fun _ => (derivationDef_7 D τ b x)⁻¹)
      ⟨h_step_20004, h_step_15706.trans (h7 (by norm_num)), h_step_28292⟩
      ⟨h_step_20004, by rw [Fintype.card_unit]; have := hG.aux_le_lem_9459 7 g; omega, fun _ => h_step_31008⟩
      (fun O hO ha => ⟨(), by
        have hr := (aux_sym_1515 O hO False fun f => ⟨(O.valuation_le_one_iff _).2 (ha f), fun h => h.elim⟩).1
        rw [map_inv₀]
        exact (O.valuation.one_le_val_iff (inv_ne_zero hr0)).2 (by rwa [inv_inv])⟩)
      F z w hgen (fun f => (h_step_6270 f.1 (hS f).1 (hS f).2).1)
    rw [aux_sym_63 z h_step_32397 h_step_9674, map_inv₀] at hk
    have hpos : 0 < w (z.val (derivationDef_7 D τ b x)) := w.pos h0
    refine ⟨N, aux_sym_6804, h_step_41110 hN, ?_⟩
    calc w (N : F) * w (z.val (derivationDef_7 D τ b x))
        ≤ aux_decl_754 w (G (G^[7] g)) * (w (z.val (derivationDef_7 D τ b x)))⁻¹ * w (z.val (derivationDef_7 D τ b x)) :=
          mul_le_mul_of_nonneg_right hk hpos.le
      _ = aux_decl_754 w (G (G^[7] g)) := inv_mul_cancel_right₀ hpos.ne' _
      _ ≤ aux_decl_754 w (G^[12] g) := aux_le_lem_2941 w (h_step_41110 le_rfl)
  refine ⟨aux_sym_9800, fun hna hfac hx1 hτ1 => ?_⟩
  have hs1 : ∀ n : ℝ, aux_decl_754 w n = 1 := fun n => by simp [aux_decl_754, hna]
  obtain ⟨N, aux_sym_6804, hNM, h_step_12667⟩ := aux_sym_9800
  rw [hs1, aux_eq_lem_15196 w hna hfac aux_sym_6804 hNM, one_mul] at h_step_12667
  refine lt_of_le_of_ne h_step_12667 fun h_step_36804 => ?_
  have aux_sym_8036 : derivationDef_7 D τ b x ≠ 0 :=
    aux_ne_zero_lem_794 z fun h => by rw [h, map_zero] at h_step_36804; exact zero_ne_one h_step_36804
  have h_step_16173 : x ≠ 0 := aux_ne_zero_lem_794 z fun h => by rw [h, map_zero] at hx1; exact zero_ne_one hx1
  have hxA : x ∈ z.A := hA (i := 0) (by norm_num) hx
  have hxi : aux_sym_9536 (G g) E.y x⁻¹ := (hL.1 E g x x hx hx).2.2.2.1
  have h_step_9631 : x⁻¹ ∈ z.A := hA (i := 1) (by norm_num) hxi
  have hfi : ∀ f : S, aux_sym_9536 (G^[2] g) E.y (f : E.K)⁻¹ := fun f =>
    (hL.1 E (G g) f f (hS f).2 (hS f).2).2.2.2.1
  let a : S ⊕ Unit ⊕ Unit ⊕ Unit → E.K := Sum.elim (fun f => derivationDef_7 D τ b f)
    (Sum.elim (fun _ => x) (Sum.elim (fun _ => x⁻¹) fun _ => (derivationDef_7 D τ b x)⁻¹))
  let small : S → E.K := fun f =>
    if w (z.val f) = 1 then derivationDef_7 D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹
  have hFa : E.AuxStruct302 (G^[7] g) a := by
    refine ⟨h_step_20004, ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_unit]
      have h3 := hG.aux_le_lem_9459 3 g
      have := hG.aux_sym_266 (i := 3) (x := card S) (y := 3) (h_step_15706.trans (hG.aux_sym_3857 (by norm_num) le_rfl))
        (by omega)
      have h4 : G^[3 + 1] g ≤ G^[7] g := h7 (by norm_num)
      omega
    · rintro (f | _ | _ | _)
      · exact h_step_28292 f
      · exact aux_sym_10705 (hG.aux_sym_582 7 g) hx
      · exact aux_sym_10705 (h7 (i := 1) (by norm_num)) hxi
      · exact h_step_31008
  have h_step_9688 : E.AuxStruct302 (G^[7] g) small := by
    refine ⟨h_step_20004, h_step_15706.trans (h7 (by norm_num)), fun f => ?_⟩
    show aux_sym_9536 (G^[7] g) E.y
      (if w (z.val f) = 1 then derivationDef_7 D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹)
    split_ifs
    · exact h_step_28292 f
    · exact aux_sym_10705 (h7 (i := 1) (by norm_num)) (hS f).2
    · exact aux_sym_10705 (h7 (by norm_num)) (hfi f)
  have h_step_25245 : ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
      (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (small k)) := by
    intro O hO ha
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    have hmem : ∀ i, O.valuation (algebraMap E.K _ (a i)) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (ha i)
    have hxv : O.valuation (algebraMap E.K _ x) = 1 := by
      refine le_antisymm (hmem (.inr (.inl ()))) ((O.valuation.one_le_val_iff ((map_ne_zero _).2 h_step_16173)).2 ?_)
      rw [← map_inv₀]; exact hmem (.inr (.inr (.inl ())))
    have h_step_4450 : 1 ≤ O.valuation (algebraMap E.K _ (derivationDef_7 D τ b x)) := by
      refine (O.valuation.one_le_val_iff ((map_ne_zero _).2 aux_sym_8036)).2 ?_
      rw [← map_inv₀]; exact hmem (.inr (.inr (.inr ())))
    have hunit : ∀ f : S, auxDef_5839 O True (algebraMap E.K _ (derivationDef_7 D τ b f)) (algebraMap E.K _ f) := by
      intro f
      refine ⟨hmem (.inl f), fun _ hf1 => ?_⟩
      have hk : O.valuation (algebraMap E.K _
          (if w (z.val f) = 1 then derivationDef_7 D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹)) < 1 :=
        aux_sym_3246 f
      split_ifs at hk
      · exact hk
      · exact absurd hf1 hk.ne
      · rw [map_inv₀, map_inv₀, hf1, inv_one] at hk; exact absurd hk (lt_irrefl 1)
    exact absurd h_step_4450 (not_le.2 ((aux_sym_1515 O hO True hunit).2 trivial hxv))
  have hwa : ∀ i, w (z.val (a i)) ≤ 1 := by
    rintro (f | _ | _ | _)
    · exact (h_step_6270 f.1 (hS f).1 (hS f).2).1
    · exact hx1.le
    · show w (z.val x⁻¹) ≤ 1
      rw [aux_sym_63 z hxA h_step_9631, map_inv₀, hx1, inv_one]
    · show w (z.val (derivationDef_7 D τ b x)⁻¹) ≤ 1
      rw [aux_sym_63 z h_step_32397 h_step_9674, map_inv₀, h_step_36804, inv_one]
  obtain ⟨N', hN', h_step_38428, k, hk⟩ := h_step_43910 E (G^[7] g) _ S a small hFa h_step_9688 h_step_25245 F z w hgen hwa
  rw [hs1, aux_eq_lem_15196 w hna hfac h_step_38428 (h_step_41110 hN'), one_mul] at hk
  have hlt : w (z.val (small k)) < 1 := by
    show w (z.val
      (if w (z.val k) = 1 then derivationDef_7 D τ b k else if w (z.val k) < 1 then k else (k : E.K)⁻¹)) < 1
    split_ifs with h1 h2
    · exact (h_step_6270 k.1 (hS k).1 (hS k).2).2 h1 hτ1
    · exact h2
    · rw [aux_sym_63 z (hA (i := 1) (by norm_num) (hS k).2) (hA (by norm_num) (hfi k)), map_inv₀]
      exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1))
  exact absurd hk (not_le.2 hlt)

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs1800
