import Mathlib
import Proofs.Matrix.MatrixDetFinrank24
import Proofs.Matrix.MatrixDetSubmoduleLe15

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem aux_le_lem_5805 (x : aux_sym_3583 n K) : ∃ s, 0 ≤ s ∧ AuxNs34 v s x ∧ ∀ t, 0 ≤ t → AuxNs34 v t x → s ≤ t := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨0, le_rfl, fun i => isEmptyElim i, fun t ht _ => ht⟩
  · obtain ⟨k, hk⟩ := Finite.exists_max (fun i => v.ν (x i))
    exact ⟨v.ν (x k), v.ν.nonneg _, hk, fun t _ h => h k⟩

theorem aux_eq_zero_lem_1324 {z : aux_sym_3583 n K} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1) (h : ∀ s, 0 ≤ s → AuxNs34 v s z → AuxNs34 v (ε * s) z) :
    z = 0 := by
  obtain ⟨s, s0, hs, aux_sym_2099⟩ := aux_le_lem_5805 v z
  have hs0 : s = 0 := by
    have := aux_sym_2099 _ (mul_nonneg hε0 s0) (h s s0 hs); nlinarith
  funext i
  have := hs i
  rw [hs0] at this
  exact v.ν.eq_zero.1 (le_antisymm this (v.ν.nonneg _))

theorem aux_eq_lem_6096 {h : aux_sym_3583 n K} {π : aux_sym_5046 n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    {y : aux_sym_3583 n K} (hy : y ∈ lo L h i) : π *ᵥ y = y := by
  have key : lo L h i ≤ LinearMap.ker (π.mulVecLin - LinearMap.id) :=
    iSup₂_le fun j hj x hx => by simp [LinearMap.mem_ker, sub_eq_zero, (hπ j x hx).1 hj]
  have := key hy
  simpa [sub_eq_zero] using this

theorem aux_mem_lem_1438 {c : ℕ} {h : aux_sym_3583 n K} {π : aux_sym_5046 n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    (hz : aux_sym_9732 L c h) (x : aux_sym_3583 n K) : π *ᵥ x ∈ lo L h i := by
  have key : (⊤ : Submodule K (aux_sym_3583 n K)) ≤ (lo L h i).comap π.mulVecLin := by
    refine hz.symm.le.trans (iSup₂_le fun j _ y hy => ?_)
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    by_cases hj : j ≤ i
    · rw [(hπ j y hy).1 hj]; exact aux_le_lem_8250 L h hj (aux_le_lem_3808 L h j hy)
    · rw [(hπ j y hy).2 hj]; exact Submodule.zero_mem _
  exact key Submodule.mem_top

theorem aux_mem_lem_1585 {c : ℕ} {h : aux_sym_3583 n K} {π : aux_sym_5046 n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    (hz : aux_sym_9732 L c h) (x : aux_sym_3583 n K) : x - π *ᵥ x ∈ lo L (-h) (-i - 1) := by
  have key : (⊤ : Submodule K (aux_sym_3583 n K)) ≤ (lo L (-h) (-i - 1)).comap (LinearMap.id - π.mulVecLin) := by
    refine hz.symm.le.trans (iSup₂_le fun j _ y hy => ?_)
    simp only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, Matrix.mulVecLin_apply]
    by_cases hj : j ≤ i
    · rw [(hπ j y hy).1 hj, sub_self]; exact Submodule.zero_mem _
    · rw [(hπ j y hy).2 hj, sub_zero]
      have : y ∈ wt L (-h) (-j) := by rw [aux_eq_lem_5647, neg_neg]; exact hy
      exact aux_le_lem_8250 L (-h) (by omega) (aux_le_lem_3808 L (-h) _ this)
  have := key (Submodule.mem_top (x := x))
  simpa using this

theorem aux_eq_lem_14885 {c : ℕ} {h : aux_sym_3583 n K} {π : aux_sym_5046 n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    (hz : aux_sym_9732 L c h) (x : aux_sym_3583 n K) : π *ᵥ (π *ᵥ x) = π *ᵥ x := aux_eq_lem_6096 L hπ (aux_mem_lem_1438 L hπ hz x)

omit [CharZero K] in
theorem aux_lem_18531 {π : aux_sym_5046 n K} {B : ℝ} (hb : aux_sym_8736 v B π) (hB : 1 ≤ B) : aux_sym_8736 v B (1 - π) := by
  rw [sub_eq_add_neg]
  exact aux_sym_8736.add (of_matrix_lem_312 v aux_lem_25994 hB) (fun j k => by simpa [AbsoluteValue.map_neg] using hb j k)

theorem aux_eq_zero_lem_381 {h : aux_sym_3583 n K} {π : aux_sym_5046 n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    {B : ℝ} (hb : aux_sym_8736 v B π) (hB : 1 ≤ B) {z : aux_sym_3583 n K} (h_step_18726 : π *ᵥ z = 0) {ρ : ℝ} (h_step_22640 : 0 ≤ ρ) (hρ : B * ρ < 1)
    (hn : ∀ s, 0 ≤ s → AuxNs34 v s z → ∃ y ∈ lo L h i, AuxNs34 v (ρ * s) (z - y)) : z = 0 :=
  aux_eq_zero_lem_1324 v (mul_nonneg (by linarith) h_step_22640) hρ fun s s0 hs => by
    obtain ⟨y, hy, h2⟩ := hn s s0 hs
    have e : (1 - π) *ᵥ (z - y) = z := by
      rw [sub_mulVec, one_mulVec, mulVec_sub, h_step_18726, aux_eq_lem_6096 L hπ hy]; abel
    have := (aux_lem_18531 v hb hB).aux_sym_317 h2 (by linarith) (mul_nonneg h_step_22640 s0)
    rw [e, ← mul_assoc] at this; exact this

omit [CharZero K] in
theorem aux_lem_1197 {u : aux_sym_5046 n K} {δ : ℝ} (h : aux_sym_8736 v δ (u - 1)) (hδ : δ ≤ 1) : aux_sym_8736 v 1 u := by
  have : u = (u - 1) + 1 := by abel
  rw [this]; exact aux_sym_8736.add (of_matrix_lem_312 v h hδ) aux_lem_25994

theorem of_submodule_lem_44 {c : ℕ} {V : Submodule K (aux_sym_3583 n K)} {h : aux_sym_3583 n K} {r r' : ℝ} {u : GL (Fin n) K}
    (hu : aux_sym_3254 L v c V h r u) (hr : r ≤ r') : aux_sym_3254 L v c V h r' u := by
  obtain ⟨s, h1, h2, h3⟩ := hu; exact ⟨s, h1, h2, of_submodule_list_lem L v h3 hr⟩
end

theorem aux_lem_15563 (hG : auxDef_9884) (hE : auxDef_9297) (hU : auxDef_14023) : aux_sym_4146 := by
  intro c
  obtain ⟨aux_sym_7491, h_step_48981⟩ := hG c
  obtain ⟨aux_sym_1549, hCE⟩ := hE c
  obtain ⟨aux_sym_7765, h_step_43362⟩ := hU c
  refine ⟨2 * aux_sym_7765 + 2 * aux_sym_7491 + 2, ?_⟩
  intro n L K _ _ v b h_step_6258 V h r Q I hz hh hV h_step_12512 h0 aux_sym_4595 h_step_8827 hQ
  have hb := aux_le_lem_8817 L v h_step_6258
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hle : ∀ k ≤ 2 * aux_sym_7765 + 2 * aux_sym_7491 + 2, b ^ k * r < 1 := fun k hk =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) h0) aux_sym_4595
  have h_step_26577 := h_step_48981 n L K v b h_step_6258 h hz hh
  obtain ⟨h_step_38913, -, -⟩ := hCE n L K v b h_step_6258
  have h_step_31715 : ∀ x ∈ V, ad L K h *ᵥ x ∈ V := fun x hx => hV h h_step_12512 x hx
  obtain ⟨h_step_47251, h_step_31100, h_step_14248, h_step_17164⟩ := h_step_26577 (Set.Iic 0)
  obtain ⟨h_step_33466, -, h_step_40441, h_step_9566⟩ := hQ 0 h_step_8827
  let f : Q 0 →ₗ[K] (V ⊓ lo L h 0 : Submodule K (aux_sym_3583 n K)) :=
    { toFun := fun x => ⟨h_step_47251 *ᵥ x.1, mem_of_submodule_lem_99 h_step_31715 h_step_31100 (h_step_33466 x.2), aux_mem_lem_1438 L h_step_17164 hz _⟩
      map_add' := fun x y => by ext1; simp [mulVec_add]
      map_smul' := fun a x => by ext1; simp [mulVec_smul] }
  have finj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : h_step_47251 *ᵥ x.1 = 0 := congrArg Subtype.val hx
    have : x.1 = 0 := aux_eq_zero_lem_381 L v h_step_17164 h_step_14248 (hp aux_sym_7491) hx' h0 (hle aux_sym_7491 (by omega))
      (fun s s0 hs => by obtain ⟨y, hy, -, hy2⟩ := h_step_40441 x.1 x.2 s s0 hs; exact ⟨y, hy, hy2⟩)
    exact Subtype.ext this
  have h_step_24559 : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective finj) h_step_9566)).1 finj
  have aux_sym_8602 : h ∈ V ⊓ lo L h 0 := ⟨h_step_12512, aux_le_lem_3808 L h 0 ((aux_iff_lem_1164 L).2 (by rw [aux_sym_6671.L.aux_sym_6513]; simp))⟩
  obtain ⟨q0, aux_sym_2439⟩ := h_step_24559 ⟨h, aux_sym_8602⟩
  have h_step_20504 : h_step_47251 *ᵥ q0.1 = h := congrArg Subtype.val aux_sym_2439
  set m := q0.1 - h with hm
  have h_step_25696 : m ∈ V := V.sub_mem (h_step_33466 q0.2) h_step_12512
  have h_step_8699 : m ∈ lo L (-h) (-1) := by
    have := aux_mem_lem_1585 L h_step_17164 hz q0.1; rw [h_step_20504] at this; simpa using this
  have hmb : AuxNs34 v (b ^ (aux_sym_7491 + 1) * r) m := by
    obtain ⟨s, s0, hs, aux_sym_2099⟩ := aux_le_lem_5805 v q0.1
    obtain ⟨y, hy, -, hy2⟩ := h_step_40441 q0.1 q0.2 s s0 hs
    have h_step_28654 : m = (1 - h_step_47251) *ᵥ (q0.1 - y) := by
      rw [sub_mulVec, one_mulVec, mulVec_sub, h_step_20504, aux_eq_lem_6096 L h_step_17164 hy, hm]; abel
    have hm1 : AuxNs34 v (b ^ aux_sym_7491 * (r * s)) m := by
      rw [h_step_28654]; exact (aux_lem_18531 v h_step_14248 (hp aux_sym_7491)).aux_sym_317 hy2 (hp0 _) (mul_nonneg h0 s0)
    have aux_sym_8090 : s ≤ b := by
      have hq : AuxNs34 v (max b (b ^ aux_sym_7491 * (r * s))) q0.1 := by
        have : q0.1 = h + m := by rw [hm]; abel
        rw [this]
        exact AuxNs34.add (aux_lem_20014 v hh (le_max_left _ _)) (aux_lem_20014 v hm1 (le_max_right _ _))
      have := aux_sym_2099 _ (le_trans (by linarith) (le_max_left _ _)) hq
      rcases le_total b (b ^ aux_sym_7491 * (r * s)) with hc | hc
      · rw [max_eq_right hc] at this
        have hlt := hle aux_sym_7491 (by omega)
        nlinarith
      · rw [max_eq_left hc] at this; exact this
    refine aux_lem_20014 v hm1 ?_
    calc b ^ aux_sym_7491 * (r * s) ≤ b ^ aux_sym_7491 * (r * b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_8090 h0) (hp0 aux_sym_7491)
      _ = b ^ (aux_sym_7491 + 1) * r := by ring
  set aux_sym_5985 := b ^ (aux_sym_7491 + 1) * r with hrm
  have h_step_8389 : 0 ≤ aux_sym_5985 := mul_nonneg (hp0 _) h0
  have h_step_29403 : ∀ k ≤ 2 * aux_sym_7765 + aux_sym_7491 + 1, b ^ k * aux_sym_5985 ≤ b := by
    intro k hk
    have : b ^ k * aux_sym_5985 = b ^ (k + aux_sym_7491 + 1) * r := by rw [hrm]; ring
    rw [this]; linarith [hle (k + aux_sym_7491 + 1) (by omega)]
  obtain ⟨hA, -⟩ := h_step_43362 n L K v b h_step_6258 V h aux_sym_5985 hz hh hV h_step_12512 h_step_8389 (by simpa using h_step_29403 0 (by omega))
  obtain ⟨u, hu1, hu2⟩ := hA m ⟨h_step_25696, h_step_8699⟩ hmb
  have hB := (h_step_43362 n L K v b h_step_6258 V h (b ^ aux_sym_7765 * aux_sym_5985) hz hh hV h_step_12512 (mul_nonneg (hp0 _) h_step_8389) (h_step_29403 aux_sym_7765 (by omega))).2
  obtain ⟨huG, aux_sym_1520, h_step_25764, -, -, -⟩ := hB u hu1
  obtain ⟨-, h_step_6804, -, h_step_27382, -, -⟩ := hB u⁻¹ h_step_25764
  set δ := b ^ aux_sym_7765 * (b ^ aux_sym_7765 * aux_sym_5985) with hδ
  have h_step_47924 : δ = b ^ (2 * aux_sym_7765 + aux_sym_7491 + 1) * r := by rw [hδ, hrm]; ring
  have aux_sym_6035 : 0 ≤ δ := by rw [h_step_47924]; exact mul_nonneg (hp0 _) h0
  have hδ1 : δ ≤ 1 := by rw [h_step_47924]; linarith [hle (2 * aux_sym_7765 + aux_sym_7491 + 1) (by omega)]
  have h_step_11070 : r ≤ δ := by rw [h_step_47924]; nlinarith [hp (2 * aux_sym_7765 + aux_sym_7491 + 1)]
  have h_step_2080 : b ^ aux_sym_7491 * δ < 1 := by
    rw [h_step_47924, ← mul_assoc, ← pow_add]; exact hle _ (by omega)
  have h_step_19199 : aux_sym_8736 v 1 u.1 := aux_lem_1197 v aux_sym_1520 hδ1
  have h_step_29557 : aux_sym_8736 v 1 (u⁻¹).1 := aux_lem_1197 v h_step_6804 hδ1
  have h_step_53620 : aux_sym_6671.L.aux_sym_10576 L (u⁻¹).1 := ((Submonoid.mem_units_iff _ _).1 (h_step_38913 ((aux_sym_9965 L K).inv_mem huG)).1).1
  refine ⟨u, of_submodule_lem_44 L v hu1 ?_, fun i hi => ?_⟩
  · have : b ^ aux_sym_7765 * aux_sym_5985 = b ^ (aux_sym_7765 + aux_sym_7491 + 1) * r := by rw [hrm]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀        hb (by omega)) h0
  obtain ⟨h_step_37018, h_step_48418, h_step_22423, h_step_17269⟩ := hQ i hi
  obtain ⟨πi, h_step_28121, h_step_15190, h_step_47909⟩ := h_step_26577 (Set.Iic i)
  set W := (Q i).map (u⁻¹).1.mulVecLin with hW
  have h_step_676 : ∀ x, x ∈ W ↔ u.1 *ᵥ x ∈ Q i := by
    intro x; constructor
    · rintro ⟨q, hq, rfl⟩; simpa [mulVec_mulVec] using hq
    · intro hx; exact ⟨u.1 *ᵥ x, hx, by simp [mulVec_mulVec]⟩
  have hWV : W ≤ V := by
    intro x hx
    rw [h_step_676] at hx
    have : x = (u⁻¹).1 *ᵥ (u.1 *ᵥ x) := by simp [mulVec_mulVec]
    rw [this, ← h_step_27382]
    exact Submodule.mem_map_of_mem (h_step_37018 hx)
  have h_step_35656 : (u⁻¹).1 *ᵥ q0.1 = h := by
    have : q0.1 = u.1 *ᵥ h := by rw [hu2, hm]; abel
    rw [this, mulVec_mulVec]; simp
  have h_step_28485 : ∀ x ∈ W, ad L K h *ᵥ x ∈ W := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hx
    refine ⟨ad L K q0.1 *ᵥ q, h_step_48418 q0.1 q0.2 q hq, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [← h_step_35656, mulVec_mulVec, h_step_53620 q0.1, ← mulVec_mulVec]
  have h_step_11860 : W ≤ lo L h i := by
    intro x hx
    have hpx : πi *ᵥ x ∈ W := mem_of_submodule_lem_99 h_step_28485 h_step_28121 hx
    have h_step_52143 : x - πi *ᵥ x ∈ W := W.sub_mem hx hpx
    have h_step_18726 : πi *ᵥ (x - πi *ᵥ x) = 0 := by rw [mulVec_sub, aux_eq_lem_14885 L h_step_47909 hz, sub_self]
    have h_step_45611 : x - πi *ᵥ x = 0 := by
      refine aux_eq_zero_lem_381 L v h_step_47909 h_step_15190 (hp aux_sym_7491) h_step_18726 aux_sym_6035 h_step_2080 (fun s s0 hs => ?_)
      have hq := (h_step_676 _).1 h_step_52143
      have hsq : AuxNs34 v s (u.1 *ᵥ (x - πi *ᵥ x)) := by simpa using h_step_19199.aux_sym_317 hs zero_le_one s0
      obtain ⟨y, hy, aux_sym_3988, hy2⟩ := h_step_22423 _ hq s s0 hsq
      refine ⟨y, hy, ?_⟩
      have e : x - πi *ᵥ x - y = (u⁻¹).1 *ᵥ (u.1 *ᵥ (x - πi *ᵥ x) - y) + ((u⁻¹).1 - 1) *ᵥ y := by
        rw [mulVec_sub, mulVec_mulVec, sub_mulVec, one_mulVec]
        simp only [Units.inv_mul, one_mulVec]; abel
      rw [e]
      refine AuxNs34.add (aux_lem_20014 v (h_step_29557.aux_sym_317 hy2 zero_le_one (mul_nonneg h0 s0)) ?_) (h_step_6804.aux_sym_317 aux_sym_3988 aux_sym_6035 s0)
      nlinarith
    have : x = πi *ᵥ x := by rw [← sub_eq_zero]; exact h_step_45611
    rw [this]; exact aux_mem_lem_1438 L h_step_47909 hz _
  have hinj : Function.Injective (u⁻¹).1.mulVecLin := fun a b hab => by
    have := congrArg (u.1 *ᵥ ·) hab
    simpa [mulVec_mulVec] using this
  have hfin : Module.finrank K W = Module.finrank K (Q i) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (Q i))).symm
  have h_step_34266 : W = V ⊓ lo L h i := Submodule.eq_of_le_of_finrank_le (le_inf hWV h_step_11860) (h_step_17269.trans hfin.ge)
  rw [← h_step_34266, hW, ← Submodule.map_comp]
  have : u.1.mulVecLin ∘ₗ (u⁻¹).1.mulVecLin = LinearMap.id := LinearMap.ext fun x => by simp [mulVec_mulVec]
  rw [this, Submodule.map_id]

theorem aux_lem_30181 : aux_sym_4146 := aux_lem_15563 aux_lem_7604 aux_lem_1069 aux_lem_30072

end aux_sym_6671.aux_sym_6929
