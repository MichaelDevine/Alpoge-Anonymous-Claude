module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.ZMod.ZmodFinsetCard11

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasurableMeasureNs12
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : AuxNs3964 L)

theorem aux_lem_18607 {t t' : ℕ} (h : t ≠ t') {μ : ℝ} (h1 : μ ∈ E.g.aux_sym_2084 t) (h2 : μ ∈ E.g.aux_sym_2084 t') :
    False := by
  wlog hlt : t < t' generalizing t t'
  · exact this (Ne.symm h) h2 h1 (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h))
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at h1 h2
  have hη := E.g.fld_2681
  have hβ := E.g.fld_2271
  have hc : (t : ℝ) + 1 ≤ t' := by exact_mod_cast Nat.succ_le_of_lt hlt
  have : E.g.β * Real.exp ((t + 1) * E.g.η) ≤ E.g.β * Real.exp (t' * E.g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc hη.le)) hβ.le
  linarith [h1.2, h2.1]

theorem aux_eq_lem_1018 {i j j' : ℕ} (h : i ∈ E.aux_decl_89 j) (h' : i ∈ E.aux_decl_89 j') : j = j' := by
  simp only [AuxNs3964.aux_decl_89, Finset.mem_Ico] at h h'
  have key : ∀ a b : ℕ, i ∈ Finset.Ico (a * E.N₁) ((a + 1) * E.N₁ - 1) → b * E.N₁ ≤ i → ¬ a < b := by
    intro a b ha hb hab
    rw [Finset.mem_Ico] at ha
    have h3 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ hab
    exact lt_irrefl i (lt_of_lt_of_le (lt_of_lt_of_le ha.2 (Nat.sub_le _ _)) (h3.trans hb))
  rcases lt_trichotomy j j' with hl | he | hg
  · exact absurd hl (key j j' (Finset.mem_Ico.2 h) h'.1)
  · exact he
  · exact absurd hg (key j' j (Finset.mem_Ico.2 h') h.1)

theorem aux_iff_lem_828 {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.aux_sym_2084 i) : μ ∈ E.aux_sym_3794 j ↔ i ∈ E.aux_decl_89 j := by
  simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    by_cases hti : t = i
    · exact hti ▸ ht
    · exact (aux_lem_18607 E hti hμt hμ).elim
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem aux_lem_16826 {j j' : ℕ} (h : j ≠ j') {μ : ℝ} (h1 : μ ∈ E.aux_sym_3794 j) (h2 : μ ∈ E.aux_sym_3794 j') :
    False := by
  simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion, exists_prop] at h1
  obtain ⟨t, ht, hμ⟩ := h1
  exact h (aux_eq_lem_1018 E ht ((aux_iff_lem_828 E hμ).1 h2))

theorem measurable_lem_33 (j : ℕ) : MeasurableSet (E.aux_sym_3794 j) :=
  Finset.measurableSet_biUnion _ fun t _ => by unfold aux_sym_6503.aux_sym_2084; exact measurableSet_Ioc

theorem aux_lt_lem_1010 {t j : ℕ} (ht : t ∈ E.aux_decl_89 j) (hj : j < E.aux_sym_7328) : t < E.g.K := by
  simp only [AuxNs3964.aux_decl_89, Finset.mem_Ico] at ht
  have h3 : (j + 1) * E.N₁ ≤ E.aux_sym_7328 * E.N₁ := Nat.mul_le_mul_right _ hj
  rw [E.aux_sym_8422, mul_comm]
  exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (Nat.sub_le _ _)) h3

theorem aux_eq_zero_lem_1016 {j aux_sym_3336 : ℕ} {μ : ℝ} (h0 : μ ∈ E.aux_sym_3794 aux_sym_3336) (hj : j ≠ aux_sym_3336) :
    (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ≥0) μ = 0 :=
  Set.indicator_of_notMem (fun h => aux_lem_16826 E hj h h0) _

theorem eq_of_alg_hom_lem_214 (v : AuxNs4072 L) {τ : L ≃ₐ[ℚ] L} {k aux_sym_3336 : ℕ} {μ : ℝ} (hj0 : aux_sym_3336 < E.aux_sym_7328)
    (h0 : μ ∈ E.aux_sym_3794 aux_sym_3336) : E.aux_sym_8338 v τ k μ = v τ aux_sym_3336 k := by
  unfold AuxNs3964.aux_sym_8338
  rw [Finset.sum_eq_single aux_sym_3336]
  · rw [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
  · intro j _ hj
    rw [aux_eq_zero_lem_1016 E h0 hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hj0) h

theorem eq_zero_of_alg_hom_lem_20 (v : AuxNs4072 L) {τ : L ≃ₐ[ℚ] L} {k : ℕ} {μ : ℝ} (h : ∀ j < E.aux_sym_7328, μ ∉ E.aux_sym_3794 j) :
    E.aux_sym_8338 v τ k μ = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [Set.indicator_of_notMem (h j (Finset.mem_range.1 hj)), mul_zero]

theorem lt_of_alg_hom_lem_4 (f : AuxNs2220 L) {τ : L ≃ₐ[ℚ] L} {k aux_sym_3336 : ℕ} {μ : ℝ} (hj0 : aux_sym_3336 < E.aux_sym_7328)
    (h0 : μ ∈ E.aux_sym_3794 aux_sym_3336) : E.aux_sym_205 f τ k μ = if k < f τ aux_sym_3336 then 1 else 0 := by
  unfold AuxNs3964.aux_sym_205
  rw [Finset.sum_eq_single aux_sym_3336]
  · by_cases hk : k < f τ aux_sym_3336
    · rw [if_pos hk, if_pos hk, Set.indicator_of_mem h0, Pi.one_apply]
    · rw [if_neg hk, if_neg hk]
  · intro j _ hj
    by_cases hk : k < f τ j
    · rw [if_pos hk, aux_eq_zero_lem_1016 E h0 hj]
    · rw [if_neg hk]
  · intro h
    exact absurd (Finset.mem_range.2 hj0) h

theorem eq_zero_of_alg_hom_lem_9 (f : AuxNs2220 L) {τ : L ≃ₐ[ℚ] L} {k : ℕ} {μ : ℝ} (h : ∀ j < E.aux_sym_7328, μ ∉ E.aux_sym_3794 j) :
    E.aux_sym_205 f τ k μ = 0 :=
  Finset.sum_eq_zero fun j hj => by
    by_cases hk : k < f τ j
    · rw [if_pos hk, Set.indicator_of_notMem (h j (Finset.mem_range.1 hj))]
    · rw [if_neg hk]

theorem mem_of_alg_hom_lem_38 (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.aux_sym_7328) : E.auxDef_12773 (τ, j) ∈ E.auxDef_252 := by
  classical
  unfold AuxNs3964.auxDef_252
  exact Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩)

open Classical in
theorem eq_of_alg_hom_lem_172 (f : AuxNs2220 L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.aux_sym_7328) (x : ℕ) :
    E.aux_sym_134 (Function.update f τ (Function.update (f τ) j x)) + f τ j = E.aux_sym_134 f + x := by
  have h1 : ∀ g : AuxNs2220 L, E.aux_sym_134 g = (∑ j' ∈ Finset.range E.aux_sym_7328, g τ j') +
      ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.aux_sym_7328, g τ' j' :=
    fun g => (Finset.add_sum_erase _ _ (Finset.mem_univ τ)).symm
  have h2 : ∀ φ : ℕ → ℕ, ∑ j' ∈ Finset.range E.aux_sym_7328, φ j' = φ j + ∑ j' ∈ (Finset.range E.aux_sym_7328).erase j, φ j' :=
    fun φ => (Finset.add_sum_erase _ _ (Finset.mem_range.2 hj)).symm
  rw [h1 (Function.update f τ (Function.update (f τ) j x)), h1 f,
    h2 (Function.update f τ (Function.update (f τ) j x) τ), h2 (f τ)]
  have e1 : ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.aux_sym_7328,
      Function.update f τ (Function.update (f τ) j x) τ' j' =
      ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.aux_sym_7328, f τ' j' :=
    Finset.sum_congr rfl fun τ' hτ' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hτ')]
  have e2 : ∑ j' ∈ (Finset.range E.aux_sym_7328).erase j, Function.update f τ (Function.update (f τ) j x) τ j' =
      ∑ j' ∈ (Finset.range E.aux_sym_7328).erase j, f τ j' :=
    Finset.sum_congr rfl fun j' hj' => by
      rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj')]
  rw [e1, e2, Function.update_self, Function.update_self]
  ring

theorem alg_hom_card_le_lem_4 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z / 4 := by
  have hc : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card E.w.D := by
    rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis E.w.b]
  have h5 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.aux_sym_10850
  have hP : (5 : ℝ) ^ Fintype.card E.w.D ≤ E.Z :=
    (pow_le_pow_left₀ (by norm_num) h5 _).trans E.pow_le
  have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 4) (Fintype.card E.w.D)
  norm_num at hb
  rw [hc]
  linarith

theorem aux_le_lem_3717 : (E.aux_sym_7328 : ℝ) ≤ E.Z / 2 := by
  have h1 : 2 * E.aux_sym_7328 ≤ E.g.K := by
    rw [E.aux_sym_8422]
    exact Nat.mul_le_mul_right _ E.fld_1473
  have h2 : (2 * E.aux_sym_7328 : ℝ) ≤ E.g.K := by exact_mod_cast h1
  linarith [E.aux_sym_8480]

theorem aux_le_lem_3580 : (E.υ : ℝ) ≤ 1 + 2 * E.Z := by
  have h_step_1054 : (0 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have h_step_25930 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.aux_sym_10850
  have h_step_5230 : (0 : ℝ) < E.P := by linarith
  have h_step_660 : 1 ≤ Real.log E.P := by
    rw [Real.le_log_iff_exp_le h_step_5230]
    have := Real.exp_one_lt_d9
    linarith
  have aux_sym_5406 : (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.fld_189
  have hpos : 0 < (E.P : ℝ) ^ E.υ := pow_pos h_step_5230 _
  have hlo : E.sc.lo ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at aux_sym_5406
    linarith
  have hl := Real.log_le_log hpos aux_sym_5406
  rw [Real.log_pow, Real.log_mul h_step_5230.ne' hlo, Real.log_pow] at hl
  have hs : Real.sqrt E.Z ≤ E.Z := by
    nlinarith [Real.sq_sqrt h_step_1054, Real.sqrt_nonneg E.Z, mul_self_nonneg (Real.sqrt E.Z - 1), E.aux_sym_5516]
  have h_step_50089 : Real.log E.sc.lo ≤ E.Z := E.aux_sym_8071.trans hs
  by_contra hc
  push_neg at hc
  have h3 := mul_lt_mul_of_pos_right hc (lt_of_lt_of_le one_pos h_step_660)
  have h4 := mul_le_mul_of_nonneg_left h_step_660 h_step_1054
  push_cast at hl h3
  nlinarith

theorem aux_le_lem_6959 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  exact Nat.cast_le.1 ((hr.trans (pow_le_pow_right₀ aux_sym_1266 (by norm_num))).trans (Nat.le_ceil _))

theorem zmod_eq_lem_172 (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) (j : E.w.D) :
    E.aux_sym_81 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [AuxNs3964.aux_sym_81, zmodDef_268, aux_sym_9833.Field.aux_eq_lem_9834, Int.cast_natCast]

theorem aux_sym_155 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : E.top = E.P ^ r * E.auxDef_6353 r := by
  unfold AuxNs3964.top AuxNs3964.auxDef_6353
  rw [← pow_add, Nat.add_sub_cancel' (aux_le_lem_6959 E hr)]

theorem aux_lem_5862 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : aux_sym_1797 → aux_sym_8728 E.w.D E.top)
    (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (h : AuxNs2909 (fun o => (X o, H o))) : AuxNs2909 (aux_sym_352 (E.aux_sym_81 r X) H) := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have htop := aux_sym_155 E hr
  have hres : E.aux_sym_81 r X = fun o => zmodDef_18 (E.P ^ r) (X o) := by
    funext o j
    rw [zmod_eq_lem_172]
    rfl
  have hbij := AuxNs4913.aux_bijective_lem_44 E.w.D (E.P ^ r) (E.auxDef_6353 r) htop
  have hf : Function.Bijective (fun p : aux_sym_8728 E.w.D E.top × aux_sym_8728 E.w.D (E.auxDef_6353 r) =>
      ((zmodDef_18 (E.P ^ r) p.1, p.2), auxDef_9061 (E.P ^ r) (E.auxDef_6353 r) p.1)) := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨h1, h2⟩, h3⟩ := he
      have hx : x = x' := hbij.1 (Prod.ext h1 h3)
      rw [hx, h2]
    · rintro ⟨⟨a, y⟩, t⟩
      obtain ⟨x, hx⟩ := hbij.2 (a, t)
      simp only [Prod.mk.injEq] at hx
      exact ⟨(x, y), by simp [hx.1, hx.2]⟩
  have hU := AuxNs4913.aux_lem_15097 h hf
  rw [hres]
  exact aux_sym_1069.aux_sym_9113 (E := fun o => (zmodDef_18 (E.P ^ r) (X o), H o))
    (E' := fun o => auxDef_9061 (E.P ^ r) (E.auxDef_6353 r) (X o)) hU

end aux_sym_10207.AuxNs3964.MeasurableMeasureNs12

end

