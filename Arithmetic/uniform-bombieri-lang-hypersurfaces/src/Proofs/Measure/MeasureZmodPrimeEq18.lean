module

public import Proofs.Measure.MeasureZmodEventuallyDefs2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1721
open aux_sym_10020

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : aux_sym_25 s n C₀ p)

omit [NeZero p] in
theorem of_nnreal_lem_227 {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0)
    {E L : aux_sym_1797 → Γ} {Q : aux_sym_1797 → Δ} (hu : AuxNs2909 (aux_sym_352 E Q)) (hL : AuxNs2909 L) (hi : Indep (aux_sym_352 E Q) L) :
    aux_decl_921 L (y (fun ω => E ω - L ω) ⊞₂ l • aux_sym_9505 W (aux_sym_352 E Q)) = aux_decl_243 W l y L := by
  obtain ⟨aux_sym_1326, aux_sym_4493, h_step_6371⟩ := aux_sym_3104.1 hu
  have aux_sym_6111 : Indep Q (aux_sym_352 E L) := (aux_lem_9066 hi.symm h_step_6371).mono (aux_lem_22342 _) (by aux_lem_18450)
  obtain ⟨uD, aux_sym_10537⟩ := aux_lem_11754 aux_sym_1326 (aux_lem_28188 hi (aux_sym_10186 _ _)) (aux_lem_22342 L)
  have aux_sym_10730 : aux_sym_34 (aux_sym_352 E L) (y fun ω => E ω - L ω) := (hy.aux_sym_35 uD).mono (by aux_lem_18450)
  have aux_sym_9634 : aux_sym_34 (aux_sym_352 E L) (l • aux_sym_9505 W E) := of_nnreal_lem_320 aux_lem_13833 aux_sym_1326 (aux_sym_10186 _ _) l
  have h_step_46465 := (aux_lem_13361 (W := W) aux_sym_4493.1).smul l
  have aux_sym_3294 : aux_sym_34 Q (l • aux_sym_9505 W Q) := of_nnreal_lem_478 (aux_sym_9660 aux_sym_4493.1) l
  rw [(aux_sym_9780 h_step_6371).1, aux_sym_7451, aux_sym_7494 (l • aux_sym_9505 W E), ← aux_eq_lem_14527 aux_sym_6111 h_step_46465 aux_sym_3294 aux_sym_10730 aux_sym_9634,
    aux_eq_lem_2134 aux_sym_6111 (aux_sym_2975 _ _) h_step_46465 aux_sym_3294 (aux_sym_459 aux_sym_10730 aux_sym_9634), eq_of_nnreal_lem_159 hy l (aux_lem_10183 hL uD aux_sym_10537.symm)]
  simp

include h
omit [NeZero p] [W.IsDense] in
theorem of_zmod_lem_167 {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : aux_sym_1797 → ZMod q} {E : aux_sym_1797 → ZMod m}
    {Q : aux_sym_1797 → Fin (q / m)} (hX : Loc X) (hu : Loc (aux_sym_352 E Q))
    (hpr : aux_sym_297 (fun ω => aux_sym_1850 X ω ≠ aux_sym_1850 E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (aux_sym_9505 W X) (aux_sym_9505 W (aux_sym_352 E Q)) ≤ 2 * aux_sym_10288 s := by
  have back : auxDef_10189 (aux_sym_352 E Q) fun ω => aux_sym_1850 E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have aux_sym_801 : E ω = E ω' := by simpa [zmod_eq_lem_6] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [aux_sym_1850, aux_sym_801, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext aux_sym_801 (Fin.ext e)
  have aux_sym_10442 : auxDef_10189 (fun ω => aux_sym_1850 E ω + m * (Q ω : ℕ)) (aux_sym_352 E Q) := by aux_lem_18450
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : aux_sym_1797 → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ :=
    fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [aux_eq_lem_12077 (of_zmod_lem_250 X) (by aux_lem_18450 : auxDef_10189 (aux_sym_1850 X) X), aux_eq_lem_12077 back aux_sym_10442]
  refine dist_le_of_log_lem h.aux_le_lem_2037 (hX.aux_decl_1006 (by aux_lem_18450)) (hu.aux_decl_1006 aux_sym_10442) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (aux_sym_352 E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m

theorem aux_sym_9019 {T : AuxStruct14 W n s.lam s.aux_sym_36} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (h_step_8840 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (h_step_39170 : ρ ≤ s.lam)
    {X' : aux_sym_1797 → ZMod q} {V : aux_sym_1797 → ℤ} (hX : AuxNs2909 X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (aux_sym_1714 : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : aux_sym_1797 → ZMod (p ^ n)} (h_step_46395 : AuxNs2909 X₀)
    (h_step_67 : aux_sym_297 (fun ω => X₀ ω ≠ aux_sym_4713 _ (aux_sym_1850 X') ω) ≤ 2 * s.J⁻¹ ^ 5) (h_step_52476 : AuxNs2909 L₀)
    (h_step_4487 : aux_sym_297 (fun ω => L₀ ω ≠ aux_sym_4713 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, aux_sym_7357 s E₀ (aux_sym_1850 X') ∧ ∀ E, aux_sym_7357 s E V →
      dist (aux_decl_921 V (ρ • T.q j E₀ ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_76 X' V))) (s.aux_sym_9989 • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨aux_sym_4813, aux_sym_9858⟩ := h.aux_sym_182 4
  obtain ⟨h_step_7304, aux_sym_7098⟩ := h.aux_sym_182 3
  obtain ⟨L, h_step_54936, iL, aux_sym_7517⟩ := aux_lem_16378 (V := aux_sym_4713 (p ^ n) V) hi.symm (by aux_lem_18450) h_step_52476
  obtain ⟨E₀, h_step_26637, h_step_49972, h_step_15578⟩ := aux_lem_16378 (V := aux_sym_4713 (p ^ n) (aux_sym_1850 X')) iL.symm (by aux_lem_18450) h_step_46395
  replace aux_sym_7517 := aux_sym_7517.trans h_step_4487
  replace h_step_15578 := h_step_15578.trans h_step_67
  refine ⟨E₀, ⟨h_step_26637, h_step_15578.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨h_step_22887, aux_sym_10936⟩ := of_zmod_lem_109 hX iL.symm (aux_sym_2975 _ _)
  obtain ⟨E'', Q, h_step_44271, h_step_6371, split⟩ := aux_lem_18055 hle h_step_22887 aux_sym_10936
  replace split := split.trans (by exact_mod_cast h_step_8840)
  have wrap := (aux_le_lem_4354 hX hi hm).trans aux_sym_1714
  have h_step_31384 := (aux_sym_3104.1 h_step_44271).1
  have uD := (aux_lem_11754 h_step_31384 (h_step_6371.mono (aux_sym_10186 _ _) (aux_sym_10186 _ _)) (aux_lem_22342 L)).1
  have aux_sym_4206 : aux_sym_297 (fun ω => E₀ ω ≠ E'' ω - L ω) ≤ s.J⁻¹ ^ 3 := by
    refine (aux_le_lem_2945 (aux_le_lem_3054 h_step_15578 aux_sym_7517) (aux_le_lem_3054 split wrap) fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)
    simp only [not_or, not_not, aux_sym_4713] at h₁ h₂
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) (h₂.1.symm.trans h₂.2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, zmod_eq_lem_6] at this
    rw [h₁.1, h₁.2, this, add_sub_cancel_right]
  have aux_sym_2841 := T.fld_474 j hj
  have dq := aux_sym_3679 h.aux_le_lem_2037 h.zmod_log_le_lem_15 aux_sym_2841.eqv (aux_sym_85.1 (T.aux_sym_2672 j hj)) h_step_26637 uD aux_sym_4206
  have aux_sym_5884 := of_zmod_lem_167 (W := W) h hq h_step_22887.1 h_step_44271.1 (split.trans (by linarith))
  have aux_sym_3888 := aux_sym_3679 h.aux_le_lem_2037 h.zmod_log_le_lem_15 (T.aux_sym_10068 (j + 1) hj).eqv (aux_lem_29449 (T.aux_sym_5971 (j + 1) hj)) h_step_54936 hE.1
    ((aux_le_lem_2945 aux_sym_7517 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := ρ • T.q j E₀ ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_76 X' V) with hu
  set u' := ρ • T.q j (fun ω => E'' ω - L ω) ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_352 E'' Q) with hu'
  have e₁ : aux_decl_921 (aux_sym_352 L V) u = aux_decl_921 V u := aux_eq_lem_3573 h_step_49972 (aux_sym_2975 _ _)
    (aux_sym_459 (of_nnreal_lem_320 aux_sym_2841.eqv h_step_26637 (by aux_lem_18450) ρ) (of_nnreal_lem_320 aux_lem_13833 h_step_22887 (by aux_lem_18450) _))
  have e₂ : aux_decl_921 (aux_sym_352 L V) u' = aux_decl_921 L u' := aux_eq_lem_3573 h_step_6371 (aux_sym_10186 _ _)
    (aux_sym_459 (of_nnreal_lem_320 aux_sym_2841.eqv uD (by aux_lem_18450) ρ) (of_nnreal_lem_320 aux_lem_13833 h_step_44271 (aux_sym_10186 _ _) _))
  have e₃ : aux_decl_921 L u' = aux_decl_243 W s.aux_sym_9989 (fun E' => ρ • T.q j E') L :=
    of_nnreal_lem_227 (of_nnreal_lem_157 aux_sym_2841.eqv ρ) s.aux_sym_9989 h_step_44271 h_step_54936 (aux_lem_22720 h_step_6371 (aux_sym_10186 _ _))
  have aux_sym_5891 := Real.le_sqrt_of_sq_le (T.nnreal_fld_2 j hj ρ hρ L h_step_54936).2
  have h_step_28848 : dist u u' ≤ 2 := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_10020.dist_eq_of_nnreal_lem, h.aux_eq_lem_372]
    have h₁ : (ρ : ℝ) * dist (T.q j E₀) (T.q j fun ω => E'' ω - L ω) ≤ s.lam * (4 * (2 * s.lam) * aux_sym_10288 s) := by
      refine mul_le_mul h_step_39170 (dq.trans ?_) dist_nonneg h.aux_sym_9855.le
      have := h.aux_le_lem_9615.2
      have := aux_le_lem_2907 s
      rw [mul_zero, zero_add]
      gcongr
    have h₂ := mul_le_mul_of_nonneg_left aux_sym_5884 h.aux_sym_9855.le
    nlinarith [h.aux_sym_420, h.aux_le_lem_2674 (ϱ := s.lam) (by linarith [h.aux_sym_9855]), aux_le_lem_2907 s, h.aux_sym_9855]
  have h_step_175 : dist (s.aux_sym_9989 • T.G (j + 1) L) (s.aux_sym_9989 • T.G (j + 1) E) ≤ 1 := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, h.aux_eq_lem_372]
    refine (mul_le_mul_of_nonneg_left aux_sym_3888 h.aux_sym_9855.le).trans ?_
    simpa [mul_left_comm, mul_assoc] using h.aux_le_lem_2674 (ϱ := s.lam) (by linarith [h.aux_sym_9855])
  have aux_sym_10973 := (dist_le_lem_83 (aux_sym_352 L V) u u').trans h_step_28848
  rw [e₁, e₂, e₃] at aux_sym_10973
  linarith [dist_triangle4 (aux_decl_921 V u) (aux_decl_243 W s.aux_sym_9989 (fun E' => ρ • T.q j E') L) (s.aux_sym_9989 • T.G (j + 1) L)
    (s.aux_sym_9989 • T.G (j + 1) E), show dist (aux_decl_243 W s.aux_sym_9989 (fun E' => ρ • T.q j E') L) (s.aux_sym_9989 • T.G (j + 1) L) ≤ _ from aux_sym_5891]

theorem aux_sym_3228 {x x' : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} {X Y : aux_sym_1797 → ℤ} {Q : ℤ} {E' L₀ : aux_sym_1797 → ZMod (p ^ n)} (hx : AuxStruct273 x)
    (hx' : AuxStruct273 x') (le : Le x (aux_sym_9505 W)) (h_step_52476 : AuxNs2909 L₀)
    (h_step_4487 : aux_sym_297 (fun ω => L₀ ω ≠ aux_sym_4713 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (h_step_8013 : AuxNs2909 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h_step_37805 : aux_sym_297 (fun ω => E' ω ≠ aux_sym_4713 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) ∧ aux_sym_297 (fun ω => E₁ ω ≠ aux_sym_4713 _ X ω ∨ E₂ ω ≠ aux_sym_4713 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, aux_sym_7357 s E (fun ω => X ω + Q * Y ω) →
        dist (aux_decl_921 (fun ω => X ω + Q * Y ω) (x (aux_decl_292 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * aux_sym_10288 s := by
  obtain ⟨aux_sym_4813, aux_sym_9858⟩ := h.aux_sym_182 4
  obtain ⟨h_step_7304, aux_sym_7098⟩ := h.aux_sym_182 3
  set V := fun ω => X ω + Q * Y ω with hV
  have aux_sym_3082 : auxDef_10189 (aux_sym_4713 (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, h_step_54936, iL, aux_sym_7517⟩ := aux_lem_16378 hi.symm aux_sym_3082 h_step_52476
  replace aux_sym_7517 := aux_sym_7517.trans h_step_4487
  obtain ⟨u₁, i₁⟩ := aux_lem_11754 (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) h_step_54936 (aux_lem_28188 iL (aux_sym_10186 _ _))
    (by aux_lem_18450)
  refine ⟨_, E', aux_lem_10183 u₁ h_step_8013 i₁, ?_, fun E hE => ?_⟩
  · refine (aux_le_lem_2945 aux_sym_7517 h_step_37805 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, aux_sym_4713, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show aux_decl_292 (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [aux_decl_292], aux_sym_7494,
    aux_eq_lem_2134 iL.symm (aux_sym_2975 _ _) (hx'.aux_sym_3123 _ h_step_8013) (hx'.eqv.aux_sym_35 h_step_8013) ((hx.eqv.aux_sym_35 h_step_54936).mono (aux_sym_10186 _ _))]
  have d₁ := dist_le_lem_357 h.aux_le_lem_2037 h.zmod_log_le_lem_15 hx.eqv (aux_lem_29449 le) h_step_54936 hi.2.1 aux_sym_3082 aux_sym_7517 (by linarith)
  have d₂ := aux_sym_3679 h.aux_le_lem_2037 h.zmod_log_le_lem_15 hx.eqv (aux_lem_29449 le) h_step_54936 hE.1
    ((aux_le_lem_2945 aux_sym_7517 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (aux_decl_921 V (x L)) (x E) (x L)]

end aux_sym_4249.aux_sym_1256.AuxNs1721
