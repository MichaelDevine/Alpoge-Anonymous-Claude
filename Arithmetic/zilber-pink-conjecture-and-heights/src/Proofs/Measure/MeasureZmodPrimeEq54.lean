module
public import Proofs.Measure.MeasureZmodEventuallyDefs9
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1721
open aux_sym_10020

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : aux_sym_25 s n C₀ p)

omit [NeZero p] in
theorem of_nnreal_lem_227 {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (aux_sym_1797 → Γ) → W.M.F}
    (hy : Eqv y) (l : ℝ≥0) {E L : aux_sym_1797 → Γ} {Q : aux_sym_1797 → Δ} (hu : AuxNs2909 (aux_sym_352 E Q)) (hL : AuxNs2909 L)
    (hi : Indep (aux_sym_352 E Q) L) :
    aux_decl_921 L (y (fun ω => E ω - L ω) ⊞₂ l • aux_sym_9505 W (aux_sym_352 E Q)) = aux_decl_243 W l y L := by
  obtain ⟨aux_sym_1326, aux_sym_4493, h_step_6371⟩ := aux_sym_3104.1 hu
  obtain ⟨uD, h_step_46790⟩ := aux_lem_11754 aux_sym_1326 (hi.mono (aux_sym_10186 E Q) (aux_lem_22342 L)) (aux_lem_22342 L)
  have aux_sym_6111 : Indep Q (aux_sym_352 L E) := (hi.symm.aux_lem_58 h_step_6371).1.symm
  have aux_sym_9992 : auxDef_10189 (fun ω => E ω - L ω) (aux_sym_352 L E) := by aux_lem_18450
  have h_step_46465 : AuxNs3846 (l • aux_sym_9505 W Q) := (aux_lem_13361 aux_sym_4493.1).smul l
  have aux_sym_3294 : aux_sym_34 Q (l • aux_sym_9505 W Q) := of_nnreal_lem_478 (aux_sym_9660 aux_sym_4493.1) l
  have aux_sym_10730 : aux_sym_34 (aux_sym_352 L E) (y fun ω => E ω - L ω) := (hy.aux_sym_35 uD).mono aux_sym_9992
  have aux_sym_9634 : aux_sym_34 (aux_sym_352 L E) (l • aux_sym_9505 W E) := of_nnreal_lem_478 ((aux_sym_9660 aux_sym_1326.1).mono (aux_sym_2975 L E)) l
  have sum : (fun ω => L ω + (E ω - L ω)) = E := funext fun ω => add_sub_cancel _ _
  rw [(aux_sym_9780 h_step_6371).1, aux_sym_7451, aux_sym_7494 (l • aux_sym_9505 W E), ← aux_eq_lem_14527 aux_sym_6111 h_step_46465 aux_sym_3294 aux_sym_10730 aux_sym_9634,
    aux_eq_lem_2134 aux_sym_6111 (aux_sym_10186 L E) h_step_46465 aux_sym_3294 (aux_sym_459 aux_sym_10730 aux_sym_9634), eq_of_nnreal_lem_159 hy l (aux_lem_10183 hL uD h_step_46790.symm),
    sum]

include h
omit [NeZero p] [W.IsDense] in
theorem of_zmod_lem_167 {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : aux_sym_1797 → ZMod q}
    {E : aux_sym_1797 → ZMod m} {Q : aux_sym_1797 → Fin (q / m)} (hX : Loc X) (hu : Loc (aux_sym_352 E Q))
    (hpr : aux_sym_297 (fun ω => aux_sym_1850 X ω ≠ aux_sym_1850 E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (aux_sym_9505 W X) (aux_sym_9505 W (aux_sym_352 E Q)) ≤ 2 * aux_sym_10288 s := by
  let f : ZMod m × Fin (q / m) → ℕ := fun e => e.1.val + m * e.2
  have lt : ∀ e, f e < q := fun e => show e.1.val + m * e.2 < q by
    nlinarith [e.1.val_lt, Nat.mul_le_mul_left m e.2.isLt, Nat.mul_div_le q m]
  have u : ∀ e, f e / m = e.2 ∧ f e % m = e.1.val := fun e =>
    (Nat.div_mod_unique (NeZero.pos m)).2 ⟨rfl, e.1.val_lt⟩
  have inj : Function.Injective f := fun e e' h => Prod.ext
    (ZMod.val_injective m (by rw [← (u e).2, h, (u e').2]))
    (Fin.ext (by rw [← (u e).1, h, (u e').1]))
  let Z : aux_sym_1797 → ZMod q := fun ω => (f (aux_sym_352 E Q ω) : ZMod q)
  have aux_sym_1626 : aux_sym_9505 W (aux_sym_352 E Q) = aux_sym_9505 W Z := by
    refine aux_eq_lem_12077 (fun ω ω' e => inj ?_) (fun ω ω' e => by simp only [Z, e])
    rw [← Nat.mod_eq_of_lt (lt _), ← Nat.mod_eq_of_lt (lt (aux_sym_352 E Q ω'))]
    exact (ZMod.natCast_eq_natCast_iff' _ _ q).1 e
  have card : ∀ Y : aux_sym_1797 → ZMod q, (Set.range Y).ncard ≤ q := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  rw [aux_sym_1626]
  refine dist_le_of_log_lem (by linarith [h.aux_sym_1946]) hX (hu.comp fun e => (f e : ZMod q)) (card X) (card Z) hq
    ((aux_le_lem_3747 fun ω aux_sym_8036 heq => aux_sym_8036 ?_).trans hpr)
  rw [← zmod_eq_lem_6 X ω, heq]; simp [Z, f, aux_sym_1850]

theorem aux_sym_9019 {T : AuxStruct14 W n s.lam s.aux_sym_36} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q]
    (hq : Real.log q ≤ s.J) (h_step_8840 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (h_step_39170 : ρ ≤ s.lam)
    {X' : aux_sym_1797 → ZMod q} {V : aux_sym_1797 → ℤ} (hX : AuxNs2909 X') (hi : Indep X' V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) (aux_sym_1714 : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : aux_sym_1797 → ZMod (p ^ n)}
    (h_step_46395 : AuxNs2909 X₀)
    (h_step_67 : aux_sym_297 (fun ω => X₀ ω ≠ aux_sym_4713 _ (aux_sym_1850 X') ω) ≤ 2 * s.J⁻¹ ^ 5) (h_step_52476 : AuxNs2909 L₀)
    (h_step_4487 : aux_sym_297 (fun ω => L₀ ω ≠ aux_sym_4713 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) :
    ∃ E₀, aux_sym_7357 s E₀ (aux_sym_1850 X') ∧ ∀ E, aux_sym_7357 s E V →
      dist (aux_decl_921 V (ρ • T.q j E₀ ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_76 X' V))) (s.aux_sym_9989 • T.G (j + 1) E) ≤
        √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨h_step_16412, h_step_1152⟩ := of_zmod_lem_109 hX hi (aux_lem_22342 V)
  have aux_sym_3082 : auxDef_10189 (aux_sym_4713 (p ^ n) V) V := by aux_lem_18450
  obtain ⟨L, h_step_54936, h_step_21413, aux_sym_1102⟩ := aux_lem_16378 h_step_1152.symm aux_sym_3082 h_step_52476
  obtain ⟨E, Q, h_step_44271, h_step_6371, pS⟩ := aux_lem_18055 hle h_step_16412 h_step_21413.symm
  have h_step_26738 : Indep (aux_sym_352 E Q) V := h_step_6371.mono (aux_lem_22342 _) (aux_sym_2975 L V)
  have aux_sym_1326 := (aux_sym_3104.1 h_step_44271).1
  obtain ⟨h_step_26637, -⟩ := aux_lem_11754 aux_sym_1326 (h_step_26738.mono (aux_sym_10186 E Q) (aux_lem_22342 V)) aux_sym_3082
  obtain ⟨uD, -⟩ := aux_lem_11754 aux_sym_1326 (h_step_6371.mono (aux_sym_10186 E Q) (aux_sym_10186 L V)) (aux_lem_22342 L)
  obtain ⟨p₄, h4⟩ := h.aux_sym_182 3; obtain ⟨p₅, h5⟩ := h.aux_sym_182 4
  have aux_sym_5952 := h.aux_le_lem_2037; have hl := h.zmod_log_le_lem_15
  have h_step_14503 : aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_76 X' V) ω ≠ aux_sym_1850 E ω + ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 5 :=
    pS.trans (by push_cast; exact h_step_8840)
  have z : (((p ^ n : ℕ) : ℤ) : ZMod (p ^ n)) = 0 := by rw [Int.cast_natCast, ZMod.natCast_self]
  refine ⟨fun ω => E ω - aux_sym_4713 (p ^ n) V ω, ⟨h_step_26637, (aux_le_lem_2945 h_step_14503 ((aux_le_lem_4354 hX hi hm).trans aux_sym_1714)
    fun ω e₁ e₂ => not_not.2 ?_).trans (by linarith)⟩, fun h_step_41180 h_step_29080 => ?_⟩
  · have e : aux_sym_1850 E ω = aux_sym_1850 X' ω + V ω - ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ) := by
      linarith [not_not.1 e₁, not_not.1 e₂]
    show E ω - ((V ω : ℤ) : ZMod (p ^ n)) = ((aux_sym_1850 X' ω : ℤ) : ZMod (p ^ n))
    rw [← zmod_eq_lem_6 E ω, e]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, z, zero_mul, sub_zero,
      add_sub_cancel_right]
  have hy : Eqv fun E' => ρ • T.q j E' := of_nnreal_lem_157 (T.fld_474 j hj).eqv ρ
  have h_step_11550 : aux_sym_34 (aux_sym_352 E Q) (s.aux_sym_9989 • aux_sym_9505 W (aux_sym_352 E Q)) := of_nnreal_lem_478 (aux_sym_9660 h_step_44271.1) _
  have aux_sym_9992 : auxDef_10189 (fun ω => E ω - L ω) (aux_sym_352 (aux_sym_352 E Q) L) := by aux_lem_18450
  have f₀ : auxDef_10189 (fun ω => E ω - aux_sym_4713 (p ^ n) V ω) (aux_sym_352 (aux_sym_352 E Q) (aux_sym_4713 (p ^ n) V)) := by aux_lem_18450
  have aux_sym_4002 := aux_sym_459 (of_nnreal_lem_320 (T.fld_474 j hj).eqv uD aux_sym_9992 ρ) (h_step_11550.mono (aux_sym_10186 _ L))
  have h_step_1771 := aux_sym_459 (of_nnreal_lem_320 (T.fld_474 j hj).eqv h_step_26637 f₀ ρ)
    (h_step_11550.mono (aux_sym_10186 _ (aux_sym_4713 (p ^ n) V)))
  have h_step_2730 : auxDef_10189 (aux_sym_4713 (p ^ n) V) (aux_sym_352 L V) := by aux_lem_18450
  have d₂ : dist (aux_decl_921 V (ρ • T.q j (fun ω => E ω - aux_sym_4713 (p ^ n) V ω) ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_352 E Q)))
      (aux_decl_243 W s.aux_sym_9989 (fun E' => ρ • T.q j E') L) ≤ ρ * (2 * 0 + 4 * aux_sym_11024 s.aux_sym_36 s.lam * aux_sym_10288 s) := by
    rw [← of_nnreal_lem_227 hy s.aux_sym_9989 h_step_44271 h_step_54936 (h_step_6371.mono (aux_lem_22342 _) (aux_sym_10186 L V)), aux_eq_lem_3573 h_step_26738 aux_sym_3082 h_step_1771,
      ← aux_eq_lem_3573 h_step_6371 h_step_2730 h_step_1771, ← aux_eq_lem_3573 h_step_6371 (aux_sym_10186 L V) aux_sym_4002]
    refine (dist_le_lem_83 _ _ _).trans ((dist_lem_17 _ _ _).trans_eq (aux_sym_10020.dist_eq_of_nnreal_lem _ _ _) |>.trans
      (mul_le_mul_of_nonneg_left
        (aux_sym_3679 aux_sym_5952 hl (T.fld_474 j hj).eqv (aux_sym_85.1 (T.aux_sym_2672 j hj)) h_step_26637 uD ?_) ρ.2))
    exact (aux_le_lem_3747 fun ω hA hB => hA (by rw [hB])).trans (aux_sym_1102.trans (by linarith))
  have d₃ : dist (aux_decl_243 W s.aux_sym_9989 (fun E' => ρ • T.q j E') L) (s.aux_sym_9989 • T.G (j + 1) L) ≤
      √(s.lam ^ 2 / ρ) := (le_abs_self _).trans (Real.abs_le_sqrt (T.nnreal_fld_2 j hj ρ hρ L h_step_54936).2)
  have h_step_41629 : aux_sym_297 (fun ω => L ω ≠ h_step_41180 ω) ≤ s.J⁻¹ ^ 3 := (aux_le_lem_2945 aux_sym_1102 h_step_29080.2
    fun ω e e' ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith)
  have h_step_25487 := (aux_sym_10020.dist_eq_of_nnreal_lem s.aux_sym_9989 (T.G (j + 1) L) (T.G (j + 1) h_step_41180)).trans_le
    (mul_le_mul_of_nonneg_left
      (aux_sym_3679 aux_sym_5952 hl (T.aux_sym_10068 (j + 1) hj).eqv (aux_lem_29449 (T.aux_sym_5971 (j + 1) hj)) h_step_54936 h_step_29080.1 h_step_41629) s.aux_sym_9989.2)
  have h_step_41891 := of_zmod_lem_167 (W := W) h hq h_step_16412.1 h_step_44271.1 (h_step_14503.trans (by linarith))
  have hl₂ : 2 ≤ s.lam := by linarith [h.aux_sym_6560, h.fld_360]
  have h_step_8977 : (s.aux_sym_9989 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have ht := h.fld_360; unfold Sc.t at ht
  have he : s.aux_sym_36 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hhi : (aux_sym_11024 s.aux_sym_36 s.lam : ℝ) ≤ 2 * s.lam := by
    rw [aux_sym_11024, Real.coe_toNNReal', aux_sym_4249.aux_sym_1256.aux_sym_231]; exact max_le (by nlinarith) (by linarith)
  have k₀ := aux_le_lem_2907 s
  have B : s.lam * aux_sym_10288 s ≤ 32⁻¹ := by nlinarith [h.aux_sym_420, mul_nonneg (by linarith : 0 ≤ s.lam) k₀]
  have C : (ρ : ℝ) * aux_sym_11024 s.aux_sym_36 s.lam * aux_sym_10288 s ≤ s.lam * (2 * s.lam) * aux_sym_10288 s :=
    mul_le_mul_of_nonneg_right (mul_le_mul h_step_39170 hhi (by positivity) (by linarith)) k₀
  refine ((dist_triangle _ _ _).trans (add_le_add ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_le_lem_83 V _ _).trans ((dist_le_lem_191 _ _ _).trans_eq
      (aux_sym_10020.dist_eq_of_nnreal_lem _ _ _))) d₂) d₃)) h_step_25487)).trans ?_
  have e₁ := mul_le_mul_of_nonneg_left h_step_41891 (by linarith : (0 : ℝ) ≤ s.lam)
  rw [h_step_8977, NNReal.coe_one]
  linarith [h.aux_sym_420]

theorem aux_sym_3228 {x x' : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} {X Y : aux_sym_1797 → ℤ} {Q : ℤ} {E' L₀ : aux_sym_1797 → ZMod (p ^ n)}
    (hx : AuxStruct273 x) (hx' : AuxStruct273 x') (le : Le x (aux_sym_9505 W)) (h_step_52476 : AuxNs2909 L₀)
    (h_step_4487 : aux_sym_297 (fun ω => L₀ ω ≠ aux_sym_4713 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (h_step_8013 : AuxNs2909 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h_step_37805 : aux_sym_297 (fun ω => E' ω ≠ aux_sym_4713 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) ∧ aux_sym_297 (fun ω => E₁ ω ≠ aux_sym_4713 _ X ω ∨ E₂ ω ≠ aux_sym_4713 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, aux_sym_7357 s E (fun ω => X ω + Q * Y ω) →
        dist (aux_decl_921 (fun ω => X ω + Q * Y ω) (x (aux_decl_292 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * aux_sym_10288 s := by
  obtain ⟨p₄, h4⟩ := h.aux_sym_182 3; obtain ⟨p₅, h5⟩ := h.aux_sym_182 4
  have aux_sym_5952 := h.aux_le_lem_2037; have hl := h.zmod_log_le_lem_15
  have aux_sym_5059 : auxDef_10189 (aux_sym_4713 (p ^ n) fun ω => X ω + Q * Y ω) fun ω => X ω + Q * Y ω := by aux_lem_18450
  obtain ⟨L, h_step_54936, h_step_30486, aux_sym_1102⟩ := aux_lem_16378 hi.symm aux_sym_5059 h_step_52476
  obtain ⟨h_step_52253, h_step_3936⟩ := aux_lem_11754 h_step_54936 (h_step_30486.mono (aux_sym_10186 _ _) (aux_lem_22342 _))
    (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) (by aux_lem_18450)
  have h_step_17223 := aux_sym_1102.trans h_step_4487
  refine ⟨fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω, E', aux_lem_10183 h_step_52253 h_step_8013 h_step_3936,
    (aux_le_lem_2945 h_step_17223 h_step_37805 fun ω e₁ e₂ => ?_).trans (by linarith), fun E hE => ?_⟩
  · simp only [aux_sym_4713, not_or, not_not, ne_eq] at e₁ e₂ ⊢
    refine ⟨?_, e₂⟩; rw [e₁, e₂]; push_cast; ring
  have h_step_43812 : aux_decl_292 (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L :=
    funext fun ω => by simp only [aux_decl_292]; ring
  rw [h_step_43812, aux_sym_7494, aux_eq_lem_2134 h_step_30486.symm (aux_sym_2975 L _) (hx'.aux_sym_3123 E' h_step_8013) (hx'.eqv.aux_sym_35 h_step_8013)
    ((hx.eqv.aux_sym_35 h_step_54936).mono (aux_sym_10186 L _))]
  have d₁ := dist_le_lem_357 aux_sym_5952 hl hx.eqv (aux_lem_29449 le) h_step_54936 hi.2.1 aux_sym_5059 h_step_17223 (by linarith)
  have d₂ := aux_sym_3679 aux_sym_5952 hl hx.eqv (aux_lem_29449 le) h_step_54936 hE.1 ((aux_le_lem_2945 h_step_17223 hE.2
    fun ω e e' => fun ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith))
  rw [dist_comm] at d₁; simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle (aux_decl_921 (fun ω => X ω + Q * Y ω) (x L)) (x L) (x E)]

end aux_sym_4249.aux_sym_1256.AuxNs1721
