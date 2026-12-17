import Proofs.Measure.MeasureMvpolyTrace

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.aux_sym_3844
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_384)

section AuxNs3904
variable {L : Type} [aux_sym_7861 L]

private theorem aux_le_lem_7850 (a a' b b' : L) :
    AuxStruct315.aux_decl_247 (a ⊔ b) (a' ⊔ b') ≤ AuxStruct315.aux_decl_247 a a' + AuxStruct315.aux_decl_247 b b' := by
  have h := AuxStruct315.aux_le_lem_9554 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [AuxStruct315.aux_le_lem_7107 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), AuxStruct315.aux_le_lem_9554 a a' b]

private theorem aux_le_lem_2142 (a a' b b' : L) :
    AuxStruct315.aux_decl_247 (a ⊓ b) (a' ⊓ b') ≤ AuxStruct315.aux_decl_247 a a' + AuxStruct315.aux_decl_247 b b' := by
  have h := AuxStruct315.aux_le_lem_9678 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [AuxStruct315.aux_le_lem_7107 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), AuxStruct315.aux_le_lem_9678 a a' b]

private theorem aux_eq_lem_6631 {a b : L} (h : b ≤ a) : AuxStruct315.aux_decl_247 a b = AuxStruct315.rel a b := by
  rw [AuxStruct315.aux_eq_lem_3486, AuxStruct315.aux_sym_7315 h, add_zero]

end AuxNs3904

theorem aux_lem_7242 : auxDef_11583 := by
  intro _ len aux_sym_3399 aux_sym_3679 p _ ι _ _ dep n a e σ S K hK
  obtain ⟨hK0, h_step_9791, -⟩ := aux_sym_3399 p ι dep n a e σ S
  have hb : (1 : ℝ) ≤ Fintype.card (aux_sym_384 dep) := by exact_mod_cast S.sizes.blocks
  have hσ : 0 < σ := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
    have ha : (3 : ℝ) ≤ a := S.sizes.tail.1
    have he : 0 < e := S.sizes.aux_sym_10411.1
    refine lt_of_lt_of_le ?_ S.sizes.aux_sym_9646
    have : (0 : ℝ) < Fintype.card (aux_sym_384 dep) := by linarith
    have : (0 : ℝ) < n := by linarith
    have : (0 : ℝ) < a := by linarith
    positivity
  set P := aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ
  set b : ℝ := (Fintype.card (aux_sym_384 dep) : ℝ)
  set η : ℝ := 1 / (4 * σ)
  set e₀ : ℝ := (18 / 5 * b + 3 / 4) / σ
  have hη : 0 ≤ η := by positivity
  have he₀ : 0 ≤ e₀ := by positivity
  have h_step_49348 : ∀ aux_sym_8053 aux_sym_9860, S.X.AuxStruct4 P ≤ aux_sym_8053 → S.X.AuxStruct4 P ≤ aux_sym_9860 → aux_sym_8053 ≤ S.X.M P → aux_sym_9860 ≤ S.X.M P →
      AuxStruct315.rel (S.Z.L.lift (aux_sym_8053 ⊔ aux_sym_9860)) (S.Z.L.lift aux_sym_8053 ⊔ S.Z.L.lift aux_sym_9860) ≤ 2 * η :=
    fun aux_sym_8053 aux_sym_9860 hx hy h_step_42628 h_step_9341 =>
    ((len p (aux_sym_384 dep) _ S.Ω S.Z.N _ η _ S.X.toAuxStruct92 P S.Z.G (auxDef_8919 p) S.Z.L aux_sym_8053 aux_sym_9860 h_step_42628).1
      (hK0.trans hx) (hK0.trans hy) h_step_9341).2
  have key : ∀ x : aux_sym_7815 (AuxNs4792 ι (ι → ℤ)), x.AuxNs366 AuxNs331 →
      (S.X.AuxStruct4 P ≤ x.eval (aux_sym_2394 S.X.toAuxStruct92 P) ∧ x.eval (aux_sym_2394 S.X.toAuxStruct92 P) ≤ S.X.M P) ∧
      x.eval S.Z.aux_decl_200 ≤ S.Z.L.lift (x.eval (aux_sym_2394 S.X.toAuxStruct92 P)) ∧
      AuxStruct315.aux_decl_247 (S.Z.L.lift (x.eval (aux_sym_2394 S.X.toAuxStruct92 P))) (x.eval S.Z.aux_decl_200) + 2 * η ≤
        (e₀ + 2 * η) * aux_decl_877 x := by
    intro x hx
    induction x with
    | atom l =>
      have hl : S.X.AuxStruct4 P ≤ aux_sym_2394 S.X.toAuxStruct92 P l ∧ aux_sym_2394 S.X.toAuxStruct92 P l ≤ S.X.M P := by
        cases l <;> exact ⟨le_sup_right, sup_le inf_le_left h_step_9791⟩
      refine ⟨hl, ?_⟩
      cases l with
      | t z T θ =>
        obtain ⟨hle, hrel⟩ := aux_sym_3679 p ι dep n a e σ S z T θ hx
        refine ⟨hle, ?_⟩
        simp only [aux_sym_7815.eval, aux_decl_877, Nat.cast_one, mul_one]
        rw [aux_eq_lem_6631 hle]
        linarith
      | c ω γ =>
        refine ⟨le_rfl, ?_⟩
        simp only [aux_sym_7815.eval, aux_decl_877, Nat.cast_one, mul_one]
        rw [show S.Z.aux_decl_200 (.c ω γ) = S.Z.L.lift (aux_sym_2394 S.X.toAuxStruct92 P (.c ω γ)) from rfl,
          aux_eq_lem_6631 le_rfl, AuxStruct315.aux_sym_7315 le_rfl]
        linarith
    | sup x y ihx ihy =>
      obtain ⟨⟨h_step_14987, h_step_42628⟩, h_step_54988, aux_sym_3501⟩ := ihx hx.1
      obtain ⟨⟨h_step_50158, h_step_9341⟩, h_step_28654, aux_sym_8322⟩ := ihy hx.2
      have hmono : S.Z.L.lift (x.eval (aux_sym_2394 S.X.toAuxStruct92 P)) ⊔
          S.Z.L.lift (y.eval (aux_sym_2394 S.X.toAuxStruct92 P)) ≤
          S.Z.L.lift (x.eval (aux_sym_2394 S.X.toAuxStruct92 P) ⊔ y.eval (aux_sym_2394 S.X.toAuxStruct92 P)) :=
        sup_le (S.Z.L.mono le_sup_left) (S.Z.L.mono le_sup_right)
      refine ⟨⟨h_step_14987.trans le_sup_left, sup_le h_step_42628 h_step_9341⟩, (sup_le_sup h_step_54988 h_step_28654).trans hmono, ?_⟩
      have h₁ := h_step_49348 _ _ h_step_14987 h_step_50158 h_step_42628 h_step_9341
      rw [← aux_eq_lem_6631 hmono] at h₁
      have h₂ := aux_le_lem_7850 (S.Z.L.lift (x.eval (aux_sym_2394 S.X.toAuxStruct92 P))) (x.eval S.Z.aux_decl_200)
        (S.Z.L.lift (y.eval (aux_sym_2394 S.X.toAuxStruct92 P))) (y.eval S.Z.aux_decl_200)
      have h₃ := AuxStruct315.aux_le_lem_7107
        (S.Z.L.lift (x.eval (aux_sym_2394 S.X.toAuxStruct92 P) ⊔ y.eval (aux_sym_2394 S.X.toAuxStruct92 P)))
        (S.Z.L.lift (x.eval (aux_sym_2394 S.X.toAuxStruct92 P)) ⊔ S.Z.L.lift (y.eval (aux_sym_2394 S.X.toAuxStruct92 P)))
        (x.eval S.Z.aux_decl_200 ⊔ y.eval S.Z.aux_decl_200)
      simp only [aux_sym_7815.eval, aux_decl_877, Nat.cast_add]
      linarith
    | inf x y ihx ihy =>
      obtain ⟨⟨h_step_14987, h_step_42628⟩, h_step_54988, aux_sym_3501⟩ := ihx hx.1
      obtain ⟨⟨h_step_50158, h_step_9341⟩, h_step_28654, aux_sym_8322⟩ := ihy hx.2
      have hinf := S.Z.L.lift_inf (x.eval (aux_sym_2394 S.X.toAuxStruct92 P)) (y.eval (aux_sym_2394 S.X.toAuxStruct92 P))
        (hK0.trans h_step_50158)
      refine ⟨⟨le_inf h_step_14987 h_step_50158, inf_le_left.trans h_step_42628⟩, ?_, ?_⟩
      · simp only [aux_sym_7815.eval]
        rw [hinf]
        exact inf_le_inf h_step_54988 h_step_28654
      · have h₂ := aux_le_lem_2142 (S.Z.L.lift (x.eval (aux_sym_2394 S.X.toAuxStruct92 P))) (x.eval S.Z.aux_decl_200)
          (S.Z.L.lift (y.eval (aux_sym_2394 S.X.toAuxStruct92 P))) (y.eval S.Z.aux_decl_200)
        simp only [aux_sym_7815.eval, aux_decl_877, Nat.cast_add]
        rw [hinf]
        linarith
  obtain ⟨hmem, hle, hd⟩ := key K hK
  refine ⟨hmem, hle, ?_⟩
  have hw : (e₀ + 2 * η) * aux_decl_877 K ≤ aux_decl_877 K * (5 * b / σ) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h : (18 / 5 * b + 3 / 4) / σ + 2 * (1 / (4 * σ)) = (18 / 5 * b + 5 / 4) / σ := by
      field_simp
      ring
    simp only [e₀, η]
    rw [h]
    exact (div_le_div_iff_of_pos_right hσ).2 (by linarith)
  rw [← aux_eq_lem_6631 hle]
  linarith

end aux_sym_5167.AuxNs6095
