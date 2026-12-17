module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886
open AuxNs6654
open scoped Nat

structure AuxStruct341 : Prop where
  aux_sym_3533 : intermediateFieldNumberFieldAlgHomDef_3
  aux_sym_3263 : intermediateFieldNumberFieldAlgHomDef_5
  form : numberFieldAlgHomDef_9
  aux_sym_4612 : intermediateFieldDerivationFinrankDef_3
  cover : mvpolyMatrixRingHomDef_25
  span : numberFieldMvpolyMatrixDef_55
  level : galoisIntermediateFieldNumberFieldDef_8
  fld_565 : auxDef_4270
  field : intermediateFieldNumberFieldMvpolyDef_23
  model : numberFieldRingHomAlgHomDef
  discriminant : auxDef_6242
  relations : intermediateFieldNumberFieldMatrixDef_5

structure AuxNs5867 : Prop where
  aux_sym_1827 : AuxNs3246
  proper : algHomDef_185
  aux_sym_5398 : AuxNs778
  aux_sym_7738 : AuxNs6232
  aux_sym_6453 : auxDef_10473
  up : AuxNs3081
  aux_sym_6812 : AuxNs4709
  aux_sym_939 : AuxNs2128
  taylor : AuxNs816
  aux_sym_1004 : AuxNs2417
  fld_1404 : auxDef_3686
  degree : AuxNs1097
  down : AuxNs4712
  aux_sym_6956 : AuxNs2476
  theta : logSqrtDef_7
  smooth : AuxNs2487
  top : auxDef_12928

theorem AuxNs585.mono {M₀ : ℕ → ℕ} {C C' : ℕ → ℕ → ℝ} (h : AuxNs585 M₀ C)
    (le : ∀ g M, C g M ≤ C' g M) : AuxNs585 M₀ C' :=
  fun g => ⟨(h g).1, fun M hM hd τ hτ L _ _ i y hy hζ hr F _ _ ρ hρ m hm hc => by
  obtain ⟨L₁, _, _, a, H⟩ := (h g).2 M hM hd τ hτ L i y hy hζ hr F ρ hρ m hm hc
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, h₀, h₁, h₂⟩ := H L' K' b hb
  exact ⟨I, h₀, h₁, h₂.trans (by linarith [le g M])⟩⟩

theorem AuxNs2072.mono {C C' : ℕ → ℕ → ℕ → ℕ} (h : AuxNs2072 C) (le : ∀ g n d, C g n d ≤ C' g n d) :
    AuxNs2072 C' := fun n K _ A hA S hS m hm => by
  obtain ⟨L₁, _, _, a, H⟩ := h n K A hA S hS m hm
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, h₀, h₁, h₂⟩ := H L' K' b hb
  exact ⟨I, h₀, h₁, h₂.trans (add_le_add le_rfl (Nat.cast_le.2 (le _ _ _)))⟩

theorem aux_lem_28438 (K : AuxStruct341) (S : AuxNs5867) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hθ : AuxNs6656.numberFieldMatrixFinrankDef_2 M₁ C₁)
    {L : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hI : auxDef_6120 L N δ b)
    (hA : ∀ (g M : ℕ) (hM : 0 < M), L g ∣ M → numberFieldMvpolyMatrixDef_4 g M hM) {C₂ : ℕ → ℕ → ℕ}
    (hC : ∀ g M, Real.log (N g M * (δ g M)! ^ (6 * g) : ℕ) - Real.log ((2 * Real.pi) ^ g * √(b g M)) ≤ C₂ g M)
    {C : ℕ → ℕ → ℕ → ℕ} (le : ∀ g n d, aux_sym_9884 M₁ (fun g => L g * L g) C₁ C₂ g n d ≤ C g n d) :
    aux_decl_789 ∧ AuxNs2072 C ∧ numberFieldRingHomAlgHomDef_6 C :=
  have aux_sym_6453 := S.aux_sym_6453 S.aux_sym_1827 S.proper S.aux_sym_5398 S.aux_sym_7738
  have smooth := S.smooth S.down (S.aux_sym_6956 K.cover K.span K.level K.field K.model S.down) K.fld_565 K.field
    K.model K.discriminant K.relations _ _ _ _ hθ ((S.theta (S.fld_1404 K.aux_sym_3533 K.aux_sym_3263 K.form S.aux_sym_6812 S.up
      (S.aux_sym_939 K.aux_sym_3533 S.aux_sym_6812) (S.aux_sym_1004 K.aux_sym_4612 (S.taylor S.aux_sym_6812))) S.degree S.down L L N δ b hI
        (fun g => (hI g).1) hA).mono hC)
  ⟨aux_sym_6453, smooth.mono le, S.top aux_sym_6453 _ (smooth.mono le)⟩

end aux_sym_5167.aux_sym_6953.AuxNs4886
