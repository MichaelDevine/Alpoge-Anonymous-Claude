module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation44

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2655
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem of_mvpoly_lem_120 {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hρ : AuxNs70 ρ) (hσ : AuxNs70 σ) :
    AuxNs70 (Sum.elim ρ σ) := by
  rintro (i | i)
  exacts [hρ i, hσ i]

def aux_decl_105 (ω : AuxNs3590 ρ) (σ : ι' → MvPolynomial (Fin (r + 1)) k) : AuxNs3590 (Sum.elim ρ σ) where
  M := ω.M
  g := ω.g
  c := ω.c
  Λ := ω.Λ
  homogeneous := ω.homogeneous
  unit L _ _ x hx := ω.unit L x fun i => hx (Sum.inl i)
  aux_sym_931 L _ _ x hx := ω.aux_sym_931 L x fun i => hx (Sum.inl i)
  glue L _ _ x y hxy := ω.glue L x y ⟨hxy.1, fun i => hxy.2 (Sum.inl i)⟩

theorem of_mvpoly_lem_344 {ω : AuxNs3590 ρ} {σ : ι' → MvPolynomial (Fin (r + 1)) k} {o : Fin (r + 1)}
    {L : Type} [Field L] [Algebra k L] {x : Fin (r + 1) → L} (h : (aux_decl_105 ω σ).auxDef_5983 o x) : ω.auxDef_5983 o x :=
  ⟨h.1, h.2.1, fun i => h.2.2 (Sum.inl i)⟩

theorem of_mvpoly_lem_158 {ω : AuxNs3590 ρ} (σ : ι' → MvPolynomial (Fin (r + 1)) k) (h : ω.aux_decl_392) :
    (aux_decl_105 ω σ).aux_decl_392 :=
  fun L _ _ o x hx D hD => h L o x (of_mvpoly_lem_344 hx) D hD

theorem aux_lem_31560 {ω : AuxNs3590 ρ} (σ : ι' → MvPolynomial (Fin (r + 1)) k) (h : ω.aux_sym_223) :
    (aux_decl_105 ω σ).aux_sym_223 :=
  fun L _ _ o x hx a D D' => h L o x (of_mvpoly_lem_344 hx) a D D'

theorem of_number_field_mvpoly_lem_24 [NumberField k] {g : ℕ} {θ : k} [Fintype ι] [Fintype ι'] {ω : AuxNs3590 ρ}
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (h : AuxNs4373 g θ ρ ω)
    (hcard : Fintype.card ι + Fintype.card ι' ≤ g) (hσ : ∀ i, AuxNs302 g θ (σ i)) :
    AuxNs4373 g θ (Sum.elim ρ σ) (aux_decl_105 ω σ) := by
  obtain ⟨h1, h2, -, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := h
  refine ⟨h1, h2, by rwa [Fintype.card_sum], h4, h5, aux_sym_10106, ?_, h_step_21241⟩
  rintro (i | i)
  exacts [h7 i, hσ i]

end AuxNs3019.AuxNs3294.AuxNs2655
