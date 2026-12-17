module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly96
public import Proofs.NumberField.NumberFieldPolyCard

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

def AuxNs1706 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : AuxNs143 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K),
    AuxNs302 𝓑 P₀ y g H → (∀ j, AuxNs5089 𝓑 y H (q j)) → AuxNs2745 𝓑 q →
      ∃ S : Finset F, S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
        ∀ w : AbsoluteValue F ℝ, IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) →
          (∀ j b (k : ℕ), w (aux_sym_42 (q j) (𝓑.D^[k] (𝓑.s b))) ≤ 1) ∧ (∀ j, w (aux_sym_42 (q j) 𝓑.t) ≤ 1) ∧
          (∀ j, ∀ e ≤ Fintype.card 𝓑.AuxNs73, w (((e : ℕ) : F) - aux_sym_42 (q j) 𝓑.t)⁻¹ ≤ 1) ∧
          w ((Matrix.of fun j b => aux_sym_42 (q j) (𝓑.s b)).det)⁻¹ ≤ 1

def numberFieldMatrixDetDef_27 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (y : K) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty))
  (z : AuxStruct13 P.L F) (w : AbsoluteValue F ℝ) (L : ℕ), (∀ j, AuxNs5089 𝓑 y H (q j)) → AuxNs2745 𝓑 q →
    DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim) → IsNonarchimedean w → w (L.factorial : F) = 1 →
    (∀ j b (k : ℕ), w (aux_sym_42 (q j) (𝓑.D^[k] (𝓑.s b))) ≤ 1) → (∀ j, w (aux_sym_42 (q j) 𝓑.t) ≤ 1) →
    (∀ j, ∀ e ≤ Fintype.card 𝓑.AuxNs73, w (((e : ℕ) : F) - aux_sym_42 (q j) 𝓑.t)⁻¹ ≤ 1) →
    w ((Matrix.of fun j b => aux_sym_42 (q j) (𝓑.s b)).det)⁻¹ ≤ 1 →
      ∀ e ≤ Fintype.card 𝓑.AuxNs73, ∀ (D : ℕ) β, 4 * D ≤ L →
        w ((auxDef_13650 z (mvpolyDef_171 P e D)).coeff β) ≤ 1

def auxDef_8960 : Prop :=
  AuxNs1781 → numberFieldPolyEvalDef_5 → ∀ G G' : ℕ → ℕ, Lift G G' → auxDef_8623 G → AuxNs1706 G'

def auxDef_1164 : Prop :=
  auxDef_7413 → auxDef_8960 → numberFieldMatrixDetDef_27 → auxDef_577

end AuxNs3019.AuxNs6255
