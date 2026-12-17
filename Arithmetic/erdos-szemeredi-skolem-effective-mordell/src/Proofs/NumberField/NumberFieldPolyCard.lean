module
public import Proofs.NumberField.NumberFieldPoly6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

def numberFieldPolyEvalDef_5 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : aux_decl_252 F K),
    AuxNs302 𝓑 P₀ y g H → AuxNs5089 𝓑 y H O → ∀ v : Fin (𝓑.m + 1) → F,
      (∀ l l', v l * aux_sym_42 O (𝓑.ω l') + aux_sym_42 O (𝓑.ω l) * v l' =
        ∑ a, (𝓑.table l l' a).eval (aux_sym_42 O 𝓑.t) * v a) → v = 0

def numberFieldPolyDef_2 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : AuxNs143 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : aux_decl_252 F K),
    AuxNs302 𝓑 P₀ y g H → AuxNs5089 𝓑 y H O → ∀ l (k : ℕ),
      ht (aux_sym_42 O (𝓑.D^[k] (𝓑.ω l)) / k.factorial) ≤ G (g + k) * (1 + H)

def numberFieldPolyCardDef_4 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : AuxNs143 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ)
  (q : 𝓑.AuxNs73 → aux_decl_252 F K) (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (z : AuxStruct13 P.L F),
    AuxNs302 𝓑 P₀ y g H → (∀ j, AuxNs5089 𝓑 y H (q j)) → AuxNs2745 𝓑 q →
    DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim) → ∀ e ≤ Fintype.card 𝓑.AuxNs73, ∀ w : List 𝓑.AuxNs73,
      w.foldr (fun a f => aux_decl_104 P a f) (aux_decl_270 P e / aux_decl_270 P 0) ∈ z.A ∧
        ht (z.val (w.foldr (fun a f => aux_decl_104 P a f) (aux_decl_270 P e / aux_decl_270 P 0))) ≤
          G (g + w.length) * (1 + H)

def numberFieldPolyCardDef_7 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : AuxNs143 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ)
  (q : 𝓑.AuxNs73 → aux_decl_252 F K) (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (z : AuxStruct13 P.L F),
    AuxNs302 𝓑 P₀ y g H → (∀ j, AuxNs5089 𝓑 y H (q j)) → AuxNs2745 𝓑 q →
    DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim) → ∀ e ≤ Fintype.card 𝓑.AuxNs73, ∀ m : ℕ,
      (∀ β, (auxDef_8631 P (aux_decl_270 P e / aux_decl_270 P 0) m).coeff β ∈ z.A ∧
        ht (z.val ((auxDef_8631 P (aux_decl_270 P e / aux_decl_270 P 0) m).coeff β)) ≤ G (g + m) * (1 + H)) ∧
      (auxDef_8631 P (aux_decl_270 P e / aux_decl_270 P 0) m).support.card ≤ (m + 1) ^ g

def auxDef_7413 : Prop := AuxNs1781 → numberFieldPolyEvalDef_5

def auxDef_10103 : Prop :=
  AuxNs1781 → numberFieldPolyEvalDef_5 → ∀ G : ℕ → ℕ, aux_sym_8606 G → numberFieldPolyDef_2 (G^[3])

def auxDef_8922 : Prop :=
  AuxNs1781 → ∀ G : ℕ → ℕ, aux_sym_8606 G → numberFieldPolyDef_2 G → numberFieldPolyDef_12 (G^[3])

def auxDef_13365 : Prop :=
  AuxNs1781 → ∀ G : ℕ → ℕ, aux_sym_8606 G → numberFieldPolyDef_12 G → numberFieldPolyCardDef_4 (G^[3])

def auxDef_2259 : Prop :=
  ∀ G : ℕ → ℕ, aux_sym_8606 G → numberFieldPolyCardDef_4 G → numberFieldPolyCardDef_7 (G^[3])

def auxDef_5170 : Prop :=
  AuxNs1781 → ∀ G : ℕ → ℕ, aux_sym_8606 G → numberFieldPolyCardDef_7 G → numberFieldPolyCardDef_3 (G^[3])

def auxDef_770 : Prop :=
  auxDef_7413 → auxDef_10103 → auxDef_8922 → auxDef_5717

def auxDef_11411 : Prop :=
  auxDef_13365 → auxDef_2259 → auxDef_5170 → auxDef_10077

end AuxNs3019.AuxNs6255
