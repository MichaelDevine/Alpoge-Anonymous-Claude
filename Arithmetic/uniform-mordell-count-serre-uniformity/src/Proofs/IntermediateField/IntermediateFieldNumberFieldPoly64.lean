module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892 Finset

section Table
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def algHomEvalSumDef_5 (𝓑 : AuxNs143 k K) (e : ℕ) (a b : Fin (𝓑.m + 1)) : K :=
  (∑ l, 𝓑.dual l * algebraMap k K ((𝓑.table l b a).eval (e : k))) / (algebraMap k K (e : k) - 𝓑.t)

end Table

section Defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def matrixDef_272 (𝓑 : AuxNs143 F K) (q : 𝓑.AuxNs73 → aux_decl_252 F K) : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 F :=
  (Matrix.of fun j b => aux_sym_42 (q j) (𝓑.s b))⁻¹

def algHomSumDef_2 (𝓑 : AuxNs143 F K) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (j : 𝓑.AuxNs73) : K :=
  ∑ a, algebraMap F K (matrixDef_272 𝓑 q a j) * 𝓑.s a

def algHomSumDef_4 (𝓑 : AuxNs143 F K) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (j : 𝓑.AuxNs73) : K :=
  (∑ l, algebraMap F K (aux_sym_42 (q j) (𝓑.dual l)) * 𝓑.ω l) / (𝓑.t - algebraMap F K (aux_sym_42 (q j) 𝓑.t))

def cardProdDef_3 (𝓑 : AuxNs143 F K) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (c : F) : Prop :=
  (∃ j f, (f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ Fintype.card 𝓑.AuxNs73, ∃ a b, f = algHomEvalSumDef_5 𝓑 e a b) ∧ c = aux_sym_42 (q j) f) ∨
    (∃ a j, c = matrixDef_272 𝓑 q a j) ∨
    ∃ e ≤ Fintype.card 𝓑.AuxNs73, (∃ j, c = ((e : F) - aux_sym_42 (q j) 𝓑.t)⁻¹) ∨
      c = ∏ j, ((e : F) - aux_sym_42 (q j) 𝓑.t) ∨ c = (∏ j, ((e : F) - aux_sym_42 (q j) 𝓑.t))⁻¹

def algHomFinsetCardDef (𝓑 : AuxNs143 F K) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (Γ : Finset K) : Prop :=
  𝓑.t ∈ Γ ∧ (∀ l, 𝓑.ω l ∈ Γ ∧ 𝓑.dual l ∈ Γ) ∧ (∀ a, 𝓑.s a ∈ Γ) ∧
    (∀ j, algHomSumDef_2 𝓑 q j ∈ Γ ∧ algHomSumDef_4 𝓑 q j ∈ Γ) ∧
    (∀ e ≤ Fintype.card 𝓑.AuxNs73, ∀ a b, algHomEvalSumDef_5 𝓑 e a b ∈ Γ) ∧
    ∀ c, cardProdDef_3 𝓑 q c → algebraMap F K c ∈ Γ

end Defs

def AuxNs3640 : Prop := ∀ (L F M : Type) [Field L] [CharZero L] [Field F] [CharZero F] (N : ℕ)
  (S : AuxStruct2 F M N) (z : AuxStruct13 L F), (∀ j : ℕ, j ≤ N → (j : L)⁻¹ ∈ z.A ∧ z.val (j : L)⁻¹ = (j : F)⁻¹) →
    ∃ S' : AuxStruct2 L M N, ∀ α ρ l a, a ∈ S'.V α ρ l ↔ a ∈ z.A ∧ z.val a ∈ S.V α ρ l

def numberFieldCoeffDef_2 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (M : Type) [Fintype M] [DecidableEq M] (x : M → aux_decl_252 F K)
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (z : AuxStruct13 P.L F) (P' : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (z' : AuxStruct13 P'.L F),
    AuxNs6083 → (∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) → AuxNs2745 𝓑 q → (∀ j b, 𝓑.s b ∈ (q j).1) →
      (∀ i a, 𝓑.s a ∈ (x i).1) →
      DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim) → DerivationAlgHomStruct2 P' z' (Sum.elim q x) → ∀ (e D : ℕ) (β : M →₀ ℕ),
        (aux_sym_6637 (fun i => aux_sym_317 P' (.inr i)) (mvpolyDef_171 P' e D)).coeff β ∈ z'.A ∧
          z'.val ((aux_sym_6637 (fun i => aux_sym_317 P' (.inr i)) (mvpolyDef_171 P' e D)).coeff β) =
            (aux_sym_6637 (fun i a => aux_sym_42 (x i) (𝓑.s a)) (auxDef_13650 z (mvpolyDef_171 P e D))).coeff β

def numberFieldPolyFinsetDef_8 : Prop := ∀ G : ℕ → ℕ, aux_sym_8606 G → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : AuxNs143 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K),
    AuxNs302 𝓑 P₀ y g H → (∀ j, AuxNs5089 𝓑 y H (q j)) → AuxNs2745 𝓑 q → ∃ Γ : Finset K, Γ.card ≤ G g ∧
      (∀ f ∈ Γ, aux_sym_96 F 𝓑.t y (G (G g)) (G (G g) * (1 + H)) f) ∧ algHomFinsetCardDef 𝓑 q Γ ∧ 𝓑.m ≤ G g

def AuxNs4939 : Prop := AuxNs1781 → matrixDetFinsetDef_3 → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : AuxNs143 F K) (y : K) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (Γ : Finset K) (M : Type) [Fintype M]
  [DecidableEq M] (x : M → aux_decl_252 F K) (L : ℕ) (S : AuxStruct2 F M L) (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (z : AuxStruct13 P.L F)
  (Y : AuxNs447 P) (𝒪 : AuxNs2209 Y), (∀ j, AuxNs5089 𝓑 y H (q j)) → AuxNs2745 𝓑 q → algHomFinsetCardDef 𝓑 q Γ →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → DerivationAlgHomStruct2 P z (Sum.elim q x) → DerivFinsetCardStruct 𝓑 q x Γ S →
      ∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.auxDef_2833 l n i) ∈ z.A ∧
        z.val (𝒪.coeff (.inr i) j (Y.auxDef_2833 l n i)) ∈
          S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (16 * (𝓑.m + Fintype.card 𝓑.AuxNs73 + n + j + 4))

def auxDef_12341 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)
  (ι : Type) [DecidableEq ι] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (Y : AuxNs447 P) (e : ℕ),
    ∃ Φ : aux_sym_2892 Y e, ∀ p a b, Φ.aux_decl_420 (Y.kernel p) a b = P.x p (algHomEvalSumDef_5 𝓑 e a b)

def AuxNs2923 : Prop := AuxNs1781 → matrixDetFinsetDef_3 → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : AuxNs143 F K) (y : K) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (Γ : Finset K) (M : Type) [Fintype M]
  [DecidableEq M] (x : M → aux_decl_252 F K) (L : ℕ) (S : AuxStruct2 F M L) (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (z : AuxStruct13 P.L F)
  (Y : AuxNs447 P) (e : ℕ) (Φ : aux_sym_2892 Y e), (∀ j, AuxNs5089 𝓑 y H (q j)) → AuxNs2745 𝓑 q → algHomFinsetCardDef 𝓑 q Γ →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → DerivationAlgHomStruct2 P z (Sum.elim q x) → DerivFinsetCardStruct 𝓑 q x Γ S →
    e ≤ Fintype.card 𝓑.AuxNs73 → (∀ p a b, Φ.aux_decl_420 (Y.kernel p) a b = P.x p (algHomEvalSumDef_5 𝓑 e a b)) →
      ∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.aux_decl_420 (Y.aux_sym_308 l n) a b ∈ z.A ∧
        z.val (Φ.aux_decl_420 (Y.aux_sym_308 l n) a b) ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (16 * (𝓑.m + Fintype.card 𝓑.AuxNs73 + n + 4))

def cardCoeffDef : Prop := ∀ G : ℕ → ℕ, aux_sym_8606 G → powerSeriesCardCoeffDef G → powerSeriesCoeffDef → matrixDetFinsetDef_3 → mvpolyCardCoeffDef_3 →
  mvpolyCoeffDef_6 → mvpolyPowerSeriesMatrixDef_2 → AuxNs5988 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (𝓑 : AuxNs143 k K) (M : Type) [Fintype M] [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (Y : AuxNs447 P)
  (𝒪 : AuxNs2209 Y) (e : ℕ) (Φ : aux_sym_2892 Y e) (Φ₀ : aux_sym_2892 Y 0) (c k' D L : ℕ) (S : AuxStruct2 P.L M L),
    G^[2] (Fintype.card M + 𝓑.m + k') ≤ D → 4 * D ≤ L →
    (∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.auxDef_2833 l n i) ∈
      S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (c + 16 * (n + j))) →
    (∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.aux_decl_420 (Y.aux_sym_308 l n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) ∧
      Φ₀.aux_decl_420 (Y.aux_sym_308 l n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n)) →
    (∀ i, (P.x (.inr i) 𝓑.t - (e : P.L))⁻¹ ∈ S.V (Pi.single i 1) 0 0 ∧
      (P.x (.inr i) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0 0) →
    aux_decl_270 P e / aux_decl_270 P 0 ∈ S.V 0 2 c → aux_decl_270 P 0 / aux_decl_270 P e ∈ S.V 0 2 c → ∀ β : M →₀ ℕ,
      (aux_sym_6637 (fun i => aux_sym_317 P (.inr i)) (mvpolyDef_171 P e D)).coeff β ∈
        S.V (fun i => β i) ((D : ℝ) ^ 2 / (k' + 1)) (G^[3] (c + Fintype.card M + 𝓑.m + D))

def AuxNs6534 : Prop := AuxNs1781 → AuxNs3640 → numberFieldCoeffDef_2 → numberFieldPolyFinsetDef_8 →
  AuxNs4939 → auxDef_12341 → AuxNs2923 → cardCoeffDef → auxDef_984

end AuxNs3019.AuxNs6255
