module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128 Finset

section Table
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def matrixSumDef_28 (𝓑 : CombinatoricsGraphNs10 k K) (e : ℕ) (a b : Fin (𝓑.m + 1)) : K :=
  (∑ l, 𝓑.dual l * algebraMap k K ((𝓑.table l b a).eval (e : k))) / (algebraMap k K (e : k) - 𝓑.t)

end Table

section Defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def matrixDef_728 (𝓑 : CombinatoricsGraphNs10 F K) (q : 𝓑.WittSubspaceNs16 → points_2 F K) : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 F :=
  (Matrix.of fun j b => value_2 (q j) (𝓑.s b))⁻¹

def sumDef_262 (𝓑 : CombinatoricsGraphNs10 F K) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (j : 𝓑.WittSubspaceNs16) : K :=
  ∑ a, algebraMap F K (matrixDef_728 𝓑 q a j) * 𝓑.s a

def sumDef_316 (𝓑 : CombinatoricsGraphNs10 F K) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (j : 𝓑.WittSubspaceNs16) : K :=
  (∑ l, algebraMap F K (value_2 (q j) (𝓑.dual l)) * 𝓑.ω l) / (𝓑.t - algebraMap F K (value_2 (q j) 𝓑.t))

def IsCardProdExistsPred10 (𝓑 : CombinatoricsGraphNs10 F K) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (c : F) : Prop :=
  (∃ j f, (f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∃ a b, f = matrixSumDef_28 𝓑 e a b) ∧ c = value_2 (q j) f) ∨
    (∃ a j, c = matrixDef_728 𝓑 q a j) ∨
    ∃ e ≤ Fintype.card 𝓑.WittSubspaceNs16, (∃ j, c = ((e : F) - value_2 (q j) 𝓑.t)⁻¹) ∨
      c = ∏ j, ((e : F) - value_2 (q j) 𝓑.t) ∨ c = (∏ j, ((e : F) - value_2 (q j) 𝓑.t))⁻¹

def IsCardLePred38 (𝓑 : CombinatoricsGraphNs10 F K) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (Γ : Finset K) : Prop :=
  𝓑.t ∈ Γ ∧ (∀ l, 𝓑.ω l ∈ Γ ∧ 𝓑.dual l ∈ Γ) ∧ (∀ a, 𝓑.s a ∈ Γ) ∧
    (∀ j, sumDef_262 𝓑 q j ∈ Γ ∧ sumDef_316 𝓑 q j ∈ Γ) ∧
    (∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ a b, matrixSumDef_28 𝓑 e a b ∈ Γ) ∧
    ∀ c, IsCardProdExistsPred10 𝓑 q c → algebraMap F K c ∈ Γ

end Defs

def CoreArithmeticNs2108 : Prop := ∀ (L F M : Type) [Field L] [CharZero L] [Field F] [CharZero F] (N : ℕ)
  (S : IsSubadditiveTensorNorm F M N) (z : CoreArithmeticNs62 L F), (∀ j : ℕ, j ≤ N → (j : L)⁻¹ ∈ z.A ∧ z.val (j : L)⁻¹ = (j : F)⁻¹) →
    ∃ S' : IsSubadditiveTensorNorm L M N, ∀ α ρ l a, a ∈ S'.V α ρ l ↔ a ∈ z.A ∧ z.val a ∈ S.V α ρ l

def ArtinGaloisStruct144 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (M : Type) [Fintype M] [DecidableEq M] (x : M → points_2 F K)
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (z : CoreArithmeticNs62 P.L F) (P' : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (z' : CoreArithmeticNs62 P'.L F),
    ArtinGaloisInjectiveNs2 → (∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) → SchemesCurvesNs390 𝓑 q → (∀ j b, 𝓑.s b ∈ (q j).1) →
      (∀ i a, 𝓑.s a ∈ (x i).1) →
      ArtinGaloisStruct94 P z (Sum.elim q Empty.elim) → ArtinGaloisStruct94 P' z' (Sum.elim q x) → ∀ (e D : ℕ) (β : M →₀ ℕ),
        (mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P' (.inr i)) (mvpolyPolyDef_744 P' e D)).coeff β ∈ z'.A ∧
          z'.val ((mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P' (.inr i)) (mvpolyPolyDef_744 P' e D)).coeff β) =
            (mvpolyPolyDerivDef_50 (fun i a => value_2 (x i) (𝓑.s a)) (absZmodDef_42 z (mvpolyPolyDef_744 P e D))).coeff β

def IsCardExistsPred102 : Prop := ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K),
    Sized2 𝓑 P₀ y g H → (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) → SchemesCurvesNs390 𝓑 q → ∃ Γ : Finset K, Γ.card ≤ G g ∧
      (∀ f ∈ Γ, CoreArithmeticNs42 F 𝓑.t y (G (G g)) (G (G g) * (1 + H)) f) ∧ IsCardLePred38 𝓑 q Γ ∧ 𝓑.m ≤ G g

def ArtinGaloisLeibnizNs2 : Prop := SchemesCurvesNs258 → MatrixDetCardStruct6 → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K) (y : K) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (Γ : Finset K) (M : Type) [Fintype M]
  [DecidableEq M] (x : M → points_2 F K) (L : ℕ) (S : IsSubadditiveTensorNorm F M L) (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (z : CoreArithmeticNs62 P.L F)
  (Y : ArtinGaloisDefsNs P) (𝒪 : WittSubspaceNs360 Y), (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) → SchemesCurvesNs390 𝓑 q → IsCardLePred38 𝓑 q Γ →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → ArtinGaloisStruct94 P z (Sum.elim q x) → ArtinGaloisStruct170 𝓑 q x Γ S →
      ∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.artinGaloisDef_366 l n i) ∈ z.A ∧
        z.val (𝒪.coeff (.inr i) j (Y.artinGaloisDef_366 l n i)) ∈
          S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (16 * (𝓑.m + Fintype.card 𝓑.WittSubspaceNs16 + n + j + 4))

def ArtinGaloisStruct572 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)
  (ι : Type) [DecidableEq ι] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (Y : ArtinGaloisDefsNs P) (e : ℕ),
    ∃ Φ : CoreArithmeticNs1128 Y e, ∀ p a b, Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.kernel p) a b = P.x p (matrixSumDef_28 𝓑 e a b)

def ArtinGaloisPullbackNs : Prop := SchemesCurvesNs258 → MatrixDetCardStruct6 → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K) (y : K) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (Γ : Finset K) (M : Type) [Fintype M]
  [DecidableEq M] (x : M → points_2 F K) (L : ℕ) (S : IsSubadditiveTensorNorm F M L) (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (z : CoreArithmeticNs62 P.L F)
  (Y : ArtinGaloisDefsNs P) (e : ℕ) (Φ : CoreArithmeticNs1128 Y e), (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) → SchemesCurvesNs390 𝓑 q → IsCardLePred38 𝓑 q Γ →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → ArtinGaloisStruct94 P z (Sum.elim q x) → ArtinGaloisStruct170 𝓑 q x Γ S →
    e ≤ Fintype.card 𝓑.WittSubspaceNs16 → (∀ p a b, Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.kernel p) a b = P.x p (matrixSumDef_28 𝓑 e a b)) →
      ∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.artin_galois_exists_lem_16 l n) a b ∈ z.A ∧
        z.val (Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.artin_galois_exists_lem_16 l n) a b) ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (16 * (𝓑.m + Fintype.card 𝓑.WittSubspaceNs16 + n + 4))

def IsCardLePred24 : Prop := ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → CardStruct112 G → CoeffStruct → MatrixDetCardStruct6 → MvpolyPolyCardStruct24 →
  MvpolyPolyCoeffStruct24 → MvpolyPolyMatrixStruct12 → MatrixLinearFlowNs → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (𝓑 : CombinatoricsGraphNs10 k K) (M : Type) [Fintype M] [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (Y : ArtinGaloisDefsNs P)
  (𝒪 : WittSubspaceNs360 Y) (e : ℕ) (Φ : CoreArithmeticNs1128 Y e) (Φ₀ : CoreArithmeticNs1128 Y 0) (c k' D L : ℕ) (S : IsSubadditiveTensorNorm P.L M L),
    G^[2] (Fintype.card M + 𝓑.m + k') ≤ D → 4 * D ≤ L →
    (∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.artinGaloisDef_366 l n i) ∈
      S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (c + 16 * (n + j))) →
    (∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.artin_galois_exists_lem_16 l n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) ∧
      Φ₀.combinatorics_graph_ne_zero_of_fin_place_lem (Y.artin_galois_exists_lem_16 l n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n)) →
    (∀ i, (P.x (.inr i) 𝓑.t - (e : P.L))⁻¹ ∈ S.V (Pi.single i 1) 0 0 ∧
      (P.x (.inr i) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0 0) →
    deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0 ∈ S.V 0 2 c → deriv_eq_lem_12 P 0 / deriv_eq_lem_12 P e ∈ S.V 0 2 c → ∀ β : M →₀ ℕ,
      (mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P (.inr i)) (mvpolyPolyDef_744 P e D)).coeff β ∈
        S.V (fun i => β i) ((D : ℝ) ^ 2 / (k' + 1)) (G^[3] (c + Fintype.card M + 𝓑.m + D))

def ArtinGaloisBoundsNs8 : Prop := SchemesCurvesNs258 → CoreArithmeticNs2108 → ArtinGaloisStruct144 → IsCardExistsPred102 →
  ArtinGaloisLeibnizNs2 → ArtinGaloisStruct572 → ArtinGaloisPullbackNs → IsCardLePred24 → IsArtinGaloisEqPred116

end Corollaries.Curves
