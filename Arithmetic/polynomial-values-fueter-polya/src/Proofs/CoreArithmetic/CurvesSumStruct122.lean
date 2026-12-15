module
public import Proofs.CoreArithmetic.CurvesCoreArithmeticStruct344

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

def SumStruct122 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : points_2 F K),
    Sized2 𝓑 P₀ y g H → WittSubspaceSystemNs 𝓑 y H O → ∀ v : Fin (𝓑.m + 1) → F,
      (∀ l l', v l * value_2 O (𝓑.ω l') + value_2 O (𝓑.ω l) * v l' =
        ∑ a, (𝓑.table l l' a).eval (value_2 O 𝓑.t) * v a) → v = 0

def CoreArithmeticStruct124 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : points_2 F K),
    Sized2 𝓑 P₀ y g H → WittSubspaceSystemNs 𝓑 y H O → ∀ l (k : ℕ),
      ht (value_2 O (𝓑.D^[k] (𝓑.ω l)) / k.factorial) ≤ G (g + k) * (1 + H)

def CardStruct84 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ)
  (q : 𝓑.WittSubspaceNs16 → points_2 F K) (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (z : CoreArithmeticNs62 P.L F),
    Sized2 𝓑 P₀ y g H → (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) → SchemesCurvesNs390 𝓑 q →
    ArtinGaloisStruct94 P z (Sum.elim q Empty.elim) → ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ w : List 𝓑.WittSubspaceNs16,
      w.foldr (fun a f => cont_has_deriv_mem_of_compact_lem P a f) (deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0) ∈ z.A ∧
        ht (z.val (w.foldr (fun a f => cont_has_deriv_mem_of_compact_lem P a f) (deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0))) ≤
          G (g + w.length) * (1 + H)

def CardCoeffStruct6 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ)
  (q : 𝓑.WittSubspaceNs16 → points_2 F K) (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (z : CoreArithmeticNs62 P.L F),
    Sized2 𝓑 P₀ y g H → (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) → SchemesCurvesNs390 𝓑 q →
    ArtinGaloisStruct94 P z (Sum.elim q Empty.elim) → ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ m : ℕ,
      (∀ β, (absDef_358 P (deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0) m).coeff β ∈ z.A ∧
        ht (z.val ((absDef_358 P (deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0) m).coeff β)) ≤ G (g + m) * (1 + H)) ∧
      (absDef_358 P (deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0) m).support.card ≤ (m + 1) ^ g

def IsCoreArithmeticEqPred1568 : Prop := SchemesCurvesNs258 → SumStruct122

def IsCoreArithmeticEqPred2122 : Prop :=
  SchemesCurvesNs258 → SumStruct122 → ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → CoreArithmeticStruct124 (G^[3])

def IsCoreArithmeticEqPred1892 : Prop :=
  SchemesCurvesNs258 → ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → CoreArithmeticStruct124 G → CoreArithmeticStruct344 (G^[3])

def IsCoreArithmeticEqPred2868 : Prop :=
  SchemesCurvesNs258 → ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → CoreArithmeticStruct344 G → CardStruct84 (G^[3])

def IsCoreArithmeticEqPred470 : Prop :=
  ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → CardStruct84 G → CardCoeffStruct6 (G^[3])

def IsCoreArithmeticEqPred1088 : Prop :=
  SchemesCurvesNs258 → ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → CardCoeffStruct6 G → CardCoeffStruct (G^[3])

def IsCoreArithmeticEqPred120 : Prop :=
  IsCoreArithmeticEqPred1568 → IsCoreArithmeticEqPred2122 → IsCoreArithmeticEqPred1892 → IsCoreArithmeticEqPred1210

def IsCoreArithmeticEqPred2430 : Prop :=
  IsCoreArithmeticEqPred2868 → IsCoreArithmeticEqPred470 → IsCoreArithmeticEqPred1088 → IsCoreArithmeticEqPred2120

end Corollaries.Curves
