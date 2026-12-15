module
public import Proofs.AbelianHeights.AbcStatementNaturalRadical
public import Proofs.AbelianHeights.CorollariesNumberFieldProd90
public import Proofs.ArtinGalois.CorollariesFieldCoeffSum4

@[expose] public section

namespace Corollaries

open AbcStatement Real Filter Topology WeierstrassCurve

def abelianHeightsDef_798 (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

def wittSubspaceDef_222 (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

noncomputable def logAbsDef (A B : ℤ) : ℝ :=
  Real.log (max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2)

abbrev WittSubspaceStruct44 (A B : ℤ) : Type := (abelianHeightsDef_798 A B).toAffine.Point

noncomputable def logHeightDef_4 {A B : ℤ} (P : WittSubspaceStruct44 A B) : ℝ :=
  limUnder atTop (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m)

def IsAbsPropPred58 {A B : ℤ} : WittSubspaceStruct44 A B → Prop
  | .zero => False
  | .some x _ _ => ∃ n : ℤ, x = n

def IsWittSubspaceExistsPred290 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B →
    ∀ P : WittSubspaceStruct44 A B, ¬ IsOfFinAddOrder P → c * logAbsDef A B ≤ logHeightDef_4 P

def IsLogAbsExistsPred : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B →
    ∀ P : WittSubspaceStruct44 A B, ¬ IsOfFinAddOrder P →
      c * Real.log |(wittSubspaceDef_222 A B : ℝ)| ≤ logHeightDef_4 P

def IsWittSubspaceExistsPred172 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ P : WittSubspaceStruct44 A B, IsOfFinAddOrder P →
    addOrderOf P ≤ N

def IsCardExistsPred76 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ s : Finset (WittSubspaceStruct44 A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

def IsFinrankCardExistsPred14 : Prop :=
  ∃ C : ℕ, ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B →
    ∀ G : AddSubgroup (WittSubspaceStruct44 A B), G.FG → ∀ s : Finset (WittSubspaceStruct44 A B),
      (∀ P ∈ s, P ∈ G ∧ IsAbsPropPred58 P) → s.card ≤ C ^ (1 + Module.finrank ℤ G)

def IsWittSubspaceEqPred10 : Prop := IsAbsExistsPred270 → IsWittSubspaceExistsPred290

def IsWittSubspaceEqPred1450 : Prop := IsAbsExistsPred270 → IsLogAbsExistsPred

def IsWittSubspaceEqPred1042 : Prop := IsAbsExistsPred270 → IsWittSubspaceExistsPred172

def IsWittSubspaceEqPred1326 : Prop := IsAbsExistsPred270 → IsCardExistsPred76

def IsWittSubspaceEqPred918 : Prop := IsAbsExistsPred270 → IsLogAbsExistsPred8 → IsFinrankCardExistsPred14

def IsTendstoNeZeroPred : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ P : WittSubspaceStruct44 A B,
    Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (logHeightDef_4 P))

def IsWittSubspaceNeZeroPred6 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ (P : WittSubspaceStruct44 A B) (n : ℤ),
    logHeightDef_4 (n • P) = (n : ℝ) ^ 2 * logHeightDef_4 P

def IsWittSubspaceNeZeroPred16 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ P Q : WittSubspaceStruct44 A B,
    logHeightDef_4 (P + Q) + logHeightDef_4 (P - Q) = 2 * logHeightDef_4 P + 2 * logHeightDef_4 Q

def IsAbsExistsPred128 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ P : WittSubspaceStruct44 A B,
    |logHeightDef_4 P - P.naiveHeight| ≤ C * logAbsDef A B

def IsWittSubspaceIffPred10 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ P : WittSubspaceStruct44 A B, logHeightDef_4 P = 0 ↔ IsOfFinAddOrder P

def IsWittSubspaceEqPred1198 : Prop :=
  IsTendstoNeZeroPred ∧ IsWittSubspaceNeZeroPred6 ∧ IsWittSubspaceNeZeroPred16 ∧ IsWittSubspaceIffPred10

def wittSubspaceDef_58 {R : Type} [CommRing R] (A B : ℤ) (v : Fin 2 → R) : Fin 2 → R :=
  ![v 0 ^ 4 - 2 * A * v 0 ^ 2 * v 1 ^ 2 - 8 * B * v 0 * v 1 ^ 3 + A ^ 2 * v 1 ^ 4,
    4 * v 1 * (v 0 ^ 3 + A * v 0 * v 1 ^ 2 + B * v 1 ^ 3)]

def IsWittSubspaceExistsPred218 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ P : WittSubspaceStruct44 A B,
    ∃ t : ℚ, t ≠ 0 ∧ (2 • P).xRep = t • wittSubspaceDef_58 A B P.xRep

def IsCoprimeNeZeroPred2 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ a b : ℤ, IsCoprime a b →
    (Int.gcd (wittSubspaceDef_58 A B ![a, b] 0) (wittSubspaceDef_58 A B ![a, b] 1) : ℤ) ∣ 4 * wittSubspaceDef_222 A B

def IsMvpolyPolyLogExistsPred22 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖wittSubspaceDef_58 A B v‖ - 4 * Real.log ‖v‖| ≤ C * logAbsDef A B

noncomputable def mvpolyPolyMvpolyDef_292 (A B : ℤ) : ℕ → Fin 2 → MvPolynomial (Fin 2) ℤ
  | 0 => ![MvPolynomial.X 0, MvPolynomial.X 1]
  | i + 1 => wittSubspaceDef_58 A B (mvpolyPolyMvpolyDef_292 A B i)

noncomputable def mvpolyPolyProdDef_4 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) : MvPolynomial (Fin 2) ℤ :=
  ∏ i : Fin j, mvpolyPolyMvpolyDef_292 A B i 0 ^ (a i : ℕ) * mvpolyPolyMvpolyDef_292 A B i 1 ^ (3 - (a i : ℕ))

def IsMvpolyPolyLinIndepNeZeroPred : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ j : ℕ,
    LinearIndependent ℚ (fun a : Fin j → Fin 4 => MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolyProdDef_4 A B j a))

noncomputable def matrixDef_144 (A B : ℤ) (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ) :
    Matrix (Fin j → Fin 4) (Fin j → Fin 4) ℤ :=
  Matrix.of fun a b => MvPolynomial.eval (v b) (mvpolyPolyProdDef_4 A B j a)

def IsDetNeZeroPred10 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    (∀ b, v b ≠ 0) → (∀ b b', b ≠ b' → v b 0 * v b' 1 ≠ v b' 0 * v b 1) →
      (matrixDef_144 A B j v).det ≠ 0

def IsWittSubspaceEqPred256 : Prop := IsMvpolyPolyLinIndepNeZeroPred → IsDetNeZeroPred10

def IsPadicValEqZeroPred (p : ℕ) (q : ℚ) : Prop := 0 ≤ padicValRat p q

def IsPadicValAbsEqZeroPred (p : ℕ) (q : ℚ) : Prop := q = 0 ∨ 0 < padicValRat p q

def IsAbsPropPred18 {A B : ℤ} (p : ℕ) : WittSubspaceStruct44 A B → Prop
  | .zero => False
  | .some x y _ => IsPadicValEqZeroPred p x ∧ IsPadicValAbsEqZeroPred p y ∧ IsPadicValAbsEqZeroPred p (3 * x ^ 2 + A)

def IsDetPrimeNeZeroPred : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ wittSubspaceDef_222 A B →
    ∀ (j : ℕ), 1 ≤ j → ∀ v : (Fin j → Fin 4) → Fin 2 → ℤ,
      (p : ℤ) ^ (4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2) ∣ (matrixDef_144 A B j v).det

def IsPrimeCoprimeExistsPred10 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P : WittSubspaceStruct44 A B,
    ¬ IsAbsPropPred18 p P → ∀ a b : ℤ, IsCoprime a b → (∃ t : ℚ, ![(a : ℚ), b] = t • P.xRep) →
      ¬ (p : ℤ) ∣ (Int.gcd (wittSubspaceDef_58 A B ![a, b] 0) (wittSubspaceDef_58 A B ![a, b] 1) : ℤ)

def IsLogPrimeInjExistsPred : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → WittSubspaceStruct44 A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b => (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ wittSubspaceDef_222 A B ∧
          ∀ b (i : ℕ), ¬ IsAbsPropPred18 p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, logHeightDef_4 (P b) + C * 4 ^ j * j * logAbsDef A B

def IsWittSubspaceEqPred208 : Prop :=
  IsTendstoNeZeroPred → IsWittSubspaceExistsPred218 → IsCoprimeNeZeroPred2 → IsMvpolyPolyLogExistsPred22 → IsDetNeZeroPred10 →
    IsDetPrimeNeZeroPred → IsPrimeCoprimeExistsPred10 → IsLogPrimeInjExistsPred

def IsPrimeNeZeroPred18 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P Q : WittSubspaceStruct44 A B,
    ¬ IsAbsPropPred18 p P → ¬ IsAbsPropPred18 p Q → ¬ IsAbsPropPred18 p (P - Q)

def IsPadicValPrimeNeZeroPred2 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ wittSubspaceDef_222 A B →
    ¬ (p : ℤ) ∣ A → ∀ P : WittSubspaceStruct44 A B,
      ¬ IsAbsPropPred18 p ((padicValInt p (wittSubspaceDef_222 A B) + 2).factorial • P)

def IsPrimeNeZeroPred : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ wittSubspaceDef_222 A B →
    (p : ℤ) ∣ A → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B) → ∀ P : WittSubspaceStruct44 A B,
      ¬ IsAbsPropPred18 p (12 • P)

def IsPadicValLePred (A B : ℤ) : Finset ℕ :=
  (wittSubspaceDef_222 A B).natAbs.primeFactors.filter fun p => 5 ≤ p ∧ padicValInt p (wittSubspaceDef_222 A B) ≤ 56

def IsLogSumExistsPred6 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B →
    logAbsDef A B / 20 - C ≤ ∑ p ∈ IsPadicValLePred A B, Real.log p

def IsWittSubspaceEqPred1270 : Prop := IsAbsExistsPred270 → IsLogSumExistsPred6

def IsWittSubspaceExistsPred236 : Prop :=
  ∃ c J₀ : ℝ, 0 < c ∧ ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B → J₀ ≤ logAbsDef A B →
    ∀ P : WittSubspaceStruct44 A B, ¬ IsOfFinAddOrder P → c * logAbsDef A B ≤ logHeightDef_4 P

def IsWittSubspaceEqPred516 : Prop :=
  IsWittSubspaceNeZeroPred6 → IsLogPrimeInjExistsPred → IsPrimeNeZeroPred18 → IsPadicValPrimeNeZeroPred2 → IsPrimeNeZeroPred →
    IsLogSumExistsPred6 → IsWittSubspaceExistsPred236

def IsWittSubspaceEqPred152 : Prop :=
  IsAbsExistsPred128 → IsWittSubspaceIffPred10 → IsWittSubspaceExistsPred236 → IsWittSubspaceExistsPred290

def IsWittSubspaceEqPred616 : Prop := IsWittSubspaceExistsPred290 → IsLogAbsExistsPred

def IsWittSubspaceExistsPred46 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B →
    ∀ P : WittSubspaceStruct44 A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def IsWittSubspaceEqPred1226 : Prop :=
  IsWittSubspaceIffPred10 → IsLogPrimeInjExistsPred → IsPrimeNeZeroPred18 → IsPadicValPrimeNeZeroPred2 → IsPrimeNeZeroPred →
    IsLogSumExistsPred6 → IsAbsExistsPred128 → IsWittSubspaceExistsPred46

def IsWittSubspaceNeZeroPred : Prop :=
  ∀ A B u : ℤ, u ≠ 0 → wittSubspaceDef_222 A B ≠ 0 →
    Nonempty (WittSubspaceStruct44 A B ≃+ WittSubspaceStruct44 (u ^ 4 * A) (u ^ 6 * B))

def IsWittSubspaceExistsPred230 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∃ A' B' u : ℤ, u ≠ 0 ∧ IsPrimeDvdPred4 A' B' ∧
    A = u ^ 4 * A' ∧ B = u ^ 6 * B'

def IsWittSubspaceEqPred1094 : Prop :=
  IsWittSubspaceNeZeroPred → IsWittSubspaceExistsPred230 → IsWittSubspaceExistsPred46 → IsWittSubspaceExistsPred172

def IsWittSubspaceEqPred194 : Prop :=
  IsWittSubspaceExistsPred218 → IsWittSubspaceExistsPred172 → IsCardExistsPred76

def IsWittSubspaceEqPred734 : Prop :=
  IsLogAbsExistsPred8 → IsWittSubspaceExistsPred290 → IsAbsExistsPred128 → IsWittSubspaceNeZeroPred16 → IsWittSubspaceNeZeroPred6 →
    IsCardExistsPred76 → IsFinrankCardExistsPred14

theorem witt_subspace_prop_lem_928 (hH : IsWittSubspaceEqPred1198) (hF : IsWittSubspaceExistsPred218) (hC : IsCoprimeNeZeroPred2)
    (hA : IsMvpolyPolyLogExistsPred22) (hI : IsMvpolyPolyLinIndepNeZeroPred) (val_fld_5152 : IsWittSubspaceEqPred256)
    (val_fld_3162 : IsDetPrimeNeZeroPred) (hN : IsPrimeCoprimeExistsPred10) (h_le_hyp_3528 : IsWittSubspaceEqPred208) : IsLogPrimeInjExistsPred :=
  h_le_hyp_3528 hH.1 hF hC hA (val_fld_5152 hI) val_fld_3162 hN

theorem witt_subspace_prop_lem_906 (hH : IsWittSubspaceEqPred1198) (h_step_hyp_44120 : IsAbsExistsPred128) (h_step_hyp_23028 : IsLogPrimeInjExistsPred)
    (h_le_hyp_4022 : IsPrimeNeZeroPred18) (val_fld_5668 : IsPadicValPrimeNeZeroPred2) (hL2 : IsPrimeNeZeroPred)
    (hS : IsWittSubspaceEqPred1270) (hE : IsWittSubspaceEqPred516) (h_exp_le_hyp_114 : IsWittSubspaceEqPred152) :
    IsWittSubspaceEqPred10 :=
  fun h_eq_hyp_1224 => h_exp_le_hyp_114 h_step_hyp_44120 hH.2.2.2 (hE hH.2.1 h_step_hyp_23028 h_le_hyp_4022 val_fld_5668 hL2 (hS h_eq_hyp_1224))

theorem witt_subspace_prop_lem_446 (hL : IsWittSubspaceEqPred10) (hD : IsWittSubspaceEqPred616) :
    IsWittSubspaceEqPred1450 :=
  fun h_eq_hyp_1224 => hD (hL h_eq_hyp_1224)

theorem witt_subspace_prop_lem_1016 (hH : IsWittSubspaceEqPred1198) (h_step_hyp_44120 : IsAbsExistsPred128)
    (h_step_hyp_23028 : IsLogPrimeInjExistsPred) (h_le_hyp_4022 : IsPrimeNeZeroPred18) (val_fld_5668 : IsPadicValPrimeNeZeroPred2)
    (hL2 : IsPrimeNeZeroPred) (hS : IsWittSubspaceEqPred1270) (hT : IsWittSubspaceEqPred1226)
    (h_step_hyp_21286 : IsWittSubspaceNeZeroPred) (h_step_hyp_24732 : IsWittSubspaceExistsPred230) (zmodZmodDef_176 : IsWittSubspaceEqPred1094) :
    IsWittSubspaceEqPred1042 :=
  fun h_eq_hyp_1224 => zmodZmodDef_176 h_step_hyp_21286 h_step_hyp_24732 (hT hH.2.2.2 h_step_hyp_23028 h_le_hyp_4022 val_fld_5668 hL2 (hS h_eq_hyp_1224) h_step_hyp_44120)

theorem witt_subspace_prop_lem_570 (hO : IsWittSubspaceEqPred1042) (hF : IsWittSubspaceExistsPred218)
    (hC : IsWittSubspaceEqPred194) : IsWittSubspaceEqPred1326 :=
  fun h_eq_hyp_1224 => hC hF (hO h_eq_hyp_1224)

theorem witt_subspace_prop_lem_30 (hH : IsWittSubspaceEqPred1198) (h_step_hyp_44120 : IsAbsExistsPred128)
    (hL : IsWittSubspaceEqPred10) (hT : IsWittSubspaceEqPred1326) (hI : IsWittSubspaceEqPred734) :
    IsWittSubspaceEqPred918 :=
  fun h_eq_hyp_1224 hHL => hI hHL (hL h_eq_hyp_1224) h_step_hyp_44120 hH.2.2.1 hH.2.1 (hT h_eq_hyp_1224)

end Corollaries
