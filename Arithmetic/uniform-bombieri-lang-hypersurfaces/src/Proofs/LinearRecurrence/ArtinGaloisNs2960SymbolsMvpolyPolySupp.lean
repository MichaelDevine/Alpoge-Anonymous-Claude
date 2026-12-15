module
public import Proofs.CoreArithmetic.CoreCoreArithmeticEq

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2 Arithmetic2.WittSubspaceWeightNs10.Core MvPolynomial NumberField IsDedekindDomain

def mvpolyPolySuppDef_48 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def ConvexMeasurePermNs (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ mvpolyPolySuppDef_48 P ≤ X ^ b

def MatrixLinearNs2674 (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, ConvexMeasurePermNs X b (q.coeff k)

def IsLinearRecurrenceEqPred38 (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : ArtinGaloisNs80 Empty s Φ B) : Prop :=
  ConvexMeasurePermNs X b 𝓜.dl ∧ MatrixLinearNs2674 X b 𝓜.W ∧ (∀ f, MatrixLinearNs2674 X b (𝓜.el f) ∧ MatrixLinearNs2674 X b (𝓜.mp f)) ∧ ∀ β, ConvexMeasurePermNs X b (𝓜.P β)

section Symbols
variable {L : Type} [Field L]

def linearRecurrenceDef_50 : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def linearRecurrenceDef_34 : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure LinearRecurrenceSymbolsNs (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  sumDef_184 : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)

def LinearRecurrenceSymbolsNs.IsLinearRecurrenceEqZeroPred (b : LinearRecurrenceSymbolsNs d) : Prop := b.shift = true → (b.sumDef_184 : ℕ) = 0

def LinearRecurrenceSymbolsNs.ArtinGaloisStruct12 (b : LinearRecurrenceSymbolsNs d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.sumDef_184 : ℕ)) * linearRecurrenceDef_50 b.coord (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def LinearRecurrenceSymbolsNs.val (b : LinearRecurrenceSymbolsNs d) : L := b.ArtinGaloisStruct12 ζ x ^ d.factorial

def LinearRecurrenceSymbolsNs.deriv_sum_eq_lem_42 (b : LinearRecurrenceSymbolsNs d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.sumDef_184 : ℕ)) * linearRecurrenceDef_34 b.coord (x ((b.perm ^ j) b.start))) • g ((b.perm ^ j) b.start)

def matrixDetDerivDef (H : Fin s → LinearRecurrenceSymbolsNs d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).ArtinGaloisStruct12 ζ x) • (H a).deriv_sum_eq_lem_42 ζ x g).det

structure ArtinGaloisNs1996 : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  prop_fld_280 : ∀ b : LinearRecurrenceSymbolsNs d, b.deriv_sum_eq_lem_42 ζ x g ≠ 0 → b.ArtinGaloisStruct12 ζ x ≠ 0

def IsCoreArithmeticPropPred12 [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop := γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols

section WittSubspaceNs360
variable {L : Type} [Field L] [NumberField L]

def IsValEqPred {d s : ℕ} (ζ : L) (x : Fin d → L) (w : CoreArithmeticInjNs2 L) (H : Fin s → LinearRecurrenceSymbolsNs d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).ArtinGaloisStruct12 ζ x) = 1 then 0 else 1

def IsLinearRecurrenceMemPred (w : CoreArithmeticInjNs2 L) (γ : L ≃ₐ[ℚ] L) : Prop := IsCoreArithmeticLePred428 w γ ∧ ∀ h, IsCoreArithmeticLePred428 w h → h ∈ Subgroup.zpowers γ

def linearRecurrenceDef_36 (v : L → ℝ) (y : L) : ℝ := max (v y) 0 + max (v (1 - y)) 0 - max (-v y) 0

end WittSubspaceNs360

def WittSubspaceNs686 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → ArtinGaloisNs1996 ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → CoreArithmeticInjNs2 L) (H : Nat.Primes → Fin s → LinearRecurrenceSymbolsNs d) (τ : L →+* ℂ) (AbsStruct68 : Fin s → LinearRecurrenceSymbolsNs d),
      (∀ q : Nat.Primes, Over (w q) q ∧ matrixDetDerivDef ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧ (∀ a, (H q a).IsLinearRecurrenceEqZeroPred) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, IsLinearRecurrenceMemPred (w q) γ ∧ IsCoreArithmeticPropPred12 ζ (fun i => σ i x₀) γ π ∧ ∀ a, (H q a).perm = π)) ∧
      matrixDetDerivDef ζ (fun i => σ i x₀) g AbsStruct68 ≠ 0 ∧ (∀ a, (AbsStruct68 a).perm = 1 ∧ (AbsStruct68 a).IsLinearRecurrenceEqZeroPred) ∧
      s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-matrix_linear_eventually_lem_124 (w q) q (matrixDetDerivDef ζ (fun i => σ i x₀) g (H q)) -
          IsValEqPred ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (matrixDetDerivDef ζ (fun i => σ i x₀) g AbsStruct68)‖

def LinearRecurrenceStruct4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L) (b : LinearRecurrenceSymbolsNs d),
    IsPrimitiveRoot ζ d.factorial → b.IsLinearRecurrenceEqZeroPred → IsCoreArithmeticPropPred12 ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (LinearRecurrenceSymbolsNs d)

abbrev LinearRecurrenceStruct22 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ LinearRecurrenceSymbolsNs d ⊕ LinearRecurrenceSymbolsNs d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure LinearRecurrenceStruct2 {s : ℕ} {Φ B : Type} (𝓜 : ArtinGaloisNs80 Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type) [Field L]
    [NumberField L] (ϑ : L) : Prop where
  conjecture_proved_entry : 𝓜.MatrixLinearNs622 Empty.elim
  ne : mvpolyPolyDef_454 Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (mvpolyPolyDef_454 Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (mvpolyPolyDef_454 Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (mvpolyPolyDef_454 Empty.elim fun i => (t i : L))).Splits
  root : zmodDef_250 Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def IsMvpolyPolyInfPlaceNeZeroPred4 (d : ℕ) (ackermannBound : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : ArtinGaloisNs80 Empty s (LinearRecurrenceStruct22 d s S) S) (X b m : ℕ) (J : ℝ) (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → CoreArithmeticInjNs2 L) (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → IsLinearRecurrenceEqPred38 X b 𝓜 → monoAbsDef b m * Real.log X ≤ J → LinearRecurrenceStruct2 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, ArtinGaloisNs1938 (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (matrix_linear_eventually_lem_124 (w q) q (𝓜.val Empty.elim t ϑ (𝓜.absDef_232 (β q))) -
        𝓜.expDef_4 Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.absDef_232 βi))‖ →
    MatrixLinearNs100 (ackermannBound b) m J t

def IsLinearRecurrenceExistsPred48 : Prop :=
  IsLogHeightSeparableExistsPred → ∀ d, ∃ (ackermannBound : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ), ∀ G : ℕ → ℕ, (∀ b, ackermannBound b ≤ G b) → IsMvpolyPolyInfPlaceNeZeroPred4 d G monoAbsDef

def coeffDef_90 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def IsMvpolyPolyExistsPred246 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ ConvexMeasurePermNs X κ H ∧ aeval t H = 0

structure MatrixLinearStateNs (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j, (right i j).natAbs ≤ X ^ b
  scale : ℤ
  prop_fld_222 : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  prop_fld_488 : ∀ i, (eqn i).Monic ∧ MatrixLinearNs2674 X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def MatrixLinearStateNs.combinatorics_graph_eq_of_finrank_lem {X b s r d : ℕ} {a : Fin d → ℚ} (S : MatrixLinearStateNs X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def WittSubspaceNs1156 (P : (ℕ → ℕ) → Prop) : Prop := ∃ G₀ : ℕ → ℕ, ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

def ArtinGaloisConstantsNs2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : MatrixLinearStateNs X b (s + 1) r a), s + 1 + r = d → 2 ≤ X → d ≤ b →
    IsMvpolyPolyExistsPred246 X b S.combinatorics_graph_eq_of_finrank_lem → Nonempty (MatrixLinearStateNs X (G b) s (r + 1) a)

def IsFinrankLogLePred8 (G : ℕ → ℕ) : Prop :=
  ∀ (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F), Module.finrank ℚ F = d → 2 ≤ X → d ≤ b →
    MatrixLinearStateNs X b 0 d (coeffDef_90 d x₀) → AbcStatement.ht x₀ < G b * Real.log X

def IsLogHeightFinrankLogLePred2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : MatrixLinearStateNs X b s r (coeffDef_90 d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ AbcStatement.ht x₀ →
    ∀ i, Height.logHeight₁ (S.combinatorics_graph_eq_of_finrank_lem i) ≤ G b * AbcStatement.ht x₀

def IsGaloisFinrankExistsPred (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S₀ : MatrixLinearStateNs X b s r (coeffDef_90 d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    IsMvpolyPolyExistsPred246 X (G b) S₀.combinatorics_graph_eq_of_finrank_lem ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L)) (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s)) (𝓜 : ArtinGaloisNs80 Empty s (LinearRecurrenceStruct22 d s S) S),
      IsLinearRecurrenceEqPred38 X (G b) 𝓜 ∧ LinearRecurrenceStruct2 𝓜 (G b) S₀.combinatorics_graph_eq_of_finrank_lem L ϑ ∧ ArtinGaloisNs1996 ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → LinearRecurrenceSymbolsNs d, matrixDetDerivDef ζ (fun i => σ i x₀) g H ≠ 0 → ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.combinatorics_graph_eq_of_finrank_lem ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.combinatorics_graph_eq_of_finrank_lem ϑ (𝓜.absDef_232 β) * matrixDetDerivDef ζ (fun i => σ i x₀) g H) ^ 2 = 1

def IsAbsExistsPred172 : Prop :=
  (∀ (X X' b b' s r d : ℕ) (a : Fin d → ℚ) (S : MatrixLinearStateNs X b s r a), 2 ≤ X → X ≤ X' → b ≤ b' →
    ∃ S' : MatrixLinearStateNs X' b' s r a, S'.combinatorics_graph_eq_of_finrank_lem = S.combinatorics_graph_eq_of_finrank_lem) ∧
  ∀ (X X' κ κ' s : ℕ) (t : Fin s → ℚ), 2 ≤ X → X ≤ X' → κ ≤ κ' → IsMvpolyPolyExistsPred246 X κ t → IsMvpolyPolyExistsPred246 X' κ' t

def absDef_480 (G : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => monoAbsDef (G b) (2 * absDef_480 G monoAbsDef s (G^[4] b)) + 4 * absDef_480 G monoAbsDef s (G^[4] b) +
      2 * G (G b)

def linearRecurrenceDef_166 (G : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := absDef_480 G monoAbsDef d (d + 2 * n + 5)

def PolynomialRingsNs352 : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    ArtinGaloisConstantsNs2 G → IsFinrankLogLePred8 G → IsLogHeightFinrankLogLePred2 G → IsGaloisFinrankExistsPred G → IsMvpolyPolyInfPlaceNeZeroPred4 d G monoAbsDef → WittSubspaceNs686 → LinearRecurrenceStruct4 → IsAbsExistsPred172 →
    ∀ n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (linearRecurrenceDef_166 G monoAbsDef d n)

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
