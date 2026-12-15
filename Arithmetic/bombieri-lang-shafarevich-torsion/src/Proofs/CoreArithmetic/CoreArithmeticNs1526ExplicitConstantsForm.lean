import Proofs.AbelianHeights.CoreArithmeticNs120AbelianHeights184
import Proofs.CoreArithmetic.CoreArithmeticNs1526Matrix352
import Proofs.CoreArithmetic.CoreArithmeticNs1526DetCardExists
import Proofs.ArtinGalois.CoreArithmeticNs2522AbsStruct18

namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open Finset Matrix CoreArithmeticNs1168.K WittSubspaceNs454 CoreArithmeticNs120

abbrev ExplicitConstantsForm (n : ℕ) : Type := List (Fin n → ℚ) × List (List ((Fin n → ℚ) × List ℕ))

section
variable {s n g m j : ℕ} {f : Fin (s + 1) → ℤ} (k : ℕ) (ζ : CoreArithmeticNs2216 f) (y : MatrixLinearNs1568 (Fin g) (artinGaloisDef_112 g k) → CoreArithmeticNs2216 f)

def coreArithmeticDef_1916 {r t : ℕ} (l : MatrixLinearNs1568 (Fin g) t) (b : MatrixLinearNs1568 (Fin g) r) : CoreArithmeticNs2216 f :=
  wittSubspaceDef_20 ζ y (PolynomialRingsNs1402.up l) ((artinGaloisDef_112 g k / r) • PolynomialRingsNs1402.up b)

def MatrixLinearNs662 (Z : Finset (CoreArithmeticNs2216 f)) (κ : Fin n → CoreArithmeticNs2216 f) (δ : CoreArithmeticNs2216 f) (c : Finset (MatrixLinearNs1568 (Fin g) k))
    (v : Fin m → MatrixLinearNs1568 (Fin g) (16 * k * artinGaloisDef_112 g k) → CoreArithmeticNs2216 f) (o : Fin m → CoreArithmeticNs2216 f)
    (F : Fin j → (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → CoreArithmeticNs2216 f) : Prop :=
  let M := artinGaloisDef_112 g k
  let t := fun (b : MatrixLinearNs1568 (Fin g) (16 * k)) (l : MatrixLinearNs1568 (Fin g) (16 * k * M)) =>
    if ∀ a ∈ c, (k : ℤ) ∣ (PolynomialRingsNs1402.up b).1 ⬝ᵥ (PolynomialRingsNs1402.up a).2 - (PolynomialRingsNs1402.up b).2 ⬝ᵥ (PolynomialRingsNs1402.up a).1 then coreArithmeticDef_1916 k ζ y l b else 0
  let z := fun {r : ℕ} (b : MatrixLinearNs1568 (Fin g) r) => coreArithmeticDef_1916 k ζ y (0 : MatrixLinearNs1568 (Fin g) 1) b
  ((∃ a ∈ c, PolynomialRingsNs1402.up a = 0) ∧ MatrixLinearNs994 ζ y) ∧ (IsDetCardExistsPred (Sum.elim v t) = IsDetCardExistsPred v ∧ IsDetCardExistsPred v = IsDetCardExistsPred t) ∧
    ((∀ i l, ∑ μ, F i μ * ∏ a, v (μ a) l = 0) ∧ IsDetCardExistsPred F +
      IsDetCardExistsPred (fun l (μ : Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) => ∏ a, v (μ a) l) = m ^ wittSubspaceDef_174 g (16 * k)) ∧
    (∀ l, PolynomialRingsNs1402.up l = 0 → ∀ i, v i l = o i) ∧
    (∀ a b : MatrixLinearNs1568 (Fin g) 8, IsSumEqPred40 Z artinGaloisDef_1424
      (fun b' : MatrixLinearNs1568 (Fin g) 8 => if IsAbsEqPred2 2 (PolynomialRingsNs1402.up b') (PolynomialRingsNs1402.up b) then z b' else 0) (2 * δ) (z a)) ∧
    (∀ a b : MatrixLinearNs1568 (Fin g) (16 * k), IsAbsEqPred2 (16 * k / 9) (PolynomialRingsNs1402.up a) 0 → IsAbsEqPred2 (16 * k / 9) (PolynomialRingsNs1402.up b) 0 →
      IsSumEqPred40 Z artinGaloisDef_1424
        (fun b' : MatrixLinearNs1568 (Fin g) (16 * k) => if IsAbsEqPred2 (16 * k / 3) (PolynomialRingsNs1402.up b') (PolynomialRingsNs1402.up b) then z b' else 0) (3 * δ) (z a)) ∧
    ∀ l, ∀ a ∈ c, ∀ i i', (IsAbsEqPred2 (4 * M * k) (PolynomialRingsNs1402.up l) ((4 * M) • PolynomialRingsNs1402.up a) → IsCoreArithmeticMemPred50 Z κ (2 * δ) (v i l) (v i' l)) ∧
      (IsAbsEqPred2 (16 * M / 3 * k) (PolynomialRingsNs1402.up l) ((16 * M / 3) • PolynomialRingsNs1402.up a) → IsCoreArithmeticMemPred50 Z κ (3 * δ) (v i l) (v i' l))

instance (Z : Finset (CoreArithmeticNs2216 f)) (κ : Fin n → CoreArithmeticNs2216 f) (δ : CoreArithmeticNs2216 f) (c : Finset (MatrixLinearNs1568 (Fin g) k))
    (v : Fin m → MatrixLinearNs1568 (Fin g) (16 * k * artinGaloisDef_112 g k) → CoreArithmeticNs2216 f) (o : Fin m → CoreArithmeticNs2216 f)
    (F : Fin j → (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → CoreArithmeticNs2216 f) : Decidable (MatrixLinearNs662 k ζ y Z κ δ c v o F) := by
  unfold MatrixLinearNs662
  iterate 6 refine @instDecidableAnd _ _ inferInstance ?_
  infer_instance

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def IsCoreArithmeticExistsPred280 (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → CoreArithmeticNs2216 f) → Prop) : Prop :=
  ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => sumDef_14 f (polynomialRingsDef_916 B), CombinatoricsGraphNs2 T H B κ ∧ P κ

instance (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → CoreArithmeticNs2216 f) → Prop) [∀ s f κ, Decidable (@P s f κ)] :
    Decidable (IsCoreArithmeticExistsPred280 T H B P) := by
  unfold IsCoreArithmeticExistsPred280
  infer_instance

def ArtinGaloisNs2492 (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → Fin n → ℚ) : Prop := IsCoreArithmeticExistsPred280 T H B fun {_ f} κ =>
  ∃ ζ ∈ sumDef_14 f (polynomialRingsDef_916 B), ∃ y ∈ Fintype.piFinset fun _ => sumDef_14 f (polynomialRingsDef_916 B), ∃ c,
    ∃ v ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => sumDef_14 f (polynomialRingsDef_916 B),
      MatrixLinearNs662 k ζ y (witt_subspace_eq_zero_lem f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i, F a μ i • κ i

instance (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → Fin n → ℚ) : Decidable (ArtinGaloisNs2492 T δ g k H B o F) := by
  unfold ArtinGaloisNs2492
  infer_instance

def coreArithmeticDef_1830 {d m j : ℕ} (o : Fin m → Fin n → ℚ) (F : Fin j → (Fin d → Fin m) → Fin n → ℚ) : ExplicitConstantsForm n :=
  (List.ofFn o, List.ofFn fun a => List.ofFn fun c =>
    (F a (finFunctionFinEquiv.symm c), List.ofFn fun i => (finFunctionFinEquiv.symm c i : ℕ)))

def absDef_402 (δ : Fin n → ℚ) (b k H B : ℕ) : Finset (ExplicitConstantsForm n) :=
  (range (b + 1) ×ˢ range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
    {x ∈ (Fintype.piFinset fun _ : Fin p.2.1 => box T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2.2 =>
      Fintype.piFinset fun _ : Fin (wittSubspaceDef_174 p.1 (16 * k)) → Fin p.2.1 => box T ((H + 1) ^ (3 * n)) |
        ArtinGaloisNs2492 T δ p.1 k H B x.1 x.2}.image fun x => coreArithmeticDef_1830 x.1 x.2

def coreArithmeticDef_52 (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (ExplicitConstantsForm n)) :=
  (Nat.rfind fun B => Part.some (decide (IsCoreArithmeticExistsPred280 T H B fun _ => True))).map (absDef_402 T δ b k H)

def detSumDef_2 (δ : Fin n → ℚ) (b : ℕ) : ℕ :=
  n.factorial * (n * (∑ i, ∑ j, ∑ k, (T i j k).natAbs) ^ 2) ^ n + (matrixDef T δ).det.num.natAbs + (b + n) + 3

def coreArithmeticDef_1482 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (ExplicitConstantsForm n)) :=
  let S := abelianHeightsDef_378 (b + n) (detSumDef_2 T δ b) E
  let k := (abelianHeightsDef_578 (b + n) S).factorial
  coreArithmeticDef_52 T δ b k (abelianHeightsDef_838 (b + n) (detSumDef_2 T δ b) S + 2 * artinGaloisDef_112 b k ^ 2)

def coreArithmeticDef_1296 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (ExplicitConstantsForm n)) :=
  coreArithmeticDef_1482 T (artinGaloisDef_182 e C (b + n)) δ b

open SchemesCurvesGaloisNs4

noncomputable def coreArithmeticDef_110 {K : AlgClosureLoc10} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : AlgebraicNumbers := (∑ i, v i • β i : K)

noncomputable def ExplicitConstantsForm.core_arithmetic_eq_lem_110 {K : AlgClosureLoc10} (β : Module.Basis (Fin n) ℚ K) (x : ExplicitConstantsForm n) : ArtinGaloisStruct642 :=
  (x.1.map (coreArithmeticDef_110 β), x.2.map (·.map (Prod.map (coreArithmeticDef_110 β) id)))

def IsMatrixSumExistsPred14 : Prop := ∀ e C, WittSubspaceNs424.PolynomialRingsNs780 e C → ∀ (K : AlgClosureLoc10) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (coreArithmeticDef_110 β δ) → ∃ out ∈ coreArithmeticDef_1296 T e C δ b,
      (∀ x ∈ out, ∃ A : SchemesCurvesNs602 K, AbsStruct18 b (coreArithmeticDef_110 β δ) A ∧ CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A) ∧
        ∀ A : SchemesCurvesNs602 K, AbsStruct18 b (coreArithmeticDef_110 β δ) A → ∃ x ∈ out, CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A

end CoreArithmeticNs2522.CoreArithmeticNs1526
