import Proofs.ArtinGalois.CoreArithmeticNs2522WittSubspaceLe
import Proofs.CoreArithmetic.CoreArithmeticNs2522ArtinGalois112

section
open ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open Finset Matrix CoreArithmeticNs120

abbrev ExplicitConstantsForm (n : ℕ) : Type := List (Fin n → ℚ) × List (List ((Fin n → ℚ) × List ℕ))

section
variable {s n g m j : ℕ} {f : Fin (s + 1) → ℤ} (k : ℕ) (ζ : CoreArithmeticNs2216 f) (y : CoreArithmeticStruct10 (Fin g)
    (artinGaloisDef_112 g k) → CoreArithmeticNs2216 f)

def coreArithmeticDef_1916 {r t : ℕ} (l : CoreArithmeticStruct10 (Fin g) t) (b : CoreArithmeticStruct10 (Fin g) r) : CoreArithmeticNs2216 f :=
  wittSubspaceDef_20 ζ y (coreArithmeticDef_2590 l) ((artinGaloisDef_112 g k / r) • coreArithmeticDef_2590 b)

def MatrixLinearNs402 (Z : Finset (CoreArithmeticNs2216 f)) (κ : Fin n → CoreArithmeticNs2216 f) (δ : CoreArithmeticNs2216 f)
    (c : Finset (CoreArithmeticStruct10 (Fin g) k))
    (v : Fin m → CoreArithmeticStruct10 (Fin g) (16 * k * artinGaloisDef_112 g k) → CoreArithmeticNs2216 f) (o : Fin m → CoreArithmeticNs2216 f)
    (F : Fin j → (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → CoreArithmeticNs2216 f) : Prop :=
  let M := artinGaloisDef_112 g k
  let t := fun (b : CoreArithmeticStruct10 (Fin g) (16 * k)) (l : CoreArithmeticStruct10 (Fin g) (16 * k * M)) =>
    if ∀ a ∈ c, (k : ℤ) ∣ (coreArithmeticDef_2590 b).1 ⬝ᵥ (coreArithmeticDef_2590 a).2 - (coreArithmeticDef_2590 b).2 ⬝ᵥ
      (coreArithmeticDef_2590 a).1 then coreArithmeticDef_1916 k ζ y l b else 0
  let z := fun {r : ℕ} (b : CoreArithmeticStruct10 (Fin g) r) => coreArithmeticDef_1916 k ζ y (0 : CoreArithmeticStruct10 (Fin g) 1) b
  ((∃ a ∈ c, coreArithmeticDef_2590 a = 0) ∧ MatrixLinearNs994 ζ y) ∧ (IsDetCardExistsPred (Sum.elim v t) = IsDetCardExistsPred v ∧
    IsDetCardExistsPred v = IsDetCardExistsPred t) ∧
    ((∀ i l, ∑ μ, F i μ * ∏ a, v (μ a) l = 0) ∧ IsDetCardExistsPred F +
      IsDetCardExistsPred (fun l (μ : Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) => ∏ a,
        v (μ a) l) = m ^ wittSubspaceDef_174 g (16 * k)) ∧
    (∀ l, coreArithmeticDef_2590 l = 0 → ∀ i, v i l = o i) ∧
    (∀ a b : CoreArithmeticStruct10 (Fin g) 8, IsSumEqPred40 Z artinGaloisDef_1424
      (fun b' : CoreArithmeticStruct10 (Fin g) 8 =>
        if IsAbsEqPred2 2 (coreArithmeticDef_2590 b') (coreArithmeticDef_2590 b) then z b' else 0) (2 * δ) (z a)) ∧
    (∀ a b : CoreArithmeticStruct10 (Fin g) (16 * k), IsAbsEqPred2 (16 * k / 9) (coreArithmeticDef_2590 a) 0 →
      IsAbsEqPred2 (16 * k / 9) (coreArithmeticDef_2590 b) 0 →
      IsSumEqPred40 Z artinGaloisDef_1424
        (fun b' : CoreArithmeticStruct10 (Fin g) (16 * k) =>
          if IsAbsEqPred2 (16 * k / 3) (coreArithmeticDef_2590 b') (coreArithmeticDef_2590 b) then z b' else 0) (3 * δ)
            (z a)) ∧
    ∀ l, ∀ a ∈ c, ∀ i i', (IsAbsEqPred2 (4 * M * k) (coreArithmeticDef_2590 l) ((4 * M) • coreArithmeticDef_2590 a) →
      IsCoreArithmeticMemPred50 Z κ (2 * δ) (v i l) (v i' l)) ∧
      (IsAbsEqPred2 (16 * M / 3 * k) (coreArithmeticDef_2590 l) ((16 * M / 3) • coreArithmeticDef_2590 a) →
        IsCoreArithmeticMemPred50 Z κ (3 * δ) (v i l) (v i' l))

instance (Z : Finset (CoreArithmeticNs2216 f)) (κ : Fin n → CoreArithmeticNs2216 f) (δ : CoreArithmeticNs2216 f)
    (c : Finset (CoreArithmeticStruct10 (Fin g) k))
    (v : Fin m → CoreArithmeticStruct10 (Fin g) (16 * k * artinGaloisDef_112 g k) → CoreArithmeticNs2216 f) (o : Fin m → CoreArithmeticNs2216 f)
    (F : Fin j → (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → CoreArithmeticNs2216 f) :
      Decidable (MatrixLinearNs402 k ζ y Z κ δ c v o F) := by
  unfold MatrixLinearNs402
  iterate 6 refine @instDecidableAnd _ _ inferInstance ?_
  infer_instance

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def IsCoreArithmeticExistsPred280 (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → CoreArithmeticNs2216 f) → Prop) : Prop :=
  ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => sumDef_14 f (MatrixLinearNs28.schemesCurvesDef_644 B), CombinatoricsGraphNs2 T H B κ ∧ P κ

instance (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → CoreArithmeticNs2216 f) → Prop) [∀ s f κ,
    Decidable (@P s f κ)] :
    Decidable (IsCoreArithmeticExistsPred280 T H B P) := by
  unfold IsCoreArithmeticExistsPred280
  infer_instance

def ArtinGaloisNs2492 (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → Fin n → ℚ) : Prop :=
      IsCoreArithmeticExistsPred280 T H B fun {_ f} κ =>
  ∃ ζ ∈ sumDef_14 f (MatrixLinearNs28.schemesCurvesDef_644 B), ∃ y ∈ Fintype.piFinset fun _ =>
    sumDef_14 f (MatrixLinearNs28.schemesCurvesDef_644 B), ∃ c,
    ∃ v ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => sumDef_14 f (MatrixLinearNs28.schemesCurvesDef_644 B),
      MatrixLinearNs402 k ζ y (witt_subspace_eq_zero_lem f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i,
        F a μ i • κ i

instance (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → Fin n → ℚ) :
      Decidable (ArtinGaloisNs2492 T δ g k H B o F) := by
  unfold ArtinGaloisNs2492
  infer_instance

def coreArithmeticDef_1830 {d m j : ℕ} (o : Fin m → Fin n → ℚ) (F : Fin j → (Fin d → Fin m) → Fin n → ℚ) :
    ExplicitConstantsForm n :=
  (List.ofFn o, List.ofFn fun a => List.ofFn fun c =>
    (F a (finFunctionFinEquiv.symm c), List.ofFn fun i => (finFunctionFinEquiv.symm c i : ℕ)))

def absDef_402 (δ : Fin n → ℚ) (b k H B : ℕ) : Finset (ExplicitConstantsForm n) :=
  (range (b + 1) ×ˢ range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
    {x ∈ (Fintype.piFinset fun _ : Fin p.2.1 =>
      MatrixLinearNs28.matrixSumDef_18 T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2.2 =>
      Fintype.piFinset fun _ : Fin (wittSubspaceDef_174 p.1 (16 * k)) → Fin p.2.1 =>
        MatrixLinearNs28.matrixSumDef_18 T ((H + 1) ^ (3 * n)) |
        ArtinGaloisNs2492 T δ p.1 k H B x.1 x.2}.image fun x => coreArithmeticDef_1830 x.1 x.2

def detSumDef_2 (δ : Fin n → ℚ) (b : ℕ) : ℕ :=
  n.factorial * (n * (∑ i, ∑ j, ∑ k, (T i j k).natAbs) ^ 2) ^ n +
    (MatrixLinearNs28.mvpolyPolyMatrixDef_140 T δ).det.num.natAbs + (b + n) + 3

end CoreArithmeticNs2522.CoreArithmeticNs1526

end

namespace CoreArithmeticNs2522.CoreArithmeticNs1526

def coreArithmeticDef_1186 (D R c : ℕ) : ℕ := c * D.factorial * (c * D * R ^ (2 * D) + 1) ^ D

def coreArithmeticDef_2062 (A : ℕ) : ℕ :=
  let N := (2 * A + 1) ^ (A + 1) * A
  let D := A ^ N
  let R := (N + 1) * (N * D ^ 2 + 1) ^ N * (A.factorial * (A + 1))
  D + (2 * R) ^ D + coreArithmeticDef_1186 D R A.factorial

def coreArithmeticDef_2746 {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H : ℕ) : ℕ :=
  coreArithmeticDef_2062 (H + n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n)

end CoreArithmeticNs2522.CoreArithmeticNs1526

namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open CoreArithmeticNs120

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def coreArithmeticDef_2074 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (ExplicitConstantsForm n) :=
  let S := abelianHeightsDef_378 (b + n) (detSumDef_2 T δ b) E
  let k := (abelianHeightsDef_578 (b + n) S).factorial
  let H := abelianHeightsDef_838 (b + n) (detSumDef_2 T δ b) S + 2 * artinGaloisDef_112 b k ^ 2
  absDef_402 T δ b k H (coreArithmeticDef_2746 T H)

def coreArithmeticDef_1092 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (ExplicitConstantsForm n) :=
  coreArithmeticDef_2074 T (artinGaloisDef_182 e C (b + n)) δ b

end CoreArithmeticNs2522.CoreArithmeticNs1526
