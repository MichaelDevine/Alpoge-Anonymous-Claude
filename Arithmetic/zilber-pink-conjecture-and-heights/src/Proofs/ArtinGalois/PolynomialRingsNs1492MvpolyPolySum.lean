import Mathlib
import Proofs.AbelianHeights.PolynomialRingsNs1492PrimeSpectrumIdeal
import Proofs.WittSubspace.GMvpolyPolySupp
import Proofs.ArtinGalois.ZHyp
import Proofs.MatrixLinear.MatrixLinearNs218MatrixLinear836

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1492

open Filter NumberField IsDedekindDomain TensorLiouvilleNs66.Z PolynomialRingsNs360 AbelianHeightsNs446

noncomputable section

def mvpolyPolySumDef_62 {F ι : Type} [Field F] [Fintype ι] (a : ι → ℤ) (x : ι → F) : F := ∏ i, x i ^ a i

theorem artin_galois_eq_lem_9066 {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : prod_eq_lem_2 a x = mvpolyPolySumDef_62 a x := rfl

def tensorPower {F ι κ : Type} [Field F] [Fintype ι] (b : κ → ι → ℤ) (x : ι → F) : κ → F := fun l => mvpolyPolySumDef_62 (b l) x

def PolynomialRingsNs300 {F ι : Type} [Field F] (x : ι → F) : Prop := ∀ i, x i ≠ 0

def MatrixLinearNs596 {F ι : Type} [Field F] [Fintype ι] (x : ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | mvpolyPolySumDef_62 a x = 1}

def submoduleDef_150 (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∃ c : C, algebraMap C F c = mvpolyPolySumDef_62 a x}

def IsSubmoduleAbsEventuallyPred2 {F ι : Type} [Field F] [Fintype ι] (x : ℕ → ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, mvpolyPolySumDef_62 a (x m) = 1}

def IsSubmoduleAbsEventuallyPred (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ℕ → ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = mvpolyPolySumDef_62 a (x m)}

abbrev finrankSubmoduleSubmoduleDef_4 {ι : Type} (L : Submodule ℤ (ι → ℤ)) : ℕ := Module.finrank ℤ L

def submoduleSubmoduleDef_16 (C : Type) [Field C] {ι : Type} (L : Submodule ℤ (ι → ℤ)) : Submodule C (ι → C) :=
  Submodule.span C ((fun (a : ι → ℤ) (i : ι) => ((a i : ℤ) : C)) '' (L : Set (ι → ℤ)))

def mvpolyPolyIdealDef_142 (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ι → F) : ℕ :=
  (TensorLiouvilleNs66.artinGaloisDef_56 C (Set.range x)).toNat

def matrix_linear_le_lem_32 {F ι : Type} (x : ℕ → ι → F) : ι → TensorLiouvilleNs66.Z.CoreArithmeticNs212 F := fun i => Germ.ofFun fun m => x m i

instance h_step_hyp_42584 (F : Type) [Field F] [CharZero F] : CharZero (TensorLiouvilleNs66.Z.CoreArithmeticNs212 F) :=
  charZero_of_injective_ringHom
    (RingHom.injective ((Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F) : F →+* TensorLiouvilleNs66.Z.CoreArithmeticNs212 F))

abbrev artinGaloisDef_708 (C F : Type) [Field C] [Field F] [Algebra C F] : Algebra (TensorLiouvilleNs66.Z.CoreArithmeticNs212 C) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 F) :=
  (artinGaloisDef_1336 (algebraMap C F)).toAlgebra

def artinGaloisDef_1206 (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ℕ → ι → F) : ℕ :=
  letI := artinGaloisDef_708 C F
  mvpolyPolyIdealDef_142 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 C) (matrix_linear_le_lem_32 x)

def IsArtinGaloisEqZeroPred14 {F ι : Type} [Field F] [Fintype ι] (x : ι → F) (L : ℕ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ (L : ℤ)) → (∀ a ∈ MatrixLinearNs596 x, a ⬝ᵥ e = 0) → e = 0

def primeDef_4 {F ι : Type} [Field F] [CharZero F] [Fintype ι] (x : ι → F) : ℝ := ∑ i, affineHeight (x i)

abbrev polynomialRingsDef_1168 : Type := AlgebraicNumbers ≃ₐ[ℚ] AlgebraicNumbers

def val_lt_lem_128 {F ι : Type} [Field F] [Algebra ℚ F] (σ : F ≃ₐ[ℚ] F) (x : ι → F) : ι → F := fun i => σ (x i)

def matrix_linear_le_lem_12 {F ι : Type} [Field F] [Algebra ℚ F] (x : ι → F) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))

def CombinatoricsGraphNs270 {n : ℕ} (x : ℕ → Fin n → AlgebraicNumbers) (m : ℕ) : ℕ := matrix_linear_le_lem_12 (x m) + 2

def MatrixLinearNs2520 (n : ℕ) : Prop :=
  ∀ x : ℕ → Fin n → AlgebraicNumbers, (∀ m, PolynomialRingsNs300 (x m)) → IsSubmoduleAbsEventuallyPred2 x = ⊥ → ∀ᶠ m in hyp, finrankSubmoduleSubmoduleDef_4 (MatrixLinearNs596 (x m)) ≤ mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 x)

def IsLinIndepSubmoduleEventuallyPred {n : ℕ} (x : ℕ → Fin n → AlgebraicNumbers) : Prop :=
  ∀ (k : ℕ) (b : Fin k → Fin n → ℤ), k < n → LinearIndependent ℤ b →
    ∀ᶠ m in hyp, mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 x) + k <
      mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 fun m => tensorPower b (x m)) + finrankSubmoduleSubmoduleDef_4 (Submodule.span ℤ (Set.range b) ⊔ MatrixLinearNs596 (x m))

def WittSubspaceNs1172 : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [Algebra C F] [Fintype ι],
    (∀ x : ι → F, PolynomialRingsNs300 x → ∀ a b : ι → ℤ, mvpolyPolySumDef_62 (a + b) x = mvpolyPolySumDef_62 a x * mvpolyPolySumDef_62 b x ∧ mvpolyPolySumDef_62 a x ≠ 0 ∧
      (∀ r : ℤ, mvpolyPolySumDef_62 (r • a) x = mvpolyPolySumDef_62 a x ^ r) ∧ (a ∈ MatrixLinearNs596 x ↔ mvpolyPolySumDef_62 a x = 1) ∧
      (a ∈ submoduleDef_150 C x ↔ ∃ c : C, algebraMap C F c = mvpolyPolySumDef_62 a x)) ∧
    ∀ x : ℕ → ι → F, (∀ m, PolynomialRingsNs300 (x m)) →
      (∀ a, a ∈ IsSubmoduleAbsEventuallyPred2 x ↔ ∀ᶠ m in hyp, mvpolyPolySumDef_62 a (x m) = 1) ∧
      (∀ a, a ∈ IsSubmoduleAbsEventuallyPred C x ↔ ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = mvpolyPolySumDef_62 a (x m)) ∧
      (∀ᶠ m in hyp, IsSubmoduleAbsEventuallyPred2 x ≤ MatrixLinearNs596 (x m)) ∧ (∀ᶠ m in hyp, IsSubmoduleAbsEventuallyPred C x ≤ submoduleDef_150 C (x m)) ∧
      PolynomialRingsNs300 (matrix_linear_le_lem_32 x) ∧ ∀ a, mvpolyPolySumDef_62 a (matrix_linear_le_lem_32 x) = Germ.ofFun fun m => mvpolyPolySumDef_62 a (x m)

def SchemesCurvesNs650 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule ℤ (ι → ℤ)),
    finrankSubmoduleSubmoduleDef_4 (B ⊔ L) + finrankSubmoduleSubmoduleDef_4 (B ⊓ L) = finrankSubmoduleSubmoduleDef_4 B + finrankSubmoduleSubmoduleDef_4 L ∧
    (∃ b : Fin (finrankSubmoduleSubmoduleDef_4 B) → ι → ℤ, LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = B) ∧
    (∃ J : Finset ι, J.card + finrankSubmoduleSubmoduleDef_4 B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ finrankSubmoduleSubmoduleDef_4 B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → ℤ, (r : ℤ) • a ∈ B) ∧
    (∀ q : ℤ, q ≠ 0 → (∀ a ∈ L, q • a ∈ B) → finrankSubmoduleSubmoduleDef_4 L ≤ finrankSubmoduleSubmoduleDef_4 B) ∧
    ∀ (κ : Type) [Fintype κ] (a : κ → ι → ℤ),
      (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      ∃ T : Finset κ, finrankSubmoduleSubmoduleDef_4 (B ⊔ L) ≤ T.card + finrankSubmoduleSubmoduleDef_4 B ∧ ∀ (C : Type) [Field C] [CharZero C] (lam : κ → C),
        (∑ l ∈ T, lam l • fun i => ((a l i : ℤ) : C)) ∈ submoduleSubmoduleDef_16 C B → ∀ l ∈ T, lam l = 0

def CoreArithmeticNs626 : Prop :=
  ∀ (α : Type) (O : ℕ → Set α) (P : ℕ → ℕ → α → Prop), (∀ m, (O m).Nonempty) →
    (∀ s : ℕ → α, (∀ m, s m ∈ O m) → ∃ t, ∀ᶠ m in hyp, P t m (s m)) →
      ∃ t0, ∀ᶠ m in hyp, ∀ s ∈ O m, ∃ t ≤ t0, P t m s

def ArtinGaloisNs1758 : Prop :=
  (∀ (C E E' ι : Type) [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E'] [Fintype ι]
    (x : ι → E) (y : ι → E'),
    (∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) → mvpolyPolyIdealDef_142 C y ≤ mvpolyPolyIdealDef_142 C x) ∧
  (∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι] [Fintype κ]
    (x : ι → E) (y : ι → E') (b : κ → ι → ℤ), PolynomialRingsNs300 x → PolynomialRingsNs300 y →
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      mvpolyPolyIdealDef_142 ℚ (tensorPower b x) = mvpolyPolyIdealDef_142 ℚ (tensorPower b y) ∧ mvpolyPolyIdealDef_142 ℚ x = mvpolyPolyIdealDef_142 ℚ y) ∧
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, tensorPower b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      mvpolyPolyIdealDef_142 C (Sum.elim p y) + mvpolyPolyIdealDef_142 ℚ (tensorPower b y) ≤ mvpolyPolyIdealDef_142 C p + mvpolyPolyIdealDef_142 ℚ y) ∧
  ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = mvpolyPolyIdealDef_142 C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i)

def MatrixLinearNs1630 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F],
    (∀ u v : F, 0 ≤ affineHeight u ∧ affineHeight (u * v) ≤ affineHeight u + affineHeight v ∧ affineHeight (u / v) ≤ affineHeight u + affineHeight v ∧
      affineHeight (u - 1) ≤ affineHeight u + 1 ∧ ∀ r : ℤ, affineHeight (u ^ r) = |(r : ℝ)| * affineHeight u) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (G : MvPolynomial ι ℤ),
      affineHeight (MvPolynomial.aeval y G) ≤ G.totalDegree * primeDef_4 y + AbelianHeightsNs446.G.mvpolyPolySuppDef_6 G) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (a : ι → ℤ) (T : ℝ), (∀ i, |(a i : ℝ)| ≤ T) →
      affineHeight (mvpolyPolySumDef_62 a y) ≤ T * primeDef_4 y) ∧
    ∀ (n : ℕ) (y : Fin n → F) (a : Fin n → ℤ) (H : ℝ) (Q : ℕ), PolynomialRingsNs300 y → (∀ i, affineHeight (y i) ≤ H) → a ≠ 0 →
      mvpolyPolySumDef_62 a y = 1 → 1 ≤ Q →
      (∃ b : Fin n → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ n) ∧ (∀ j, a j = 0 → b j = 0) ∧
        affineHeight (mvpolyPolySumDef_62 b y) ≤ n * H / Q) ∧
      (50 * (n : ℝ) * H * (matrix_linear_le_lem_12 y : ℝ) ^ 3 < Q → ∃ c : Fin n → ℤ, c ≠ 0 ∧ mvpolyPolySumDef_62 c y = 1 ∧
        (∀ j, |c j| ≤ 2 * (matrix_linear_le_lem_12 y : ℤ) ^ 2 * (Q : ℤ) ^ n) ∧ ∀ j, a j = 0 → c j = 0)

def MatrixLinearNs1214 : Prop :=
  ∀ (n : ℕ) (L : Submodule ℤ (Fin n → ℤ)) (T : ℕ), 1 ≤ T →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ ∀ j, |b j| ≤ (T : ℤ)) →
    (∃ b : Fin n → Fin n → ℤ, (∀ l, b l ∈ L) ∧ (∀ l j, |b l j| ≤ (T : ℤ)) ∧
      ∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) ∧
    (finrankSubmoduleSubmoduleDef_4 L < n → ∃ e : Fin n → ℤ, e ≠ 0 ∧ (∀ j, |e j| ≤ (T : ℤ) ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

def MatrixLinearNs1352 : Prop :=
  ∀ (n : ℕ) (x : Fin n → AlgebraicNumbers), (Set.range fun σ : polynomialRingsDef_1168 => val_lt_lem_128 σ x).Finite ∧
    (Set.range fun σ : polynomialRingsDef_1168 => val_lt_lem_128 σ x).ncard = matrix_linear_le_lem_12 x ∧ 1 ≤ matrix_linear_le_lem_12 x ∧
    ∀ σ : polynomialRingsDef_1168, MatrixLinearNs596 (val_lt_lem_128 σ x) = MatrixLinearNs596 x ∧ matrix_linear_le_lem_12 (val_lt_lem_128 σ x) = matrix_linear_le_lem_12 x ∧ (∀ i, affineHeight (val_lt_lem_128 σ x i) = affineHeight (x i)) ∧
      ∀ a, mvpolyPolySumDef_62 a (val_lt_lem_128 σ x) = σ (mvpolyPolySumDef_62 a x)

def IsMatrixExistsPred210 : Prop :=
  ∀ (C F κ : Type) [Field C] [Field F] [CharZero C] [Algebra C F] (y : κ → F),
    AlgebraicIndependent C y → ∀ v : κ → F, ∃ δ : Derivation C F F, ∀ k, δ (y k) = v k

def CoreArithmeticNs1856 : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ι → F) (γ : ι → C) (w : F), PolynomialRingsNs300 η →
    (∀ δ : Derivation C F F, δ w = ∑ i, γ i • (δ (η i) / η i)) → γ ∈ submoduleSubmoduleDef_16 C (submoduleDef_150 C η)

def IsMvpolyPolyFinrankExistsPred16 : Prop :=
  ∀ (C F ι L Z : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    [Fintype L] [Fintype Z] (Δ : Set (Derivation C F F)) (η : ι → F) (c : L → ι → C) (w : L → F)
    (D : Z → Derivation C F F) (primeDef_258 : Z → ι), PolynomialRingsNs300 η →
    (∀ f : F, (∀ δ ∈ Δ, δ f = 0) → ∃ a : C, algebraMap C F a = f) →
    (∀ lam : L → C, (∑ l, lam l • c l) ∈ submoduleSubmoduleDef_16 C (submoduleDef_150 C η) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, c l i • (δ (η i) / η i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (η (primeDef_258 k')) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ mvpolyPolyIdealDef_142 C (Sum.elim η w)

def IsDisjointCardExistsPred : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ℕ → ι → F), (∀ m, PolynomialRingsNs300 (η m)) →
      ∀ᶠ m in hyp, finrankSubmoduleSubmoduleDef_4 (submoduleDef_150 C (η m)) + mvpolyPolyIdealDef_142 C (η m) ≤ finrankSubmoduleSubmoduleDef_4 (IsSubmoduleAbsEventuallyPred C η) + artinGaloisDef_1206 C η

def IsArtinGaloisEqPred1880 : Prop := WittSubspaceNs1172 → ArtinGaloisNs1758 → IsMatrixExistsPred210 → CoreArithmeticNs1856
def IsArtinGaloisEqPred2158 : Prop := ArtinGaloisNs1758 → CoreArithmeticNs1856 → IsMvpolyPolyFinrankExistsPred16
def IsArtinGaloisEqPred466 : Prop := WittSubspaceNs1172 → SchemesCurvesNs650 → ArtinGaloisNs1758 → IsMatrixExistsPred210 → IsMvpolyPolyFinrankExistsPred16 → IsDisjointCardExistsPred

def ArtinGaloisNs2700 {n : ℕ} (x : ℕ → Fin n → AlgebraicNumbers) : Prop := 0 < n ∧ (∀ m, PolynomialRingsNs300 (x m)) ∧ IsSubmoduleAbsEventuallyPred2 x = ⊥ ∧ IsLinIndepSubmoduleEventuallyPred x

def MatrixLinearNs328 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbers), (∀ k < n, MatrixLinearNs2520 k) → (∀ m, PolynomialRingsNs300 (x m)) → IsSubmoduleAbsEventuallyPred2 x = ⊥ →
    (∀ᶠ m in hyp, mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 x) < finrankSubmoduleSubmoduleDef_4 (MatrixLinearNs596 (x m))) → ArtinGaloisNs2700 x

def CoreArithmeticNs180 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbers), ArtinGaloisNs2700 x → (∀ σ : ℕ → polynomialRingsDef_1168, ArtinGaloisNs2700 fun m => val_lt_lem_128 (σ m) (x m)) ∧
    ∀ L : ℕ, ∀ᶠ m in hyp, IsArtinGaloisEqZeroPred14 (x m) L

def LinearRecurrenceNs110 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbers), ArtinGaloisNs2700 x → ∀ B : Submodule ℤ (Fin n → ℤ), finrankSubmoduleSubmoduleDef_4 B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin k) ℤ), (∀ l, b l ∈ B) ∧ (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (tensorPower b (x m)) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (tensorPower b (x m)) (g i) * mvpolyPolySumDef_62 (α i) (x m) = 0

def IsArtinGaloisEqPred278 : Prop := WittSubspaceNs1172 → SchemesCurvesNs650 → MatrixLinearNs328
def IsArtinGaloisEqPred1750 : Prop := WittSubspaceNs1172 → SchemesCurvesNs650 → ArtinGaloisNs1758 → MatrixLinearNs1352 → CoreArithmeticNs180
def IsArtinGaloisEqPred1340 : Prop := WittSubspaceNs1172 → SchemesCurvesNs650 → ArtinGaloisNs1758 → LinearRecurrenceNs110

abbrev coreArithmeticDef_2528 : Type := FractionRing (PowerSeries ℂ)

def artinGaloisDef_164 {ι : Type} (f : ι → PowerSeries ℂ) : ι → coreArithmeticDef_2528 := fun i => algebraMap (PowerSeries ℂ) coreArithmeticDef_2528 (f i)

def IsDerivEqPred8 {k c : ℕ} (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) : Prop :=
  (∀ j, PowerSeries.derivative (R := ℂ) (η j) = PowerSeries.derivative (R := ℂ) (W j) * η j) ∧
    (∃ j, PowerSeries.derivative (R := ℂ) (W j) ≠ 0) ∧
    ∀ l l', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      MvPolynomial.aeval ![∑ j, a l j • W j, ∑ j, a l' j • W j] H = 0

def SchemesCurvesNs34 : Prop :=
  ∀ (k c : ℕ) (pr : Fin 0 → Fin 0 × Fin 0) (PolynomialRingsNs1066 : Finset (MvPolynomial (TensorLiouvilleNs66.MatrixLinearNs218.CoreArithmeticNs2294 0 k) ℂ))
    (a : Fin c → Fin k → ℤ) (p : TensorLiouvilleNs66.MatrixLinearNs218.CoreArithmeticNs2294 0 k → ℂ), TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolyPropPred58 pr PolynomialRingsNs1066 a p →
      ∃ η W : Fin k → PowerSeries ℂ, IsDerivEqPred8 a η W ∧
        (∀ j, PowerSeries.constantCoeff (η j) = TensorLiouvilleNs66.F.complexAnalyticDef_42 (p (Sum.inr j))) ∧
        ∀ G ∈ PolynomialRingsNs1066, MvPolynomial.aeval (Sum.elim Fin.elim0 η) G = 0

def IsSubmoduleLePred8 {k : ℕ} (L : Submodule ℤ (Fin k → ℤ)) (y : Fin k → ℂ) (η : Fin k → coreArithmeticDef_2528) : Prop :=
  finrankSubmoduleSubmoduleDef_4 (submoduleDef_150 ℂ η) < k ∧ finrankSubmoduleSubmoduleDef_4 (submoduleDef_150 ℂ η ⊔ L) ≤ finrankSubmoduleSubmoduleDef_4 (submoduleDef_150 ℂ η) + mvpolyPolyIdealDef_142 ℂ η ∧
    ∀ b ∈ submoduleDef_150 ℂ η, mvpolyPolySumDef_62 b η = algebraMap ℂ coreArithmeticDef_2528 (mvpolyPolySumDef_62 b y)

def ArtinGaloisNs674 : Prop :=
  ∀ (k c : ℕ) (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) (L : Submodule ℤ (Fin k → ℤ)),
    IsDerivEqPred8 a η W → (∀ j, PowerSeries.constantCoeff (η j) ≠ 0) →
    (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      IsSubmoduleLePred8 L (fun j => PowerSeries.constantCoeff (η j)) (artinGaloisDef_164 η)

def CoreArithmeticNs1042 {n : ℕ} (x : ℕ → Fin n → AlgebraicNumbers) : Prop :=
  ∃ (σ : ℕ → polynomialRingsDef_1168) (η : ℕ → Fin n → coreArithmeticDef_2528), (∀ m, PolynomialRingsNs300 (η m)) ∧
    (∀ G : MvPolynomial (Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (η m) G = 0) ∧
    ∀ᶠ m in hyp, IsSubmoduleLePred8 (MatrixLinearNs596 (x m)) (fun j => ((val_lt_lem_128 (σ m) (x m) j : AlgebraicNumbers) : ℂ)) (η m)

def MatrixLinearNs1582 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbers), ArtinGaloisNs2700 x → (∃ j : ℕ, ∀ᶠ m in hyp, primeDef_4 (x m) ≤ (CombinatoricsGraphNs270 x m : ℝ) ^ j) → CoreArithmeticNs1042 x

def PolynomialRingsNs1868 : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbers), ArtinGaloisNs2700 x → CoreArithmeticNs1042 x → False

def IsArtinGaloisEqPred1164 : Prop := WittSubspaceNs1172 → SchemesCurvesNs650 → ArtinGaloisNs1758 → IsMvpolyPolyFinrankExistsPred16 → ArtinGaloisNs674
def IsArtinGaloisEqPred1202 : Prop := WittSubspaceNs1172 → MatrixLinearNs1630 → MatrixLinearNs1214 → MatrixLinearNs1352 → SchemesCurvesNs34 → ArtinGaloisNs674 → TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolyCardExistsPred → MatrixLinearNs1582
def IsArtinGaloisEqPred398 : Prop := WittSubspaceNs1172 → SchemesCurvesNs650 → ArtinGaloisNs1758 → MatrixLinearNs1352 → IsDisjointCardExistsPred → PolynomialRingsNs1868

def IsPrimeSpectrumIdealNormIdealExistsPred34 (F : Type) [Field F] [NumberField F] {ι : Type} (y : ι → F) (θ : ℝ) : Prop :=
  ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, ∃ i, v.valuation F (y i) ≠ 1) →
    ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * θ

def IsArtinGaloisExistsPred526 {F : Type} [Field F] [CharZero F] {n : ℕ} (u : Fin n → F) (θ : ℝ) : Prop :=
  ∀ σ : F ≃ₐ[ℚ] F, val_lt_lem_128 σ u ≠ u → ∃ b : Fin n → ℤ, mvpolyPolySumDef_62 b (val_lt_lem_128 σ u / u) ≠ 1 ∧ affineHeight (mvpolyPolySumDef_62 b (val_lt_lem_128 σ u / u)) ≤ θ

def PolynomialRingsNs244 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (n Q : ℕ) (u : Fin n → F), PolynomialRingsNs300 u → 1 ≤ Q →
    IsArtinGaloisEqZeroPred14 u (Q ^ (n * n)) → IsArtinGaloisExistsPred526 u (2 * n * primeDef_4 u / Q)

def BinaryPolynomial : Prop :=
  ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (y : ι → F), PolynomialRingsNs300 y →
    IsPrimeSpectrumIdealNormIdealExistsPred34 F y (2 * primeDef_4 y) ∧ (∀ L : ℕ, 1 ≤ L → IsArtinGaloisEqZeroPred14 y L → IsPrimeSpectrumIdealNormIdealExistsPred34 F y (2 * primeDef_4 y / L)) ∧
    0 ≤ finrankLogDef F y ∧ 0 ≤ discrFinrankLogDef F ∧
    (∀ (κ : Type) [Fintype κ] (f : κ → ι), finrankLogDef F (y ∘ f) ≤ finrankLogDef F y) ∧
    ∀ (κ κ' : Type) (z : κ → F) (z' : κ' → F) (θ θ' : ℝ), IsPrimeSpectrumIdealNormIdealExistsPred34 F z θ → IsPrimeSpectrumIdealNormIdealExistsPred34 F z' θ' →
      (∀ v : HeightOneSpectrum (𝓞 F), (∀ i, v.valuation F (z i) = 1) → (∀ i, v.valuation F (z' i) = 1) →
        ∀ i, v.valuation F (y i) = 1) → finrankLogDef F y ≤ θ + θ'

def up {towerBound : Type} [Field towerBound] [Algebra ℚ towerBound] {F : IntermediateField ℚ towerBound} {n : ℕ} (u : Fin n → F) :
    Fin n → towerBound := fun i => (u i : towerBound)

def MatrixLinearNs1854 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [NumberField towerBound] [IsGalois ℚ towerBound] (F : IntermediateField ℚ towerBound) (n μ : ℕ)
    (u : Fin n → F) (θ : ℝ) (H : Subgroup (towerBound ≃ₐ[ℚ] towerBound)), PolynomialRingsNs300 u → 0 ≤ θ → IsPrimeSpectrumIdealNormIdealExistsPred34 F u θ → IsArtinGaloisExistsPred526 (up u) θ →
    F.fixingSubgroup ≤ H → ((fun σ => val_lt_lem_128 σ (up u)) '' (H : Set (towerBound ≃ₐ[ℚ] towerBound))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, ∃ w : HeightOneSpectrum (𝓞 towerBound), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (towerBound ≃ₐ[ℚ] towerBound) w.asIdeal ∧ val_lt_lem_128 σ (up u) ≠ up u) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def CoreArithmeticNs1156 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [NumberField towerBound] [IsGalois ℚ towerBound] (F : IntermediateField ℚ towerBound) (n D : ℕ)
    (u : Fin n → F) (θ : ℝ), PolynomialRingsNs300 u → 0 ≤ θ → IsPrimeSpectrumIdealNormIdealExistsPred34 F u θ → IsArtinGaloisExistsPred526 (up u) θ → Module.finrank ℚ F ≤ D →
    ∀ Ps : Finset ℕ, (∀ p ∈ Ps, p.Prime ∧ ∃ w : HeightOneSpectrum (𝓞 towerBound), (p : 𝓞 towerBound) ∈ w.asIdeal ∧
        ∃ σ ∈ Ideal.inertia (towerBound ≃ₐ[ℚ] towerBound) w.asIdeal, val_lt_lem_128 σ (up u) ≠ up u) →
      ∑ p ∈ Ps, Real.log p ≤ 3 * (D : ℝ) ^ 3 * (θ + 1)

def PolynomialRingsNs612 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [NumberField towerBound] [IsGalois ℚ towerBound] (K : IntermediateField ℚ towerBound) (n μ : ℕ)
    (s : Fin n → K) (θ : ℝ) (H : Subgroup (towerBound ≃ₐ[ℚ] towerBound)) (Ps : Finset ℕ), PolynomialRingsNs300 s → 0 ≤ θ → IsPrimeSpectrumIdealNormIdealExistsPred34 K s θ →
    IsArtinGaloisExistsPred526 (up s) θ → IntermediateField.adjoin ℚ (Set.range (up s)) = K → K.fixingSubgroup ≤ H →
    ((fun σ => val_lt_lem_128 σ (up s)) '' (H : Set (towerBound ≃ₐ[ℚ] towerBound))).ncard ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 towerBound),
      (p : 𝓞 towerBound) ∈ w.asIdeal → Ideal.inertia (towerBound ≃ₐ[ℚ] towerBound) w.asIdeal ≤ H) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      discrFinrankLogDef K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      discrFinrankLogDef K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def ConvexMeasureConeNs2 {n : ℕ} (s u : Fin n → AlgebraicNumbers) (Y : ℝ) : Set polynomialRingsDef_1168 :=
  {σ | (∀ (τ : polynomialRingsDef_1168) (i : Fin n), σ (τ (u i)) = τ (u i)) ∧ ∀ τ τ' : polynomialRingsDef_1168,
    (∀ k, affineHeight (τ (s k) / τ' (s k)) ≤ Y) → ∀ l, σ (τ (s l) / τ' (s l)) = τ (s l) / τ' (s l)}

def AbsVariant {n : ℕ} (s u : Fin n → AlgebraicNumbers) (Y : ℝ) : Set (Fin n → AlgebraicNumbers) := (fun σ => val_lt_lem_128 σ s) '' ConvexMeasureConeNs2 s u Y

def AlgClosureLoc10 {n : ℕ} (s : Fin n → AlgebraicNumbers) (μ : ℕ) (CoreArithmeticNs3744 E θ : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* AlgebraicNumbers) (s' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (s' i) = s i) ∧ Module.finrank ℚ K = matrix_linear_le_lem_12 s ∧
      Module.finrank K1 K ≤ μ ∧ discrFinrankLogDef K1 ≤ CoreArithmeticNs3744 ∧ discrFinrankLogDef K ≤ E ∧ IsPrimeSpectrumIdealNormIdealExistsPred34 K s' θ

def ArtinGaloisNs2836 : Prop :=
  ∀ (n μ CoreArithmeticNs1878 IsValProdExistsPred : ℕ) (s : Fin n → AlgebraicNumbers) (A : Fin n → Fin n → ℤ) (Y : ℝ), 0 < n → PolynomialRingsNs300 s → 1 ≤ CoreArithmeticNs1878 → 1 ≤ IsValProdExistsPred →
    0 ≤ Y → IsArtinGaloisEqZeroPred14 s (CoreArithmeticNs1878 ^ (n * n)) → IsArtinGaloisEqZeroPred14 (tensorPower A s) (IsValProdExistsPred ^ (n * n)) → (AbsVariant s (tensorPower A s) Y).ncard ≤ μ →
      AlgClosureLoc10 s μ (10 * n * (matrix_linear_le_lem_12 s : ℝ) ^ 9 * (Y + 2 * n * primeDef_4 (tensorPower A s) / IsValProdExistsPred + 1))
        (10 * n * (matrix_linear_le_lem_12 s : ℝ) ^ 9 * (Y + 2 * n * primeDef_4 (tensorPower A s) / IsValProdExistsPred + 1) +
          μ * (2 * n * primeDef_4 s / CoreArithmeticNs1878 + 2 * (μ : ℝ) ^ 2 * (2 * n * primeDef_4 s / CoreArithmeticNs1878 + 1))) (2 * n * primeDef_4 s / CoreArithmeticNs1878)

def Proj {n : ℕ} (x : ℕ → Fin n → AlgebraicNumbers) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) : Prop :=
  ∃ ideal_zmod_eventually_lem : ℕ, ∀ᶠ m in hyp, (∀ l i, |A m l i| ≤ (X m : ℤ) ^ ideal_zmod_eventually_lem) ∧
    ∃ q : ℤ, q ≠ 0 ∧ ∀ a ∈ MatrixLinearNs596 (x m), ∑ l, a l • A m l = q • a

def AbelianHeightsNs278 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbers) (X : ℕ → ℕ), (∀ m, PolynomialRingsNs300 (x m)) → (∀ m, 2 ≤ X m) →
    ∃ A : ℕ → Fin n → Fin n → ℤ, Proj x X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, IsArtinGaloisEqZeroPred14 (tensorPower (A m) (x m)) (X m ^ j)

def IsArtinGaloisEqPred892 : Prop := WittSubspaceNs1172 → SchemesCurvesNs650 → MatrixLinearNs1630 → MatrixLinearNs1214 → PolynomialRingsNs244
def IsArtinGaloisEqPred1674 : Prop := WittSubspaceNs1172 → BinaryPolynomial
def IsArtinGaloisEqPred880 : Prop := WittSubspaceNs1172 → MatrixLinearNs1630 → BinaryPolynomial → MatrixLinearNs1854
def IsArtinGaloisEqPred294 : Prop := MatrixLinearNs1854 → CoreArithmeticNs1156
def IsArtinGaloisEqPred1936 : Prop := MatrixLinearNs1854 → PolynomialRingsNs612
def IsArtinGaloisEqPred616 : Prop := WittSubspaceNs1172 → MatrixLinearNs1630 → MatrixLinearNs1352 → PolynomialRingsNs244 → BinaryPolynomial → CoreArithmeticNs1156 → PolynomialRingsNs612 → ArtinGaloisNs2836
def IsMvpolyPolyEqPred14 : Prop := WittSubspaceNs1172 → AbelianHeightsNs278

def IsMvpolyPolyCoeffLePred6 {I : Type} (m : Polynomial (MvPolynomial I ℤ)) (δ : ℕ) : Prop :=
  m.natDegree ≤ δ ∧ ∀ i, AbelianHeightsNs446.G.CoreArithmeticNs2664 (m.coeff i) δ

def zmodDef_250 {I F : Type} [Field F] (t : I → F) (u : F) (m : Polynomial (MvPolynomial I ℤ)) : F :=
  Polynomial.eval₂ (MvPolynomial.aeval t : MvPolynomial I ℤ →ₐ[ℤ] F).toRingHom u m

def ArtinGaloisNs1956 : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (I F : Type) [Field F] (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I ℤ)) (G : MvPolynomial ι ℤ) (δ : ℕ), 2 ≤ δ →
    (∀ j, 1 ≤ (m j).natDegree ∧ IsMvpolyPolyCoeffLePred6 (m j) δ ∧ zmodDef_250 t (η j) (m j) = 0) → AbelianHeightsNs446.G.CoreArithmeticNs2664 G δ →
      ∃ R : Polynomial (MvPolynomial I ℤ), R ≠ 0 ∧ IsMvpolyPolyCoeffLePred6 R (δ ^ c) ∧ zmodDef_250 t (MvPolynomial.aeval η G) R = 0

def ArtinGaloisNs2232 : Prop :=
  ∀ (A B L : Type) [CommRing A] [CommRing B] [IsDomain B] [Field L] [IsAlgClosed L] [Algebra A B]
    [Algebra.IsIntegral A B], Function.Injective (algebraMap A B) →
      ∀ φ : A →+* L, ∃ ψ : B →+* L, ∀ a, ψ (algebraMap A B a) = φ a

def ArtinGaloisNs1226 : Prop :=
  ∀ (I ι : Type) [Fintype ι] (t z : I → ℂ) (y : ι → ℂ) (m : ι → Polynomial (MvPolynomial I ℤ)),
    AlgebraicIndependent ℚ t → (∀ j, MvPolynomial.aeval z (m j).leadingCoeff ≠ 0 ∧ zmodDef_250 z (y j) (m j) = 0) →
      ∃ η : ι → ℂ, (∀ j, zmodDef_250 t (η j) (m j) = 0) ∧ ∀ G : MvPolynomial (I ⊕ ι) ℤ,
        MvPolynomial.aeval (Sum.elim t η) G = 0 → MvPolynomial.aeval (Sum.elim z y) G = 0

def ArtinGaloisNs2846 : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℤ, AbelianHeightsNs446.G.CoreArithmeticNs2664 G (X m ^ j) →
      (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G) → affineHeight (MvPolynomial.aeval (y m) G) ≤ (X m : ℝ) ^ j')

def MvpolyPolyAbsStruct16 : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → AlgebraicNumbers) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m, PolynomialRingsNs300 (y m)) →
    ∃ η : ℕ → ι → ℂ, (∀ m, PolynomialRingsNs300 (η m)) ∧
      (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval (matrix_linear_le_lem_32 η) G = 0 ↔ MvPolynomial.aeval (matrix_linear_le_lem_32 y) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → ℤ, (∀ i, |a i| ≤ (X m : ℤ) ^ j) →
        (mvpolyPolySumDef_62 a (y m) = 1 → mvpolyPolySumDef_62 a (η m) = 1) ∧ (a ∈ submoduleDef_150 AlgebraicNumbers (η m) → affineHeight (mvpolyPolySumDef_62 a (y m)) ≤ (X m : ℝ) ^ j')

def core_arithmetic_eq_lem_17920 {k n : ℕ} (i : Fin k) (L : Submodule ℤ (Fin k × Fin n → ℤ)) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ {a | ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)}

def SchemesCurvesNs194 : Prop :=
  ∀ k n : ℕ, (∀ L : Submodule ℤ (Fin k × Fin n → ℤ), finrankSubmoduleSubmoduleDef_4 L = ∑ i, finrankSubmoduleSubmoduleDef_4 (core_arithmetic_eq_lem_17920 i L) ∧ ∀ i a, a ∈ core_arithmetic_eq_lem_17920 i L ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
    ∀ (C E : Type) [Field C] [Field E] [Algebra C E] (y : Fin k × Fin n → E) (e : Fin k → ℕ),
      (∀ i, mvpolyPolyIdealDef_142 C (Sum.elim (fun p : {p : Fin k × Fin n // p.1 < i} => y p) fun l => y (i, l)) ≤
        mvpolyPolyIdealDef_142 C (fun p : {p : Fin k × Fin n // p.1 < i} => y p) + e i) → mvpolyPolyIdealDef_142 C y ≤ ∑ i, e i

def IsArtinGaloisPropPred140 {n : ℕ} (X : ℕ → ℕ) (s : ℕ → ℕ → Fin n → AlgebraicNumbers) (i : ℕ) (r : ℕ) (φ : Fin n → Fin i → Fin n → ℤ)
    (j m : ℕ) (s' : Fin n → AlgebraicNumbers) : Prop :=
  0 < r ∧ ∀ l, affineHeight (s' l ^ r / ∏ k : Fin i, mvpolyPolySumDef_62 (φ l k) (s k m)) ≤ (X m : ℝ) ^ j

def MatrixLinearNs1518 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbers) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) (σ : ℕ → ℕ → polynomialRingsDef_1168), ArtinGaloisNs2700 x →
    (∀ m, 2 ≤ X m) → Proj x X A → (∀ k m, tensorPower (A m) (val_lt_lem_128 (σ k m) (x m)) = tensorPower (A m) (x m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        IsArtinGaloisPropPred140 X (fun k m => val_lt_lem_128 (σ k m) (x m)) i r φ j m (val_lt_lem_128 (σ i m) (x m))

def ConvexMeasureNs702 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbers) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), ArtinGaloisNs2700 x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : polynomialRingsDef_1168 → Fin (t0 + 1), ∀ σ τ : polynomialRingsDef_1168,
      tensorPower (A m) (val_lt_lem_128 σ (x m)) = tensorPower (A m) (x m) → tensorPower (A m) (val_lt_lem_128 τ (x m)) = tensorPower (A m) (x m) → cl σ = cl τ →
        ∀ l, affineHeight (σ (x m l) / τ (x m l)) ≤ (X m : ℝ) ^ j

def CoreArithmeticNs1822 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbers) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), ArtinGaloisNs2700 x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (AbsVariant (x m) (tensorPower (A m) (x m)) ((X m : ℝ) ^ j)).ncard ≤ μ

def IsArtinGaloisEqPred210 : Prop := ArtinGaloisNs2232 → ArtinGaloisNs1226
def IsArtinGaloisEqPred416 : Prop := ArtinGaloisNs1956 → ArtinGaloisNs1226 → ArtinGaloisNs2846
def IsArtinGaloisEqPred866 : Prop := WittSubspaceNs1172 → ArtinGaloisNs2846 → MvpolyPolyAbsStruct16
def IsArtinGaloisEqPred1534 : Prop := WittSubspaceNs1172 → SchemesCurvesNs650 → ArtinGaloisNs1758 → MatrixLinearNs1352 → IsDisjointCardExistsPred → CoreArithmeticNs180 → MvpolyPolyAbsStruct16 → SchemesCurvesNs194 → MatrixLinearNs1518
def IsArtinGaloisEqPred2030 : Prop := WittSubspaceNs1172 → CoreArithmeticNs626 → MatrixLinearNs1630 → MatrixLinearNs1518 → ConvexMeasureNs702
def IsArtinGaloisEqPred78 : Prop := WittSubspaceNs1172 → SchemesCurvesNs650 → MatrixLinearNs1352 → LinearRecurrenceNs110 → ConvexMeasureNs702 → CoreArithmeticNs1822

def ConvexMeasureConeNs24 {n : ℕ} (x : ℕ → Fin n → AlgebraicNumbers) : Prop := ∀ j : ℕ, ∀ᶠ m in hyp, (CombinatoricsGraphNs270 x m : ℝ) ^ j < primeDef_4 (x m)

def CoreArithmeticNs198 {n : ℕ} (x : ℕ → Fin n → AlgebraicNumbers) : Prop :=
  ∃ μ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    AlgClosureLoc10 (x m) μ (primeDef_4 (x m) / (CombinatoricsGraphNs270 x m : ℝ) ^ j) (ε * primeDef_4 (x m)) (ε * primeDef_4 (x m))

def CoreArithmeticNs3744 : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbers), ArtinGaloisNs2700 x → ConvexMeasureConeNs24 x → CoreArithmeticNs198 x
def EuclideanPlaneR2 : Prop := IsFinrankSumExistsPred2 → ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbers), ArtinGaloisNs2700 x → ConvexMeasureConeNs24 x → CoreArithmeticNs198 x → False
def IsArtinGaloisEqPred1462 : Prop := MatrixLinearNs1630 → MatrixLinearNs1352 → CoreArithmeticNs180 → ArtinGaloisNs2836 → AbelianHeightsNs278 → CoreArithmeticNs1822 → CoreArithmeticNs3744
def IsArtinGaloisEqPred1708 : Prop := WittSubspaceNs1172 → SchemesCurvesNs650 → MatrixLinearNs1630 → MatrixLinearNs1352 → LinearRecurrenceNs110 → BinaryPolynomial → EuclideanPlaneR2

theorem artin_galois_eq_lem_7144 (m1 : MatrixLinearNs328) (matrix_linear_eq_lem_12938 : MatrixLinearNs1582) (combinatoricsGraphDef_634 : PolynomialRingsNs1868) (e1 : CoreArithmeticNs3744) (e2 : EuclideanPlaneR2) (h : IsFinrankSumExistsPred2) (n : ℕ) : MatrixLinearNs2520 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx h0
    by_contra hc
    have hb : ArtinGaloisNs2700 x := m1 n x ih hx h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, primeDef_4 (x m) ≤ (CombinatoricsGraphNs270 x m : ℝ) ^ j
    · exact combinatoricsGraphDef_634 n x hb (matrix_linear_eq_lem_12938 n x hb hs)
    · have hl : ConvexMeasureConeNs24 x := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h n x hb hl (e1 n x hb hl)

def ArtinGaloisStruct566 : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ℕ → ι → AlgebraicNumbers), (∀ m, PolynomialRingsNs300 (x m)) →
    ∀ᶠ m in hyp, finrankSubmoduleSubmoduleDef_4 (MatrixLinearNs596 (x m)) ≤ finrankSubmoduleSubmoduleDef_4 (IsSubmoduleAbsEventuallyPred2 x) + mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 x)

def MatrixLinearNs352 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → ℂ) (t : κ → ℂ) (f : MvPolynomial (ι ⊕ κ) ℤ),
    AlgebraicIndependent ℚ t → MvPolynomial.aeval (Sum.elim x t) f ≠ 0 →
      ∃ (z : ι ⊕ κ → AlgebraicNumbers) (r : ℕ), 0 < r ∧ (∀ k, z (Sum.inr k) ^ r = 1) ∧ MvPolynomial.aeval z f ≠ 0 ∧
        ∀ G : MvPolynomial (ι ⊕ κ) ℤ, MvPolynomial.aeval (Sum.elim x t) G = 0 → MvPolynomial.aeval z G = 0

def PolynomialRingsNs1402 : Prop :=
  ∀ (E ι κ : Type) [Field E] [CharZero E] [Fintype ι] [Fintype κ] (x : ι → E) (T : κ → E), PolynomialRingsNs300 x →
    AlgebraicIndependent ℚ T → ∃ k : ℕ, ∀ (a : ι → ℤ) (c : κ → ℤ),
      mvpolyPolySumDef_62 a x * mvpolyPolySumDef_62 c (fun i => T i + (k : E)) = 1 → c = 0

def CardStruct86 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ℕ → ι → ℂ) (T : ℕ → κ → ℂ), (∀ m, PolynomialRingsNs300 (x m)) →
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      finrankSubmoduleSubmoduleDef_4 (MatrixLinearNs596 (x m)) + Fintype.card κ ≤ finrankSubmoduleSubmoduleDef_4 (IsSubmoduleAbsEventuallyPred2 x) + mvpolyPolyIdealDef_142 ℚ (Sum.elim (matrix_linear_le_lem_32 x) (matrix_linear_le_lem_32 T))

def IsMvpolyPolyIdealExistsPred44 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), WittSubspaceNs24 p → ∃ S : Finset (Fin n → ℤ),
    (∀ a ∈ S, ∃ x ∈ artinGaloisDef_1596 p, prod_eq_lem_2 a x ≠ 1) ∧ ∀ q, WittSubspaceNs24 q → p ≤ q → defect q < defect p →
      ∃ a ∈ S, ∀ x ∈ artinGaloisDef_1596 q, prod_eq_lem_2 a x = 1

def IsArtinGaloisEqPred1422 : Prop := WittSubspaceNs1172 → SchemesCurvesNs650 → ArtinGaloisNs1758 → (∀ n, MatrixLinearNs2520 n) → ArtinGaloisStruct566
def IsArtinGaloisEqPred368 : Prop := ArtinGaloisNs1758 → ArtinGaloisNs2232 → MatrixLinearNs352
def IsArtinGaloisEqPred74 : Prop := WittSubspaceNs1172 → PolynomialRingsNs1402
def IsArtinGaloisEqPred312 : Prop := WittSubspaceNs1172 → SchemesCurvesNs650 → ArtinGaloisNs1758 → MatrixLinearNs352 → PolynomialRingsNs1402 → ArtinGaloisStruct566 → CardStruct86
def IsArtinGaloisEqPred598 : Prop := WittSubspaceNs1172 → SchemesCurvesNs650 → ArtinGaloisNs1758 → CardStruct86 → IsMvpolyPolyIdealExistsPred44
def IsArtinGaloisEqPred2058 : Prop := WittSubspaceNs1172 → (IsFinrankSumExistsPred2 → IsMvpolyPolyIdealExistsPred44) → IsMvpolyPolyIdealExistsPred86
def IsArtinGaloisEqPred220 : Prop := IsMvpolyPolyIdealExistsPred86 → IsMvpolyPolyIdealLePred22
def IsArtinGaloisEqPred1158 : Prop := WittSubspaceNs1172 → SchemesCurvesNs650 → (IsFinrankSumExistsPred2 → IsMvpolyPolyIdealExistsPred44) → IsMvpolyPolyIdealExistsPred176
def IsConvexMeasureEqPred158 : Prop := BinaryPolynomial → IsAbelianHeightsEqPred584 ∧ IsAbelianHeightsEqPred306

theorem matrix_linear_prop_lem_2180 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (polynomial_rings_eq_lem_4406 : SchemesCurvesNs650) (polynomial_rings_eq_lem_3516 : CoreArithmeticNs626) (polynomial_rings_exists_lem_690 : ArtinGaloisNs1758) (core_arithmetic_le_lem_4402 : MatrixLinearNs1630) (val_fld_2500 : MatrixLinearNs1214) (val_fld_2352 : MatrixLinearNs1352) (ext : IsMatrixExistsPred210)
    (res : IsArtinGaloisEqPred1880) (matrixDef_332 : IsArtinGaloisEqPred2158) (wz : IsArtinGaloisEqPred466) (m1 : IsArtinGaloisEqPred278) (log_sum_prod_exists_lem : IsArtinGaloisEqPred1750) (abelian_heights_eq_lem_2914 : IsArtinGaloisEqPred1340) (c1 : SchemesCurvesNs34) (c2 : IsArtinGaloisEqPred1164)
    (matrix_linear_eq_lem_12938 : IsArtinGaloisEqPred1202) (combinatoricsGraphDef_634 : IsArtinGaloisEqPred398) (h_step_hyp_56044 : TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolyCardExistsPred) (p1 : IsArtinGaloisEqPred892) (p2 : IsArtinGaloisEqPred1674) (core_arithmetic_ne_zero_lem_70 : IsArtinGaloisEqPred880) (matrix_linear_le_lem_512 : IsArtinGaloisEqPred294)
    (core_arithmetic_iff_lem_736 : IsArtinGaloisEqPred1936) (matrix_linear_eq_lem_10522 : IsArtinGaloisEqPred616) (val_fld_5902 : IsMvpolyPolyEqPred14) (r1 : ArtinGaloisNs1956) (r2 : ArtinGaloisNs2232) (matrix_linear_le_lem_238 : IsArtinGaloisEqPred210) (matrix_linear_le_lem_1950 : IsArtinGaloisEqPred416) (prop_fld_1584 : IsArtinGaloisEqPred866)
    (val_fld_864 : SchemesCurvesNs194) (prop_fld_2136 : IsArtinGaloisEqPred1534) (prop_fld_1418 : IsArtinGaloisEqPred2030) (prop_fld_2338 : IsArtinGaloisEqPred78) (e1 : IsArtinGaloisEqPred1462) (e2 : IsArtinGaloisEqPred1708) (linear_recurrence_eq_lem_476 : IsArtinGaloisEqPred1422) (t2 : IsArtinGaloisEqPred368)
    (matrix_linear_le_lem_2088 : IsArtinGaloisEqPred74) (IsNormNormLePred : IsArtinGaloisEqPred312) (matrix_linear_le_lem_2040 : IsArtinGaloisEqPred598) (prop_fld_2268 : IsArtinGaloisEqPred2058) (opt : IsArtinGaloisEqPred220) (h_step_hyp_6772 : IsArtinGaloisEqPred1158) (rel : IsConvexMeasureEqPred158) :
    IsMvpolyPolyIdealExistsPred176 ∧ IsMvpolyPolyIdealExistsPred86 ∧ IsMvpolyPolyIdealLePred22 ∧ IsAbelianHeightsEqPred584 ∧ IsAbelianHeightsEqPred306 := by
  have h_log_hyp_334 := matrixDef_332 polynomial_rings_exists_lem_690 (res mvpoly_poly_eq_lem_1986 polynomial_rings_exists_lem_690 ext)
  have val_fld_454 := wz mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690 ext h_log_hyp_334
  have hM2 := log_sum_prod_exists_lem mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690 val_fld_2352
  have hM3 := abelian_heights_eq_lem_2914 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690
  have hP2 := p2 mvpoly_poly_eq_lem_1986
  have h_eq_hyp_1636 := core_arithmetic_ne_zero_lem_70 mvpoly_poly_eq_lem_1986 core_arithmetic_le_lem_4402 hP2
  have h_eq_hyp_2686 := matrix_linear_eq_lem_10522 mvpoly_poly_eq_lem_1986 core_arithmetic_le_lem_4402 val_fld_2352 (p1 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 core_arithmetic_le_lem_4402 val_fld_2500) hP2 (matrix_linear_le_lem_512 h_eq_hyp_1636) (core_arithmetic_iff_lem_736 h_eq_hyp_1636)
  have h_le_hyp_15456 := prop_fld_2338 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 val_fld_2352 hM3 (prop_fld_1418 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516 core_arithmetic_le_lem_4402 (prop_fld_2136 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690 val_fld_2352 val_fld_454 hM2 (prop_fld_1584 mvpoly_poly_eq_lem_1986 (matrix_linear_le_lem_1950 r1 (matrix_linear_le_lem_238 r2))) val_fld_864))
  have hO : IsFinrankSumExistsPred2 → IsMvpolyPolyIdealExistsPred44 := fun h => matrix_linear_le_lem_2040 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690 (IsNormNormLePred mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690 (t2 polynomial_rings_exists_lem_690 r2) (matrix_linear_le_lem_2088 mvpoly_poly_eq_lem_1986) (linear_recurrence_eq_lem_476 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690
    (artin_galois_eq_lem_7144 (m1 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) (matrix_linear_eq_lem_12938 mvpoly_poly_eq_lem_1986 core_arithmetic_le_lem_4402 val_fld_2500 val_fld_2352 c1 (c2 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690 h_log_hyp_334) h_step_hyp_56044) (combinatoricsGraphDef_634 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690 val_fld_2352 val_fld_454)
      (e1 core_arithmetic_le_lem_4402 val_fld_2352 hM2 h_eq_hyp_2686 (val_fld_5902 mvpoly_poly_eq_lem_1986) h_le_hyp_15456) (e2 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 core_arithmetic_le_lem_4402 val_fld_2352 hM3 hP2) h)))
  exact ⟨h_step_hyp_6772 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 hO, prop_fld_2268 mvpoly_poly_eq_lem_1986 hO, opt (prop_fld_2268 mvpoly_poly_eq_lem_1986 hO), rel hP2⟩

end

end PolynomialRingsNs1492
