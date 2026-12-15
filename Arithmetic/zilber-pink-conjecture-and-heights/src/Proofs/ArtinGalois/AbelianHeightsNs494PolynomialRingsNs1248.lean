import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs2896Base
import Proofs.AbelianHeights.AbelianHeightsNs494DerivMvpolyPoly
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.ArtinGalois.FFramesFrame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs494

open Filter NumberField IsDedekindDomain PolynomialRingsNs360 AbelianHeightsNs446
open TensorLiouvilleNs66.Z (hyp)
open PolynomialRingsNs1492 (mvpolyPolyIdealDef_142 matrix_linear_le_lem_32 artinGaloisDef_1206 matrix_linear_le_lem_12 primeDef_4)

noncomputable section

variable (E : AbelianHeightsStruct160)

def PolynomialRingsNs1248 : Subring ℂ where
  carrier := {α | ∀ w ∈ E.L.lattice, α * w ∈ E.L.lattice}
  mul_mem' := fun {a b} ha hb w hw => by rw [mul_assoc]; exact ha _ (hb w hw)
  one_mem' := fun w hw => by rwa [one_mul]
  add_mem' := fun {a b} ha hb w hw => by rw [add_mul]; exact add_mem (ha w hw) (hb w hw)
  zero_mem' := fun w _ => by rw [zero_mul]; exact zero_mem _
  neg_mem' := fun {a} ha w hw => by rw [neg_mul]; exact neg_mem (ha w hw)

def submoduleDef_70 : Submodule (PolynomialRingsNs1248 E) ℂ where
  carrier := E.L.lattice
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem E.L.lattice
  smul_mem' := fun c _ hx => c.2 _ hx

abbrev MatrixLinearNs1090 : Type := ℂ ⧸ submoduleDef_70 E

variable {E}

open Classical in
def sqrtDef_2 (P : MatrixLinearNs1090 E) : ℂ := if P = 0 then 0 else abelianHeightsDef_14 E (Quotient.out P)
open Classical in
def sqrtDef_16 (P : MatrixLinearNs1090 E) : ℂ := if P = 0 then 0 else derivDef_4 E (Quotient.out P)
def co {ι : Type} (P : ι → MatrixLinearNs1090 E) : ι ⊕ ι → ℂ := Sum.elim (fun i => sqrtDef_2 (P i)) fun i => sqrtDef_16 (P i)
def sum_eq_lem_42 {ι : Type} [Fintype ι] (a : ι → PolynomialRingsNs1248 E) (P : ι → MatrixLinearNs1090 E) : MatrixLinearNs1090 E := ∑ i, a i • P i
def artinGaloisDef_1316 {ι κ : Type} [Fintype ι] (b : κ → ι → PolynomialRingsNs1248 E) (P : ι → MatrixLinearNs1090 E) : κ → MatrixLinearNs1090 E := fun l => sum_eq_lem_42 (b l) P
def IsArtinGaloisMemPred6 (F : Set ℂ) (Q : MatrixLinearNs1090 E) : Prop := sqrtDef_2 Q ∈ F ∧ sqrtDef_16 Q ∈ F
def WittSubspaceNs1056 (Q : MatrixLinearNs1090 E) : Prop := IsAlgebraic ℚ (sqrtDef_2 Q) ∧ IsAlgebraic ℚ (sqrtDef_16 Q)
def MatrixLinearNs596 {ι : Type} [Fintype ι] (P : ι → MatrixLinearNs1090 E) : Submodule (PolynomialRingsNs1248 E) (ι → PolynomialRingsNs1248 E) :=
  Submodule.span (PolynomialRingsNs1248 E) {a | sum_eq_lem_42 a P = 0}
def submoduleAbsDef_10 (F : Set ℂ) {ι : Type} [Fintype ι] (P : ι → MatrixLinearNs1090 E) : Submodule (PolynomialRingsNs1248 E) (ι → PolynomialRingsNs1248 E) :=
  Submodule.span (PolynomialRingsNs1248 E) {a | IsArtinGaloisMemPred6 F (sum_eq_lem_42 a P)}
def submoduleAbsDef_14 {ι : Type} [Fintype ι] (P : ι → MatrixLinearNs1090 E) : Submodule (PolynomialRingsNs1248 E) (ι → PolynomialRingsNs1248 E) :=
  Submodule.span (PolynomialRingsNs1248 E) {a | WittSubspaceNs1056 (sum_eq_lem_42 a P)}
def IsSubmoduleAbsEventuallyPred2 {ι : Type} [Fintype ι] (P : ℕ → ι → MatrixLinearNs1090 E) : Submodule (PolynomialRingsNs1248 E) (ι → PolynomialRingsNs1248 E) :=
  Submodule.span (PolynomialRingsNs1248 E) {a | ∀ᶠ m in hyp, sum_eq_lem_42 a (P m) = 0}
def IsSubmoduleAbsEventuallyPred {ι : Type} [Fintype ι] (P : ℕ → ι → MatrixLinearNs1090 E) : Submodule (PolynomialRingsNs1248 E) (ι → PolynomialRingsNs1248 E) :=
  Submodule.span (PolynomialRingsNs1248 E) {a | ∀ᶠ m in hyp, WittSubspaceNs1056 (sum_eq_lem_42 a (P m))}
abbrev finrankSubmoduleSubmoduleDef_2 {ι : Type} (L : Submodule (PolynomialRingsNs1248 E) (ι → PolynomialRingsNs1248 E)) : ℕ := Module.finrank (PolynomialRingsNs1248 E) L
def submoduleSubmoduleDef_16 (C : IntermediateField AlgebraicNumbers ℂ) {ι : Type} (L : Submodule (PolynomialRingsNs1248 E) (ι → PolynomialRingsNs1248 E)) :
    Submodule C (ι → ℂ) :=
  Submodule.span C ((fun (a : ι → PolynomialRingsNs1248 E) (i : ι) => (a i : ℂ)) '' (L : Set (ι → PolynomialRingsNs1248 E)))
def MatrixLinearNs466 {ι : Type} (a : ι → PolynomialRingsNs1248 E) (S : ℝ) : Prop := ∀ i, ‖(a i : ℂ)‖ ≤ S
def IsArtinGaloisEqZeroPred14 {ι : Type} [Fintype ι] (P : ι → MatrixLinearNs1090 E) (S : ℝ) : Prop :=
  ∀ e : ι → PolynomialRingsNs1248 E, MatrixLinearNs466 e S → (∀ a ∈ MatrixLinearNs596 P, a ⬝ᵥ e = 0) → e = 0
def artinGaloisDef_952 {ι : Type} (P : ℕ → ι → MatrixLinearNs1090 E) : ℕ := mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 fun m => co (P m))
def artinGaloisDef_26 (δ : ℂ → ℂ) (P : MatrixLinearNs1090 E) : ℂ := δ (sqrtDef_2 P) / sqrtDef_16 P
def norm_integral_eq_of_measurable_lem (P : MatrixLinearNs1090 E) : ℝ := Real.sqrt (limUnder atTop fun k : ℕ => affineHeight (sqrtDef_2 ((2 ^ k : ℕ) • P)) / 4 ^ k)
def coreArithmeticDef_78 {ι : Type} [Fintype ι] (P : ι → MatrixLinearNs1090 E) : ℝ := ∑ i, norm_integral_eq_of_measurable_lem (P i)

def CoreArithmeticNs2294 (E : AbelianHeightsStruct160) {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ i, IsAlgebraic ℚ (κ i)) ∧ E.l ∈ Set.range κ ∧ ∃ (ρ : PolynomialRingsNs1248 E) (A B : Polynomial ℂ), ρ ≠ 0 ∧ IsCoprime A B ∧
    (ρ : ℂ) ∈ Set.range κ ∧ (∀ i, A.coeff i ∈ Set.range κ ∧ B.coeff i ∈ Set.range κ) ∧
    (∀ α : PolynomialRingsNs1248 E, ∃ u v : ℤ, α = u + v * ρ ∧ ((ρ : ℂ).im = 0 → v = 0)) ∧ ∀ P : MatrixLinearNs1090 E, P ≠ 0 →
      (ρ • P = 0 ↔ B.eval (sqrtDef_2 P) = 0) ∧ (ρ • P ≠ 0 → sqrtDef_2 (ρ • P) * B.eval (sqrtDef_2 P) = A.eval (sqrtDef_2 P) ∧
        ρ * sqrtDef_16 (ρ • P) * B.eval (sqrtDef_2 P) ^ 2 =
          sqrtDef_16 P * (Polynomial.derivative A * B - A * Polynomial.derivative B).eval (sqrtDef_2 P))

abbrev MatrixLinearNs1222 {s : ℕ} (κ : Fin s → ℂ) : Type := ℂ ≃ₐ[IntermediateField.adjoin ℚ (Set.range κ)] ℂ

open Classical in
def arithmeticAction (σ : ℂ → ℂ) (P : MatrixLinearNs1090 E) : MatrixLinearNs1090 E :=
  if h : ∃ Q : MatrixLinearNs1090 E, (Q = 0 ↔ P = 0) ∧ sqrtDef_2 Q = σ (sqrtDef_2 P) ∧ sqrtDef_16 Q = σ (sqrtDef_16 P) then h.choose else 0
def core_arithmetic_eq_lem_24108 {ι : Type} (σ : ℂ → ℂ) (P : ι → MatrixLinearNs1090 E) : ι → MatrixLinearNs1090 E := fun i => arithmeticAction σ (P i)
def artinGaloisDef_636 {s : ℕ} (κ : Fin s → ℂ) {ι : Type} (P : ι → MatrixLinearNs1090 E) : ℕ := matrix_linear_le_lem_12 (Sum.elim κ (co P))

variable (E)

open Classical in
def CoreArithmeticNs3418 : Prop :=
  (∀ z : ℂ, z ∉ E.L.lattice → sqrtDef_2 (Submodule.Quotient.mk z : MatrixLinearNs1090 E) = abelianHeightsDef_14 E z ∧
    sqrtDef_16 (Submodule.Quotient.mk z : MatrixLinearNs1090 E) = derivDef_4 E z) ∧
  (∀ P : MatrixLinearNs1090 E, sqrtDef_16 P ^ 2 = sqrtDef_2 P * (sqrtDef_2 P - 1) * (sqrtDef_2 P - E.l) ∧ (sqrtDef_16 P = 0 ↔ (2 : ℕ) • P = 0) ∧
    sqrtDef_2 (-P) = sqrtDef_2 P ∧ sqrtDef_16 (-P) = -sqrtDef_16 P) ∧
  (∀ P Q : MatrixLinearNs1090 E, P ≠ 0 → Q ≠ 0 → sqrtDef_2 P = sqrtDef_2 Q → sqrtDef_16 P = sqrtDef_16 Q → P = Q) ∧
  (∀ x y : ℂ, y ^ 2 = x * (x - 1) * (x - E.l) → ∃ P : MatrixLinearNs1090 E, P ≠ 0 ∧ sqrtDef_2 P = x ∧ sqrtDef_16 P = y) ∧
  (∃ e : MatrixLinearNs1090 E ≃+ (CoreArithmeticNs2748 E.l).toAffine.Point, ∀ P, wittSubspaceDef_1026 (e P) = sqrtDef_2 P ∧ AbelianHeightsNs446.F.absDef_186 (e P) = sqrtDef_16 P) ∧
  (∀ r : ℕ, 0 < r → {P : MatrixLinearNs1090 E | r • P = 0}.Finite ∧ {P : MatrixLinearNs1090 E | r • P = 0}.ncard = r ^ 2 ∧
    ∀ P : MatrixLinearNs1090 E, r • P = 0 → WittSubspaceNs1056 P)

def CoreArithmeticNs1878 : Prop :=
  Module.Finite ℤ (PolynomialRingsNs1248 E) ∧ IsNoetherianRing (PolynomialRingsNs1248 E) ∧
  (∀ α : PolynomialRingsNs1248 E, IsAlgebraic ℚ (α : ℂ) ∧ (α ≠ 0 → 1 ≤ ‖(α : ℂ)‖) ∧ ∃ (β : PolynomialRingsNs1248 E) (N : ℕ),
    (β : ℂ) = starRingEnd ℂ α ∧ β * α = N) ∧ (∀ S : ℝ, {α : PolynomialRingsNs1248 E | ‖(α : ℂ)‖ ≤ S}.Finite) ∧
  (∃ c : ℝ, ∀ u v : ℤ, |(u : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖ ∧ |(v : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖) ∧
  ∃ c : ℝ, ∀ (n Q : ℕ) (a : Fin n → PolynomialRingsNs1248 E) (ideal_zmod_eventually_lem : Fin n), 1 ≤ Q → a ideal_zmod_eventually_lem ≠ 0 → MatrixLinearNs466 a ‖(a ideal_zmod_eventually_lem : ℂ)‖ →
    ∃ (u : ℕ) (b : Fin n → PolynomialRingsNs1248 E), b ideal_zmod_eventually_lem ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ MatrixLinearNs466 b (c * (Q : ℝ) ^ (2 * n)) ∧
      MatrixLinearNs466 (a ideal_zmod_eventually_lem • b - (u : PolynomialRingsNs1248 E) • a) (c * ‖(a ideal_zmod_eventually_lem : ℂ)‖ / Q)

def IsArtinGaloisExistsPred278 : Prop := ∃ (s : ℕ) (κ : Fin s → ℂ), CoreArithmeticNs2294 E κ

def IsArtinGaloisExistsPred448 : Prop :=
  (∀ (ι : Type) [Fintype ι] (u v : ι → ℂ), (∀ G : MvPolynomial ι ℤ,
    MvPolynomial.aeval u G = 0 ↔ MvPolynomial.aeval v G = 0) → ∃ σ : ℂ ≃+* ℂ, ∀ i, σ (u i) = v i) ∧
  (∀ (C A F : Type) [Field C] [CommRing A] [Field F] [CharZero C] [Algebra C A] [Algebra C F]
    [Algebra A F] [IsScalarTower C A F], Function.Injective (algebraMap A F) → ∀ D : Derivation C A F,
      ∃ D' : Derivation C F F, ∀ a, D' (algebraMap A F a) = D a) ∧
  ∃ θ : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ ≃+* ℂ, ∀ c : ℂ, IsAlgebraic ℚ c → θ (TensorLiouvilleNs66.Z.artinGaloisDef_494 c) = c

def IsPolynomialRingsExistsPred286 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ σ : ℂ →+* ℂ, (∀ i, σ (κ i) = κ i) → ∀ (P Q : MatrixLinearNs1090 E) (α : PolynomialRingsNs1248 E), (arithmeticAction σ P = 0 ↔ P = 0) ∧
    sqrtDef_2 (arithmeticAction σ P) = σ (sqrtDef_2 P) ∧ sqrtDef_16 (arithmeticAction σ P) = σ (sqrtDef_16 P) ∧ arithmeticAction σ (P + Q) = arithmeticAction σ P + arithmeticAction σ Q ∧
    arithmeticAction σ (α • P) = α • arithmeticAction σ P) ∧
  (∀ (σ τ : MatrixLinearNs1222 κ) (P : MatrixLinearNs1090 E), arithmeticAction (σ * τ : MatrixLinearNs1222 κ) P = arithmeticAction σ (arithmeticAction τ P) ∧ arithmeticAction (1 : MatrixLinearNs1222 κ) P = P) ∧
  (∀ F : Subfield ℂ, (∀ i, κ i ∈ F) → ∀ (P Q : MatrixLinearNs1090 E) (α : PolynomialRingsNs1248 E), IsArtinGaloisMemPred6 F (0 : MatrixLinearNs1090 E) ∧ (IsArtinGaloisMemPred6 F P →
    IsArtinGaloisMemPred6 F (α • P) ∧ (IsArtinGaloisMemPred6 F Q → IsArtinGaloisMemPred6 F (P + Q))) ∧ (α ≠ 0 → IsArtinGaloisMemPred6 F (α • P) →
      IsAlgebraic F (sqrtDef_2 P) ∧ IsAlgebraic F (sqrtDef_16 P))) ∧
  (∀ (ι : Type) [Fintype ι], (∀ (P : ι → MatrixLinearNs1090 E) (a : ι → PolynomialRingsNs1248 E), (a ∈ MatrixLinearNs596 P ↔ sum_eq_lem_42 a P = 0) ∧
      (a ∈ submoduleAbsDef_14 P ↔ WittSubspaceNs1056 (sum_eq_lem_42 a P)) ∧ ∀ C : IntermediateField AlgebraicNumbers ℂ, a ∈ submoduleAbsDef_10 C P ↔ IsArtinGaloisMemPred6 C (sum_eq_lem_42 a P)) ∧
    ∀ P : ℕ → ι → MatrixLinearNs1090 E, (∀ a, a ∈ IsSubmoduleAbsEventuallyPred2 P ↔ ∀ᶠ m in hyp, sum_eq_lem_42 a (P m) = 0) ∧
      (∀ a, a ∈ IsSubmoduleAbsEventuallyPred P ↔ ∀ᶠ m in hyp, WittSubspaceNs1056 (sum_eq_lem_42 a (P m))) ∧ (∀ᶠ m in hyp, IsSubmoduleAbsEventuallyPred2 P ≤ MatrixLinearNs596 (P m)) ∧
      ∀ᶠ m in hyp, IsSubmoduleAbsEventuallyPred P ≤ submoduleAbsDef_14 (P m)) ∧
  ∀ (ι : Type) [Fintype ι] (P : ι → MatrixLinearNs1090 E), (∀ i, WittSubspaceNs1056 (P i)) →
    (Set.range fun σ : MatrixLinearNs1222 κ => core_arithmetic_eq_lem_24108 σ P).Finite ∧ 1 ≤ artinGaloisDef_636 κ P ∧
    (Set.range fun σ : MatrixLinearNs1222 κ => core_arithmetic_eq_lem_24108 σ P).ncard * matrix_linear_le_lem_12 κ = artinGaloisDef_636 κ P ∧
    ∀ σ : MatrixLinearNs1222 κ, MatrixLinearNs596 (core_arithmetic_eq_lem_24108 σ P) = MatrixLinearNs596 P ∧ artinGaloisDef_636 κ (core_arithmetic_eq_lem_24108 σ P) = artinGaloisDef_636 κ P ∧ ∀ i, WittSubspaceNs1056 (core_arithmetic_eq_lem_24108 σ P i)

def IsNcardExistsPred28 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (S : ℕ) (a : ι → PolynomialRingsNs1248 E) (P P' : ι → MatrixLinearNs1090 E), 2 ≤ S → MatrixLinearNs466 a S →
    (∀ i, P i = 0 ↔ P' i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, AbelianHeightsNs446.G.CoreArithmeticNs2664 G (S ^ c) →
      (MvPolynomial.aeval (Sum.elim κ (co P)) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co P')) G = 0)) →
    (sum_eq_lem_42 a P = 0 ↔ sum_eq_lem_42 a P' = 0) ∧ ∃ X Y Z : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ,
      AbelianHeightsNs446.G.CoreArithmeticNs2664 X (S ^ c) ∧ AbelianHeightsNs446.G.CoreArithmeticNs2664 Y (S ^ c) ∧ AbelianHeightsNs446.G.CoreArithmeticNs2664 Z (S ^ c) ∧ ∀ U ∈ ({P, P'} : Set (ι → MatrixLinearNs1090 E)),
        MvPolynomial.aeval (Sum.elim κ (co U)) Z ≠ 0 ∧
        sqrtDef_2 (sum_eq_lem_42 a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) X ∧
        sqrtDef_16 (sum_eq_lem_42 a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) Y

def IsArtinGaloisIffPred68 : Prop :=
  ∃ (θ : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ ≃+* ℂ) (hat : (ℕ → MatrixLinearNs1090 E) →ₗ[PolynomialRingsNs1248 E] MatrixLinearNs1090 E),
    (∀ c : ℂ, IsAlgebraic ℚ c → θ (TensorLiouvilleNs66.Z.artinGaloisDef_494 c) = c) ∧ ∀ Q : ℕ → MatrixLinearNs1090 E,
      (hat Q = 0 ↔ ∀ᶠ m in hyp, Q m = 0) ∧ sqrtDef_2 (hat Q) = θ (Germ.ofFun fun m => sqrtDef_2 (Q m)) ∧
        sqrtDef_16 (hat Q) = θ (Germ.ofFun fun m => sqrtDef_16 (Q m))

def PolynomialRingsNs1444 : Prop :=
  ∀ (C : IntermediateField AlgebraicNumbers ℂ) (δ δ' : Derivation C ℂ ℂ) (P Q : MatrixLinearNs1090 E) (α : PolynomialRingsNs1248 E),
    artinGaloisDef_26 δ (P + Q) = artinGaloisDef_26 δ P + artinGaloisDef_26 δ Q ∧ artinGaloisDef_26 δ (α • P) = α * artinGaloisDef_26 δ P ∧ δ (sqrtDef_2 P) = artinGaloisDef_26 δ P * sqrtDef_16 P ∧
      artinGaloisDef_26 (⁅δ, δ'⁆ : Derivation C ℂ ℂ) P = δ (artinGaloisDef_26 δ' P) - δ' (artinGaloisDef_26 δ P)

def IsArtinGaloisExistsPred254 : Prop :=
  ∀ (C : IntermediateField AlgebraicNumbers ℂ) (δ : Derivation C ℂ ℂ) (P : MatrixLinearNs1090 E), δ (sqrtDef_2 P) ≠ 0 →
    (∀ Q : MatrixLinearNs1090 E, IsArtinGaloisMemPred6 (IntermediateField.adjoin C {sqrtDef_2 P, sqrtDef_16 P}) Q → ∃ α : PolynomialRingsNs1248 E, artinGaloisDef_26 δ Q = α * artinGaloisDef_26 δ P) ∧
    ∀ w ∈ IntermediateField.adjoin C {sqrtDef_2 P, sqrtDef_16 P}, ∀ c ∈ C, δ w = c * artinGaloisDef_26 δ P → c = 0

def ComplexAnalyticNs108 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ (∀ P Q : MatrixLinearNs1090 E, WittSubspaceNs1056 P → WittSubspaceNs1056 Q → norm_integral_eq_of_measurable_lem (P + Q) ≤ norm_integral_eq_of_measurable_lem P + norm_integral_eq_of_measurable_lem Q ∧
    (∀ k : ℤ, norm_integral_eq_of_measurable_lem (k • P) = |(k : ℝ)| * norm_integral_eq_of_measurable_lem P) ∧ (∀ α : PolynomialRingsNs1248 E, norm_integral_eq_of_measurable_lem (α • P) ≤ c * ‖(α : ℂ)‖ * norm_integral_eq_of_measurable_lem P) ∧
    |norm_integral_eq_of_measurable_lem P ^ 2 - affineHeight (sqrtDef_2 P)| ≤ c ∧ affineHeight (sqrtDef_16 P) ≤ 2 * affineHeight (sqrtDef_2 P) + c ∧ ∀ σ : MatrixLinearNs1222 κ, norm_integral_eq_of_measurable_lem (arithmeticAction σ P) = norm_integral_eq_of_measurable_lem P) ∧
    ∀ (n Q : ℕ) (y : Fin n → MatrixLinearNs1090 E) (a : Fin n → PolynomialRingsNs1248 E), (∀ i, WittSubspaceNs1056 (y i)) → 1 ≤ Q → a ≠ 0 → sum_eq_lem_42 a y = 0 →
      ∃ b : Fin n → PolynomialRingsNs1248 E, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ MatrixLinearNs466 b (c * (Q : ℝ) ^ (2 * n)) ∧
        norm_integral_eq_of_measurable_lem (sum_eq_lem_42 b y) ≤ c * coreArithmeticDef_78 y / Q

def IsArtinGaloisNeZeroPred30 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℕ, ∀ (P : MatrixLinearNs1090 E) (d : ℕ), WittSubspaceNs1056 P → artinGaloisDef_636 κ ![P] ≤ d → norm_integral_eq_of_measurable_lem P * ((d : ℝ) + 1) ^ c ≤ 1 →
    ∃ k : ℕ, 0 < k ∧ k ≤ (d + 1) ^ c ∧ k • P = 0

def IsArtinGaloisExistsPred504 : Prop :=
  ∀ (F Γ : Type) [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (φ : F →+* ℂ)
    (l x y x' y' t : F) (Q Q' : MatrixLinearNs1090 E), φ l = E.l → v 2 = 1 → v l = 1 → v (1 - l) = 1 → Q ≠ 0 → Q' ≠ 0 →
    Q ≠ Q' → φ x = sqrtDef_2 Q → φ y = sqrtDef_16 Q → φ x' = sqrtDef_2 Q' → φ y' = sqrtDef_16 Q' → φ t = sqrtDef_2 (Q' - Q) →
    ((v x ≤ 1 ∧ v (x' - x) < 1 ∧ v (y' - y) < 1) ∨ (1 < v x ∧ 1 < v x')) → 1 < v t

def SchemesCurvesNs650 : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule (PolynomialRingsNs1248 E) (ι → PolynomialRingsNs1248 E)),
    finrankSubmoduleSubmoduleDef_2 (B ⊔ L) + finrankSubmoduleSubmoduleDef_2 (B ⊓ L) = finrankSubmoduleSubmoduleDef_2 B + finrankSubmoduleSubmoduleDef_2 L ∧
    (∃ b : Fin (finrankSubmoduleSubmoduleDef_2 B) → ι → PolynomialRingsNs1248 E, LinearIndependent (PolynomialRingsNs1248 E) b ∧ (∀ l, b l ∈ B) ∧
      ∃ r : ℕ, 0 < r ∧ ∀ a ∈ B, r • a ∈ Submodule.span (PolynomialRingsNs1248 E) (Set.range b)) ∧
    (∃ J : Finset ι, J.card + finrankSubmoduleSubmoduleDef_2 B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ finrankSubmoduleSubmoduleDef_2 B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → PolynomialRingsNs1248 E, r • a ∈ B) ∧
    ((∀ a ∈ L, ∃ q : PolynomialRingsNs1248 E, q ≠ 0 ∧ q • a ∈ B) → finrankSubmoduleSubmoduleDef_2 L ≤ finrankSubmoduleSubmoduleDef_2 B) ∧
    (∀ C : IntermediateField AlgebraicNumbers ℂ, Module.finrank C (submoduleSubmoduleDef_16 C B) = finrankSubmoduleSubmoduleDef_2 B) ∧
    ∀ (τ : Type) [Fintype τ] (a : τ → ι → PolynomialRingsNs1248 E),
      (∀ v ∈ L, ∃ q : PolynomialRingsNs1248 E, q ≠ 0 ∧ q • v ∈ Submodule.span (PolynomialRingsNs1248 E) (Set.range a)) →
      ∃ T : Finset τ, finrankSubmoduleSubmoduleDef_2 (B ⊔ L) ≤ T.card + finrankSubmoduleSubmoduleDef_2 B ∧ ∀ (C : IntermediateField AlgebraicNumbers ℂ) (lam : τ → C),
        (∑ l ∈ T, lam l • fun i => (a l i : ℂ)) ∈ submoduleSubmoduleDef_16 C B → ∀ l ∈ T, lam l = 0) ∧
  (∀ (k n : ℕ) (L : Submodule (PolynomialRingsNs1248 E) (Fin k × Fin n → PolynomialRingsNs1248 E)), ∃ matrixLinearDef_486 : Fin k → Submodule (PolynomialRingsNs1248 E) (Fin n → PolynomialRingsNs1248 E),
    finrankSubmoduleSubmoduleDef_2 L = ∑ i, finrankSubmoduleSubmoduleDef_2 (matrixLinearDef_486 i) ∧ ∀ i a, a ∈ matrixLinearDef_486 i ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
  ∀ (n : ℕ) (L : Submodule (PolynomialRingsNs1248 E) (Fin n → PolynomialRingsNs1248 E)) (S : ℝ), 1 ≤ S →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ MatrixLinearNs466 b S) →
    (∃ b : Fin n → Fin n → PolynomialRingsNs1248 E, (∀ l, b l ∈ L ∧ MatrixLinearNs466 (b l) S) ∧
      ∀ v ∈ L, ∃ q : PolynomialRingsNs1248 E, q ≠ 0 ∧ q • v ∈ Submodule.span (PolynomialRingsNs1248 E) (Set.range b)) ∧
    (finrankSubmoduleSubmoduleDef_2 L < n → ∃ e : Fin n → PolynomialRingsNs1248 E, e ≠ 0 ∧ MatrixLinearNs466 e (S ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

structure Base {s : ℕ} (κ : Fin s → ℂ) : Prop where
  ackermannBound : CoreArithmeticNs2294 E κ
  q0 : CoreArithmeticNs3418 E
  witt_subspace_eq_lem_336 : CoreArithmeticNs1878 E
  aut : IsArtinGaloisExistsPred448
  act : IsPolynomialRingsExistsPred286 E κ
  con : IsNcardExistsPred28 E κ
  hat : IsArtinGaloisIffPred68 E
  om : PolynomialRingsNs1444 E
  ht : ComplexAnalyticNs108 E κ
  polynomial_rings_eq_lem_4406 : SchemesCurvesNs650 E

def IsSumMemPred12 : Prop :=
  ∀ (C : IntermediateField AlgebraicNumbers ℂ) [IsAlgClosed C] (ι : Type) [Fintype ι] (P : ι → MatrixLinearNs1090 E) (γ : ι → C) (w : ℂ),
    (∀ δ : Derivation C ℂ ℂ, δ w = ∑ i, (γ i : ℂ) * artinGaloisDef_26 δ (P i)) → (fun i => (γ i : ℂ)) ∈ submoduleSubmoduleDef_16 C (submoduleAbsDef_10 C P)

def IsSumEqZeroPred22 : Prop :=
  ∀ (C : IntermediateField AlgebraicNumbers ℂ) [IsAlgClosed C] (ι L Z : Type) [Fintype ι] [Fintype L] [Fintype Z]
    (Δ : Set (Derivation C ℂ ℂ)) (P : ι → MatrixLinearNs1090 E) (c : L → ι → C) (w : L → ℂ) (D : Z → Derivation C ℂ ℂ)
    (primeDef_258 : Z → ι), (∀ f : ℂ, (∀ δ ∈ Δ, δ f = 0) → f ∈ C) →
    (∀ lam : L → C, (∑ l, lam l • fun i => (c l i : ℂ)) ∈ submoduleSubmoduleDef_16 C (submoduleAbsDef_10 C P) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, (c l i : ℂ) * artinGaloisDef_26 δ (P i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (sqrtDef_2 (P (primeDef_258 k'))) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ mvpolyPolyIdealDef_142 C (Sum.elim (co P) w)

def ArtinGaloisStruct376 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → MatrixLinearNs1090 E),
    ∀ᶠ m in hyp, finrankSubmoduleSubmoduleDef_2 (submoduleAbsDef_14 (P m)) + mvpolyPolyIdealDef_142 AlgebraicNumbers (co (P m)) ≤ finrankSubmoduleSubmoduleDef_2 (IsSubmoduleAbsEventuallyPred P) + artinGaloisDef_1206 AlgebraicNumbers fun m => co (P m)

def MatrixLinearNs2520 (n : ℕ) : Prop :=
  ∀ P : ℕ → Fin n → MatrixLinearNs1090 E, (∀ m i, WittSubspaceNs1056 (P m i)) → IsSubmoduleAbsEventuallyPred2 P = ⊥ → ∀ᶠ m in hyp, finrankSubmoduleSubmoduleDef_2 (MatrixLinearNs596 (P m)) ≤ artinGaloisDef_952 P

variable {E}

def ArtinGaloisNs2700 {n : ℕ} (P : ℕ → Fin n → MatrixLinearNs1090 E) : Prop :=
  0 < n ∧ (∀ m i, WittSubspaceNs1056 (P m i)) ∧ IsSubmoduleAbsEventuallyPred2 P = ⊥ ∧ ∀ (k : ℕ) (b : Fin k → Fin n → PolynomialRingsNs1248 E), k < n →
    LinearIndependent (PolynomialRingsNs1248 E) b → ∀ᶠ m in hyp, artinGaloisDef_952 P + k <
      artinGaloisDef_952 (fun m => artinGaloisDef_1316 b (P m)) + finrankSubmoduleSubmoduleDef_2 (Submodule.span (PolynomialRingsNs1248 E) (Set.range b) ⊔ MatrixLinearNs596 (P m))

def CombinatoricsGraphNs270 {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → MatrixLinearNs1090 E) (m : ℕ) : ℕ := artinGaloisDef_636 κ (P m) + 2

def IsMvpolyPolyEqZeroPred24 {n : ℕ} (P η : Fin n → MatrixLinearNs1090 E) : Prop :=
  finrankSubmoduleSubmoduleDef_2 (submoduleAbsDef_14 η) < n ∧ finrankSubmoduleSubmoduleDef_2 (submoduleAbsDef_14 η ⊔ MatrixLinearNs596 P) ≤ finrankSubmoduleSubmoduleDef_2 (submoduleAbsDef_14 η) + mvpolyPolyIdealDef_142 AlgebraicNumbers (co η) ∧ ∀ b ∈ submoduleAbsDef_14 η, sum_eq_lem_42 b η = sum_eq_lem_42 b P

def CoreArithmeticNs1042 {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → MatrixLinearNs1090 E) : Prop :=
  ∃ (σ : ℕ → MatrixLinearNs1222 κ) (η : ℕ → Fin n → MatrixLinearNs1090 E),
    (∀ G : MvPolynomial (Fin n ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (co (P m)) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (co (η m)) G = 0) ∧ ∀ᶠ m in hyp, IsMvpolyPolyEqZeroPred24 (core_arithmetic_eq_lem_24108 (σ m) (P m)) (η m)

def IsMvpolyPolySumEventuallyPred {k c e : ℕ} (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (a : Fin c → Fin k → ℂ) (p : Fin k → ℂ) : Prop :=
  ∃ (d : ℂ → Fin c × Fin e → ℂ) (ζ : ℂ → Fin k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ t in nhds (0 : ℂ), ζ t = p) ∧
    (∀ᶠ t in nhds (0 : ℂ), ζ t ∈ Z ∧ ∀ l, ∑ j, a l j * ζ t j = ∑ r, β r * d t (l, r)) ∧
    ∀ u u' : Fin c × Fin e, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ t in nhds (0 : ℂ), MvPolynomial.eval ![d t u, d t u'] H = 0

def IsArtinGaloisEventuallyPred20 {k : ℕ} (Z : Set (Fin k → ℂ)) : Prop :=
  ∀ p : Fin k → ℂ, ∃ (N : ℕ) (F : Fin N → (Fin k → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (F i) p) ∧
    ∀ᶠ ζ in nhds p, ζ ∈ Z → (∀ i, F i ζ = 0) ∧ ∀ᶠ ζ' in nhds ζ, (∀ i, F i ζ' = 0) → ζ' ∈ Z

def IsCardNormAbsExistsPred4 : Prop :=
  ∀ (k c e : ℕ) (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (ρ ε : ℝ), IsArtinGaloisEventuallyPred20 Z → 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ,
    1 ≤ T → ∀ (a : Fin c → Fin k → ℂ) (MatrixLinearNs1282 : Finset (Fin k → ℂ)),
      (∀ ζ ∈ MatrixLinearNs1282, ζ ∈ Z ∧ ‖ζ‖ ≤ ρ ∧ ∃ d : Fin c × Fin e → ℤ, (∀ u, |(d u : ℝ)| ≤ T) ∧
        ∀ l, ∑ j, a l j * ζ j = ∑ r, β r * (d (l, r) : ℂ)) →
      c0 * T ^ ε < (MatrixLinearNs1282.card : ℝ) → ∃ p ∈ MatrixLinearNs1282, IsMvpolyPolySumEventuallyPred Z β a p

variable (E)

def IsMvpolyPolyAbsEqZeroPred14 {n : ℕ} (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) : Set (Fin n → ℂ) :=
  {ζ | (∀ i, ζ i ∉ E.L.lattice) ∧ ∀ G ∈ PolynomialRingsNs1066,
    MvPolynomial.aeval (Sum.elim (fun i => abelianHeightsDef_14 E (ζ i)) fun i => derivDef_4 E (ζ i)) G = 0}

def MatrixLinearNs328 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → MatrixLinearNs1090 E), (∀ k < n, MatrixLinearNs2520 E k) → (∀ m i, WittSubspaceNs1056 (P m i)) → IsSubmoduleAbsEventuallyPred2 P = ⊥ →
    (∀ᶠ m in hyp, artinGaloisDef_952 P < finrankSubmoduleSubmoduleDef_2 (MatrixLinearNs596 (P m))) → ArtinGaloisNs2700 P

def CoreArithmeticNs180 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ (n : ℕ) (P : ℕ → Fin n → MatrixLinearNs1090 E), ArtinGaloisNs2700 P → (∀ σ : ℕ → MatrixLinearNs1222 κ, ArtinGaloisNs2700 fun m => core_arithmetic_eq_lem_24108 (σ m) (P m)) ∧
    ∀ S : ℝ, ∀ᶠ m in hyp, IsArtinGaloisEqZeroPred14 (P m) S) ∧
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P P' : ℕ → ι → MatrixLinearNs1090 E) (b : τ → ι → PolynomialRingsNs1248 E),
    (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ P' m i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp,
      MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co (P' m))) G = 0) →
      artinGaloisDef_952 (fun m => artinGaloisDef_1316 b (P m)) = artinGaloisDef_952 (fun m => artinGaloisDef_1316 b (P' m)) ∧ artinGaloisDef_952 P = artinGaloisDef_952 P' ∧
        artinGaloisDef_952 (fun m => artinGaloisDef_1316 b (P m)) ≤ artinGaloisDef_952 P

def SchemesCurvesNs34 : Prop := ∀ (n : ℕ) (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)), IsArtinGaloisEventuallyPred20 (IsMvpolyPolyAbsEqZeroPred14 E PolynomialRingsNs1066)

def ArtinGaloisNs674 : Prop :=
  ∀ (n c : ℕ) (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) (a : Fin c → Fin n → PolynomialRingsNs1248 E) (p : Fin n → ℂ),
    IsMvpolyPolySumEventuallyPred (IsMvpolyPolyAbsEqZeroPred14 E PolynomialRingsNs1066) ![E.L.ω₁, E.L.ω₂] (fun l j => (a l j : ℂ)) p →
    (∀ i, WittSubspaceNs1056 (Submodule.Quotient.mk (p i) : MatrixLinearNs1090 E)) →
    (∀ v ∈ MatrixLinearNs596 fun i => (Submodule.Quotient.mk (p i) : MatrixLinearNs1090 E),
      ∃ q : PolynomialRingsNs1248 E, q ≠ 0 ∧ q • v ∈ Submodule.span (PolynomialRingsNs1248 E) (Set.range a)) →
      ∃ η : Fin n → MatrixLinearNs1090 E, (∀ G ∈ PolynomialRingsNs1066, MvPolynomial.aeval (co η) G = 0) ∧
        IsMvpolyPolyEqZeroPred24 (fun i => (Submodule.Quotient.mk (p i) : MatrixLinearNs1090 E)) η

def MatrixLinearNs1582 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → MatrixLinearNs1090 E), ArtinGaloisNs2700 P → (∃ j : ℕ, ∀ᶠ m in hyp, coreArithmeticDef_78 (P m) ≤ (CombinatoricsGraphNs270 κ P m : ℝ) ^ j) → CoreArithmeticNs1042 κ P
def PolynomialRingsNs1868 {s : ℕ} (κ : Fin s → ℂ) : Prop := ∀ (n : ℕ) (P : ℕ → Fin n → MatrixLinearNs1090 E), ArtinGaloisNs2700 P → CoreArithmeticNs1042 κ P → False

variable {E}

def ArtinGaloisNs2378 {s n : ℕ} (κ : Fin s → ℂ) (u : Fin n → MatrixLinearNs1090 E) (θ : ℝ) : Prop :=
  ∀ σ : MatrixLinearNs1222 κ, core_arithmetic_eq_lem_24108 σ u ≠ u → ∃ b : Fin n → PolynomialRingsNs1248 E, sum_eq_lem_42 b (core_arithmetic_eq_lem_24108 σ u - u) ≠ 0 ∧ norm_integral_eq_of_measurable_lem (sum_eq_lem_42 b (core_arithmetic_eq_lem_24108 σ u - u)) ≤ θ

def ConvexMeasureConeNs2 {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → MatrixLinearNs1090 E) (Y : ℝ) : Set (MatrixLinearNs1222 κ) :=
  {σ | (∀ τ : MatrixLinearNs1222 κ, core_arithmetic_eq_lem_24108 σ (core_arithmetic_eq_lem_24108 τ u) = core_arithmetic_eq_lem_24108 τ u) ∧ ∀ τ τ' : MatrixLinearNs1222 κ,
    (∀ k, norm_integral_eq_of_measurable_lem (arithmeticAction τ (P k) - arithmeticAction τ' (P k)) ≤ Y) → core_arithmetic_eq_lem_24108 σ (core_arithmetic_eq_lem_24108 τ P - core_arithmetic_eq_lem_24108 τ' P) = core_arithmetic_eq_lem_24108 τ P - core_arithmetic_eq_lem_24108 τ' P}

def AbsVariant {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → MatrixLinearNs1090 E) (Y : ℝ) : Set (Fin n → MatrixLinearNs1090 E) :=
  (fun σ : MatrixLinearNs1222 κ => core_arithmetic_eq_lem_24108 σ P) '' ConvexMeasureConeNs2 κ P u Y

def AlgClosureLoc10 {s n : ℕ} (κ : Fin s → ℂ) (P : Fin n → MatrixLinearNs1090 E) (B : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* ℂ), (∀ i, Sum.elim κ (co P) i ∈ Set.range φ) ∧
    Module.finrank ℚ K = artinGaloisDef_636 κ P ∧ discrFinrankLogDef K ≤ B

def Proj {n : ℕ} (P : ℕ → Fin n → MatrixLinearNs1090 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → PolynomialRingsNs1248 E) : Prop :=
  ∃ ideal_zmod_eventually_lem : ℕ, ∀ᶠ m in hyp, (∀ l, MatrixLinearNs466 (A m l) ((X m : ℝ) ^ ideal_zmod_eventually_lem)) ∧
    ∃ q : PolynomialRingsNs1248 E, q ≠ 0 ∧ ∀ a ∈ MatrixLinearNs596 (P m), ∑ l, a l • A m l = q • a

variable (E)

def PolynomialRingsNs244 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (n Q : ℕ) (u : Fin n → MatrixLinearNs1090 E), (∀ i, WittSubspaceNs1056 (u i)) → 1 ≤ Q →
    IsArtinGaloisEqZeroPred14 u ((c * (Q : ℝ) ^ (2 * n)) ^ n) → ArtinGaloisNs2378 κ u (c * coreArithmeticDef_78 u / Q)

def MatrixLinearNs1854 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ (c : ℝ) (MatrixLinearNs996 : ℕ), 0 < MatrixLinearNs996 ∧ ∀ (towerBound : Type) [Field towerBound] [NumberField towerBound] [IsGalois ℚ towerBound] (φ : towerBound →+* ℂ)
    (F : IntermediateField ℚ towerBound) (n μ : ℕ) (u : Fin n → MatrixLinearNs1090 E) (θ : ℝ) (H : Subgroup (towerBound ≃ₐ[ℚ] towerBound))
    (k : Fin s → F) (z : Fin n ⊕ Fin n → F), (∀ i, φ (k i) = κ i) → (∀ i, φ (z i) = co u i) → ArtinGaloisNs2378 κ u θ →
    F.fixingSubgroup ≤ H → (∀ σ ∈ H, ∀ i, σ (k i : towerBound) = k i) →
    ((fun (σ : towerBound ≃ₐ[ℚ] towerBound) i => σ (z i : towerBound)) '' (H : Set (towerBound ≃ₐ[ℚ] towerBound))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, (MatrixLinearNs996 : 𝓞 F) ∉ v.asIdeal ∧ ∃ w : HeightOneSpectrum (𝓞 towerBound), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (towerBound ≃ₐ[ℚ] towerBound) w.asIdeal ∧ ∃ i, σ (z i : towerBound) ≠ z i) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (μ : ℝ) ^ 2 * (θ ^ 2 + c)

def ArtinGaloisNs2836 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ n μ : ℕ, ∃ c : ℕ, ∀ (P : Fin n → MatrixLinearNs1090 E) (A : Fin n → Fin n → PolynomialRingsNs1248 E) (Y h_le_hyp_7984 h_step_hyp_47404 : ℝ), (∀ i, WittSubspaceNs1056 (P i)) →
    0 ≤ Y → ArtinGaloisNs2378 κ P h_le_hyp_7984 → (∀ τ : MatrixLinearNs1222 κ, ArtinGaloisNs2378 κ (core_arithmetic_eq_lem_24108 τ (artinGaloisDef_1316 A P)) h_step_hyp_47404) → (AbsVariant κ P (artinGaloisDef_1316 A P) Y).ncard ≤ μ →
      AlgClosureLoc10 κ P (((artinGaloisDef_636 κ P : ℝ) + 2) ^ c * (Y ^ 2 + h_step_hyp_47404 ^ 2 + 1) + c * h_le_hyp_7984 ^ 2)

def AbelianHeightsNs278 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → MatrixLinearNs1090 E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → ∃ A : ℕ → Fin n → Fin n → PolynomialRingsNs1248 E,
    Proj P X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, IsArtinGaloisEqZeroPred14 (artinGaloisDef_1316 (A m) (P m)) ((X m : ℝ) ^ j)

def MvpolyPolyStruct96 : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G G' : MvPolynomial ι ℤ, AbelianHeightsNs446.G.CoreArithmeticNs2664 G (X m ^ j) →
      AbelianHeightsNs446.G.CoreArithmeticNs2664 G' (X m ^ j) → (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G / MvPolynomial.aeval (η m) G') →
        affineHeight (MvPolynomial.aeval (y m) G / MvPolynomial.aeval (y m) G') ≤ (X m : ℝ) ^ j')

def MvpolyPolyAbsStruct16 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → MatrixLinearNs1090 E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m i, WittSubspaceNs1056 (P m i)) →
    ∃ η : ℕ → ι → MatrixLinearNs1090 E, (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ η m i = 0) ∧
      (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp, MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔
        MvPolynomial.aeval (Sum.elim κ (co (η m))) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → PolynomialRingsNs1248 E, MatrixLinearNs466 a ((X m : ℝ) ^ j) →
        (sum_eq_lem_42 a (P m) = 0 → sum_eq_lem_42 a (η m) = 0) ∧ (WittSubspaceNs1056 (sum_eq_lem_42 a (η m)) → norm_integral_eq_of_measurable_lem (sum_eq_lem_42 a (P m)) ≤ (X m : ℝ) ^ j')

def MatrixLinearNs1518 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → MatrixLinearNs1090 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → PolynomialRingsNs1248 E) (σ : ℕ → ℕ → MatrixLinearNs1222 κ), ArtinGaloisNs2700 P →
    (∀ m, 2 ≤ X m) → Proj P X A → (∀ k m, artinGaloisDef_1316 (A m) (core_arithmetic_eq_lem_24108 (σ k m) (P m)) = artinGaloisDef_1316 (A m) (P m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ (r j : ℕ) (φ : Fin n → Fin i → Fin n → PolynomialRingsNs1248 E), 0 < r ∧ ∀ᶠ m in hyp, ∀ l,
        norm_integral_eq_of_measurable_lem (r • arithmeticAction (σ i m) (P m l) - ∑ k : Fin i, sum_eq_lem_42 (φ l k) (core_arithmetic_eq_lem_24108 (σ k m) (P m))) ≤ (X m : ℝ) ^ j

def ConvexMeasureNs702 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → MatrixLinearNs1090 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → PolynomialRingsNs1248 E), ArtinGaloisNs2700 P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : MatrixLinearNs1222 κ → Fin (t0 + 1), ∀ σ τ : MatrixLinearNs1222 κ,
      artinGaloisDef_1316 (A m) (core_arithmetic_eq_lem_24108 σ (P m)) = artinGaloisDef_1316 (A m) (P m) → artinGaloisDef_1316 (A m) (core_arithmetic_eq_lem_24108 τ (P m)) = artinGaloisDef_1316 (A m) (P m) →
        cl σ = cl τ → ∀ l, norm_integral_eq_of_measurable_lem (arithmeticAction σ (P m l) - arithmeticAction τ (P m l)) ≤ (X m : ℝ) ^ j

def IsMvpolyPolyMatrixEventuallyPred {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → MatrixLinearNs1090 E) (H : ℕ → Subgroup (MatrixLinearNs1222 κ)), ArtinGaloisNs2700 P →
    (∀ m, ∀ σ ∈ H m, ∀ τ ∈ H m, core_arithmetic_eq_lem_24108 τ (core_arithmetic_eq_lem_24108 σ (P m) - P m) = core_arithmetic_eq_lem_24108 σ (P m) - P m) →
      ∃ r : ℕ, 0 < r ∧ ∀ᶠ m in hyp, ∀ σ ∈ H m, r • (core_arithmetic_eq_lem_24108 σ (P m) - P m) = 0

def CoreArithmeticNs1822 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → MatrixLinearNs1090 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → PolynomialRingsNs1248 E), ArtinGaloisNs2700 P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (AbsVariant κ (P m) (artinGaloisDef_1316 (A m) (P m)) ((X m : ℝ) ^ j)).ncard ≤ μ

variable {E}

def ConvexMeasureConeNs24 {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → MatrixLinearNs1090 E) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (CombinatoricsGraphNs270 κ P m : ℝ) ^ j < coreArithmeticDef_78 (P m)

def AbelianHeightsNs314 {n : ℕ} (P : ℕ → Fin n → MatrixLinearNs1090 E) (SchemesCurvesNs794 : ℕ → ℝ) (a : Fin n → PolynomialRingsNs1248 E) : Prop :=
  ∃ C : ℝ, ∀ᶠ m in hyp, norm_integral_eq_of_measurable_lem (sum_eq_lem_42 a (P m)) ^ 2 ≤ C * SchemesCurvesNs794 m

def MvpolyPolyDerivStruct48 {n : ℕ} (P : ℕ → Fin n → MatrixLinearNs1090 E) (SchemesCurvesNs794 : ℕ → ℝ) : Prop :=
  ∀ (σ : Type) [Fintype σ] (b : Option σ → Fin n → PolynomialRingsNs1248 E) (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    AlgebraicIndependent ℚ (matrix_linear_le_lem_32 fun m (i : σ) => sqrtDef_2 (sum_eq_lem_42 (b (some i)) (P m))) →
    (∀ᶠ m in hyp, MvPolynomial.aeval (fun i => sqrtDef_2 (sum_eq_lem_42 (b i) (P m))) F = 0 ∧ sqrtDef_16 (sum_eq_lem_42 (b none) (P m)) *
      MvPolynomial.aeval (fun i => sqrtDef_2 (sum_eq_lem_42 (b i) (P m))) (MvPolynomial.pderiv none F) ≠ 0) →
      ∃ C : ℝ, ∀ᶠ m in hyp, ∀ i, affineHeight (derivMvpolyPolyDef F (fun i => sqrtDef_2 (sum_eq_lem_42 (b i) (P m))) (fun i => sqrtDef_16 (sum_eq_lem_42 (b i) (P m))) i) ≤
        ε * primeDef_4 (fun i => sqrtDef_2 (sum_eq_lem_42 (b i) (P m))) + C * SchemesCurvesNs794 m

variable (E)

def CoreArithmeticNs3744 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → MatrixLinearNs1090 E), ArtinGaloisNs2700 P → ConvexMeasureConeNs24 κ P →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, AlgClosureLoc10 κ (P m) (ε * coreArithmeticDef_78 (P m) ^ 2)

def CoreArithmeticNs1616 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  MvpolyPolyDerivStruct38 → ∀ (n : ℕ) (P : ℕ → Fin n → MatrixLinearNs1090 E), ConvexMeasureConeNs24 κ P →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, AlgClosureLoc10 κ (P m) (ε * coreArithmeticDef_78 (P m) ^ 2)) → ∃ SchemesCurvesNs794 : ℕ → ℝ, (∀ m, 1 ≤ SchemesCurvesNs794 m) ∧
      MvpolyPolyDerivStruct48 P SchemesCurvesNs794 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, SchemesCurvesNs794 m ≤ ε * coreArithmeticDef_78 (P m) ^ 2

def CoreArithmeticNs2152 : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : ℕ → ι → ℂ) (u : ℕ → ℂ), (∀ m i, IsAlgebraic ℚ (g m i)) →
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (matrix_linear_le_lem_32 g))) (Germ.ofFun u : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) →
      ∃ C : ℝ, ∀ᶠ m in hyp, affineHeight (u m) ≤ C * (1 + primeDef_4 (g m))

def MvpolyPolyDerivStruct50 : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (F : MvPolynomial (Option σ) ℤ) (U : Option σ → MatrixLinearNs1090 E)
    (b : τ → Option σ → PolynomialRingsNs1248 E), MvPolynomial.aeval (fun i => sqrtDef_2 (U i)) F = 0 →
    sqrtDef_16 (U none) * MvPolynomial.aeval (fun i => sqrtDef_2 (U i)) (MvPolynomial.pderiv none F) ≠ 0 →
    (∀ a : Option σ → PolynomialRingsNs1248 E, IsAlgebraic (IntermediateField.adjoin ℚ
        (Set.range (derivMvpolyPolyDef F (fun i => sqrtDef_2 (U i)) fun i => sqrtDef_16 (U i)))) (sqrtDef_2 (sum_eq_lem_42 a U)) →
      ∃ q : PolynomialRingsNs1248 E, q ≠ 0 ∧ q • a ∈ Submodule.span (PolynomialRingsNs1248 E) (Set.range b)) →
      ¬ AlgebraicIndependent ℚ fun k => sqrtDef_2 (sum_eq_lem_42 (b k) U)

def CoreArithmeticNs3740 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → MatrixLinearNs1090 E) (SchemesCurvesNs794 : ℕ → ℝ), (∀ m i, WittSubspaceNs1056 (P m i)) → (∀ m, 1 ≤ SchemesCurvesNs794 m) → MvpolyPolyDerivStruct48 P SchemesCurvesNs794 →
    ∀ (τ : Type) [Fintype τ] (c : τ → Fin n → PolynomialRingsNs1248 E), (∀ k, AbelianHeightsNs314 P SchemesCurvesNs794 (c k)) →
      AlgebraicIndependent ℚ (matrix_linear_le_lem_32 fun m k => sqrtDef_2 (sum_eq_lem_42 (c k) (P m))) → ∀ (r : ℕ) (z : Fin r → Fin n → PolynomialRingsNs1248 E),
        (∀ lam : Fin r → PolynomialRingsNs1248 E, AbelianHeightsNs314 P SchemesCurvesNs794 (∑ l, lam l • z l) → lam = 0) →
          AlgebraicIndependent ℚ (matrix_linear_le_lem_32 fun m k => sqrtDef_2 (sum_eq_lem_42 (Sum.elim c z k) (P m)))

def EuclideanPlaneR2 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → MatrixLinearNs1090 E) (SchemesCurvesNs794 : ℕ → ℝ), ArtinGaloisNs2700 P → (∀ m, 1 ≤ SchemesCurvesNs794 m) → MvpolyPolyDerivStruct48 P SchemesCurvesNs794 →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, SchemesCurvesNs794 m ≤ ε * coreArithmeticDef_78 (P m) ^ 2) → False

theorem artin_galois_eq_lem_7144 {s : ℕ} {κ : Fin s → ℂ} (m1 : MatrixLinearNs328 E) (matrix_linear_eq_lem_12938 : MatrixLinearNs1582 E κ) (combinatoricsGraphDef_634 : PolynomialRingsNs1868 E κ) (e1 : CoreArithmeticNs3744 E κ)
    (abelianHeightsDef_260 : CoreArithmeticNs1616 E κ) (e2 : EuclideanPlaneR2 E) (h : MvpolyPolyDerivStruct38) (n : ℕ) : MatrixLinearNs2520 E n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hP h0
    by_contra hc
    have hb : ArtinGaloisNs2700 P := m1 n P ih hP h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, coreArithmeticDef_78 (P m) ≤ (CombinatoricsGraphNs270 κ P m : ℝ) ^ j
    · exact combinatoricsGraphDef_634 n P hb (matrix_linear_eq_lem_12938 n P hb hs)
    · have hl : ConvexMeasureConeNs24 κ P := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      obtain ⟨SchemesCurvesNs794, h1, h2, h3⟩ := abelianHeightsDef_260 h n P hl (e1 n P hb hl)
      exact e2 n P SchemesCurvesNs794 hb h1 h2 h3

def ArtinGaloisStruct566 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → MatrixLinearNs1090 E), (∀ m i, WittSubspaceNs1056 (P m i)) →
    ∀ᶠ m in hyp, finrankSubmoduleSubmoduleDef_2 (MatrixLinearNs596 (P m)) ≤ finrankSubmoduleSubmoduleDef_2 (IsSubmoduleAbsEventuallyPred2 P) + artinGaloisDef_952 P

def MatrixLinearNs352 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → MatrixLinearNs1090 E) (U : τ → MatrixLinearNs1090 E) (S : ℝ),
    AlgebraicIndependent ℚ (fun k => sqrtDef_2 (U k)) → ∃ (P' : ι ⊕ τ → MatrixLinearNs1090 E) (r : ℕ), 0 < r ∧ (∀ i, WittSubspaceNs1056 (P' i)) ∧
      (∀ k, r • P' (Sum.inr k) = 0) ∧
      (∀ a : ι ⊕ τ → PolynomialRingsNs1248 E, MatrixLinearNs466 a S → (sum_eq_lem_42 a (Sum.elim P U) = 0 ↔ sum_eq_lem_42 a P' = 0)) ∧
      (∀ i, P' i = 0 ↔ Sum.elim P U i = 0) ∧ ∀ G : MvPolynomial (Fin s ⊕ ((ι ⊕ τ) ⊕ (ι ⊕ τ))) ℤ,
        MvPolynomial.aeval (Sum.elim κ (co (Sum.elim P U))) G = 0 → MvPolynomial.aeval (Sum.elim κ (co P')) G = 0

def PolynomialRingsNs1402 : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → MatrixLinearNs1090 E) (t : τ → ℂ), AlgebraicIndependent ℚ t →
    ∃ k : ℕ, ∀ U : τ → MatrixLinearNs1090 E, (∀ i, sqrtDef_2 (U i) = t i + k) → ∀ (a : ι → PolynomialRingsNs1248 E) (c : τ → PolynomialRingsNs1248 E),
      sum_eq_lem_42 a P + sum_eq_lem_42 c U = 0 → c = 0

def CardStruct86 : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ℕ → ι → MatrixLinearNs1090 E) (t : ℕ → τ → ℂ),
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (t m)) → ∀ᶠ m in hyp,
      finrankSubmoduleSubmoduleDef_2 (MatrixLinearNs596 (P m)) + Fintype.card τ ≤ finrankSubmoduleSubmoduleDef_2 (IsSubmoduleAbsEventuallyPred2 P) + mvpolyPolyIdealDef_142 ℚ (Sum.elim (matrix_linear_le_lem_32 fun m => co (P m)) (matrix_linear_le_lem_32 t))

def CoreArithmeticNs3954 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n q → ∀ P : Fin n → MatrixLinearNs1090 E, (∀ i, P i ≠ 0) →
    Fin.append (fun i => sqrtDef_2 (P i)) (fun i => sqrtDef_16 (P i)) ∈ mvpolyPolyDef_1024 q →
    (∀ F : MvPolynomial (Fin (n + n)) AlgebraicNumbers,
      MvPolynomial.aeval (Fin.append (fun i => sqrtDef_2 (P i)) fun i => sqrtDef_16 (P i)) F = 0 →
        MvPolynomial.map (algebraMap AlgebraicNumbers ℂ) F ∈ q) → mvpolyPolyIdealDef_108 E (mvpolyPolyDef_1024 q) = finrankSubmoduleSubmoduleDef_2 (MatrixLinearNs596 P)

def IsMvpolyPolyIdealExistsPred44 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    ∃ S : Finset (MvPolynomial (Fin (n + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub E n q → p ≤ q → defect E n q < defect E n p → ∃ F ∈ S, F ∈ q

structure MatrixLinearNs2264 : Prop where
  q0 : ∀ E, CoreArithmeticNs3418 E
  witt_subspace_eq_lem_336 : ∀ E, CoreArithmeticNs1878 E
  aut : IsArtinGaloisExistsPred448
  ex : IsAbelianHeightsExistsPred244
  rho : ∀ E, CoreArithmeticNs3418 E → CoreArithmeticNs1878 E → IsArtinGaloisExistsPred278 E
  act : ∀ E {s} (κ : Fin s → ℂ), CoreArithmeticNs2294 E κ → CoreArithmeticNs3418 E → CoreArithmeticNs1878 E → IsArtinGaloisExistsPred448 → IsPolynomialRingsExistsPred286 E κ
  con : ∀ E {s} (κ : Fin s → ℂ), CoreArithmeticNs2294 E κ → CoreArithmeticNs3418 E → CoreArithmeticNs1878 E → IsNcardExistsPred28 E κ
  hat : ∀ E {s} (κ : Fin s → ℂ), CoreArithmeticNs2294 E κ → CoreArithmeticNs3418 E → IsArtinGaloisExistsPred448 → IsNcardExistsPred28 E κ → IsArtinGaloisIffPred68 E
  om : ∀ E {s} (κ : Fin s → ℂ), CoreArithmeticNs2294 E κ → CoreArithmeticNs3418 E → PolynomialRingsNs1444 E
  ht : ∀ E {s} (κ : Fin s → ℂ), CoreArithmeticNs2294 E κ → CoreArithmeticNs3418 E → CoreArithmeticNs1878 E → IsPolynomialRingsExistsPred286 E κ → ComplexAnalyticNs108 E κ
  polynomial_rings_eq_lem_4406 : ∀ E, CoreArithmeticNs1878 E → SchemesCurvesNs650 E
  prop_fld_1856 : ∀ E, CoreArithmeticNs3418 E → IsArtinGaloisExistsPred254 E
  red : ∀ E, CoreArithmeticNs3418 E → IsArtinGaloisExistsPred504 E
  val_fld_6362 : IsCardNormAbsExistsPred4
  val_fld_6404 : MvpolyPolyStruct96
  polynomial_rings_lt_lem_158 : CoreArithmeticNs2152
  c1 : ∀ E, SchemesCurvesNs34 E
  witt_subspace_le_lem_1198 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IsArtinGaloisNeZeroPred30 E κ
  res : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IsArtinGaloisExistsPred254 E → IsSumMemPred12 E
  matrixDef_332 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IsSumMemPred12 E → IsSumEqZeroPred22 E
  wz : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IsSumEqZeroPred22 E → ArtinGaloisStruct376 E
  m1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → MatrixLinearNs328 E
  log_sum_prod_exists_lem : ∀ E {s} (κ : Fin s → ℂ), Base E κ → CoreArithmeticNs180 E κ
  c2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IsSumEqZeroPred22 E → ArtinGaloisNs674 E
  matrix_linear_eq_lem_12938 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IsArtinGaloisNeZeroPred30 E κ → IsCardNormAbsExistsPred4 → SchemesCurvesNs34 E → ArtinGaloisNs674 E → MatrixLinearNs1582 E κ
  combinatoricsGraphDef_634 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → CoreArithmeticNs180 E κ → ArtinGaloisStruct376 E → PolynomialRingsNs1868 E κ
  p1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → PolynomialRingsNs244 E κ
  core_arithmetic_ne_zero_lem_70 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IsArtinGaloisExistsPred504 E → MatrixLinearNs1854 E κ
  matrix_linear_eq_lem_10522 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → ArtinGaloisNs2896.IsPrimeSpectrumGaloisIdealLePred → MatrixLinearNs1854 E κ → ArtinGaloisNs2836 E κ
  val_fld_6128 : ArtinGaloisNs2896.IsPrimeSpectrumGaloisIdealLePred
  val_fld_5902 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AbelianHeightsNs278 E
  prop_fld_1584 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → MvpolyPolyStruct96 → MvpolyPolyAbsStruct16 E κ
  prop_fld_2136 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → CoreArithmeticNs180 E κ → ArtinGaloisStruct376 E → MvpolyPolyAbsStruct16 E κ → MatrixLinearNs1518 E κ
  prop_fld_1418 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → MatrixLinearNs1518 E κ → ConvexMeasureNs702 E κ
  fin : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IsSumMemPred12 E → IsMvpolyPolyMatrixEventuallyPred E κ
  prop_fld_2338 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → ConvexMeasureNs702 E κ → IsMvpolyPolyMatrixEventuallyPred E κ → CoreArithmeticNs1822 E κ
  e1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → CoreArithmeticNs180 E κ → PolynomialRingsNs244 E κ → ArtinGaloisNs2836 E κ → AbelianHeightsNs278 E → CoreArithmeticNs1822 E κ → CoreArithmeticNs3744 E κ
  abelianHeightsDef_260 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → CoreArithmeticNs1616 E κ
  prop_fld_1578 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IsSumMemPred12 E → MvpolyPolyDerivStruct50 E
  complexAnalyticDef_38 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → CoreArithmeticNs2152 → MvpolyPolyDerivStruct50 E → CoreArithmeticNs3740 E
  e2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → CoreArithmeticNs3740 E → EuclideanPlaneR2 E
  linear_recurrence_eq_lem_476 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → (∀ n, MatrixLinearNs2520 E n) → ArtinGaloisStruct566 E
  t2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → MatrixLinearNs352 E κ
  matrix_linear_le_lem_2088 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → PolynomialRingsNs1402 E
  IsNormNormLePred : ∀ E {s} (κ : Fin s → ℂ), Base E κ → MatrixLinearNs352 E κ → PolynomialRingsNs1402 E → ArtinGaloisStruct566 E → CardStruct86 E
  g1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IsArtinGaloisExistsPred504 E → MatrixLinearNs352 E κ → CoreArithmeticNs3954 E
  matrix_linear_le_lem_2040 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → CoreArithmeticNs3954 E → CardStruct86 E → IsMvpolyPolyIdealExistsPred44 E
  prop_fld_2268 : (MvpolyPolyDerivStruct38 → ∀ E, IsMvpolyPolyIdealExistsPred44 E) → IsMvpolyPolyIdealExistsPred86
  opt : IsMvpolyPolyIdealExistsPred86 → IsMvpolyPolyIdealLePred22

theorem matrix_linear_prop_lem_2180 (l : MatrixLinearNs2264) : IsMvpolyPolyIdealExistsPred86 ∧ IsMvpolyPolyIdealLePred22 ∧ IsAbelianHeightsExistsPred244 := by
  have hO : MvpolyPolyDerivStruct38 → ∀ E, IsMvpolyPolyIdealExistsPred44 E := fun h E => by
    obtain ⟨s, κ, hk⟩ := l.rho E (l.q0 E) (l.witt_subspace_eq_lem_336 E)
    have ha := l.act E κ hk (l.q0 E) (l.witt_subspace_eq_lem_336 E) l.aut
    have hc := l.con E κ hk (l.q0 E) (l.witt_subspace_eq_lem_336 E)
    have b : Base E κ := ⟨hk, l.q0 E, l.witt_subspace_eq_lem_336 E, l.aut, ha, hc, l.hat E κ hk (l.q0 E) l.aut hc,
      l.om E κ hk (l.q0 E), l.ht E κ hk (l.q0 E) (l.witt_subspace_eq_lem_336 E) ha, l.polynomial_rings_eq_lem_4406 E (l.witt_subspace_eq_lem_336 E)⟩
    have hres := l.res E κ b (l.prop_fld_1856 E (l.q0 E))
    have hax := l.matrixDef_332 E κ b hres
    have hwz := l.wz E κ b hax
    have matrix_linear_eq_zero_lem_508 := l.log_sum_prod_exists_lem E κ b
    have h_step_hyp_26672 := l.red E (l.q0 E)
    have h_step_hyp_8184 := l.prop_fld_2338 E κ b (l.prop_fld_1418 E κ b (l.prop_fld_2136 E κ b matrix_linear_eq_zero_lem_508 hwz (l.prop_fld_1584 E κ b l.val_fld_6404))) (l.fin E κ b hres)
    exact l.matrix_linear_le_lem_2040 E κ b (l.g1 E κ b h_step_hyp_26672 (l.t2 E κ b)) (l.IsNormNormLePred E κ b (l.t2 E κ b) (l.matrix_linear_le_lem_2088 E κ b) (l.linear_recurrence_eq_lem_476 E κ b
      (artin_galois_eq_lem_7144 E (l.m1 E κ b) (l.matrix_linear_eq_lem_12938 E κ b (l.witt_subspace_le_lem_1198 E κ b) l.val_fld_6362 (l.c1 E) (l.c2 E κ b hax))
        (l.combinatoricsGraphDef_634 E κ b matrix_linear_eq_zero_lem_508 hwz) (l.e1 E κ b matrix_linear_eq_zero_lem_508 (l.p1 E κ b) (l.matrix_linear_eq_lem_10522 E κ b l.val_fld_6128 (l.core_arithmetic_ne_zero_lem_70 E κ b h_step_hyp_26672))
          (l.val_fld_5902 E κ b) h_step_hyp_8184) (l.abelianHeightsDef_260 E κ b) (l.e2 E κ b (l.complexAnalyticDef_38 E κ b l.polynomial_rings_lt_lem_158 (l.prop_fld_1578 E κ b hres))) h)))
  exact ⟨l.prop_fld_2268 hO, l.opt (l.prop_fld_2268 hO), l.ex⟩

end

end AbelianHeightsNs494
