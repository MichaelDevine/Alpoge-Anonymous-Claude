import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

noncomputable def matrixLinearDef_1382 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (x : F) :
    SchemesCurvesNs8 k F :=
  SchemesCurvesNs8.wittCoeffWittDef fun P : Place k F => max 0 (-(P.nat_deg_exists_lem x))

noncomputable def submoduleDef_68 (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (Place k F → F) :=
  Submodule.span k {α | {P : Place k F | ¬ P.suppSumProdDef 0 (α P)}.Finite}

noncomputable def submoduleDef_54 {k F : Type} [Field k] [Field F] [Algebra k F] (E : SchemesCurvesNs8 k F) :
    Submodule k (Place k F → F) :=
  Submodule.span k {α | ∀ P : Place k F, P.suppSumProdDef (-(E P)) (α P)}

noncomputable def prod_eq_lem_8 (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (Place k F → F) :=
  LinearMap.range (LinearMap.pi fun _ : Place k F => (LinearMap.id : F →ₗ[k] F))

abbrev mvpolyPolyDef_588 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : SchemesCurvesNs8 k F) : Type :=
  ↥(submoduleDef_68 k F) ⧸ Submodule.comap (submoduleDef_68 k F).subtype (submoduleDef_54 E ⊔ prod_eq_lem_8 k F)

noncomputable def finrankDef_8 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : SchemesCurvesNs8 k F) : ℕ :=
  Module.finrank k (mvpolyPolyDef_588 k E)

def IsArtinGaloisExistsPred216 {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) : Prop :=
  ∃ n : ℕ, FiniteDimensional k (LinearMap.range (φ ^ n))

noncomputable def artinGaloisDef_1542 {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) : k :=
  if h : IsArtinGaloisExistsPred216 φ then
    LinearMap.trace k _ (φ.restrict (p := LinearMap.range (φ ^ Nat.find h))
      (q := LinearMap.range (φ ^ Nat.find h)) (fun x hx => by
        obtain ⟨y, rfl⟩ := hx
        exact ⟨φ y, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩))
  else 0

noncomputable def artinGaloisDef_282 {k V : Type} [Field k] [AddCommGroup V] [Module k V] (π f g : V →ₗ[k] V) : k :=
  artinGaloisDef_1542 (π ∘ₗ f ∘ₗ π ∘ₗ g - π ∘ₗ g ∘ₗ π ∘ₗ f)

def ArtinGaloisStruct326 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) →
    Transcendental k x ∧ FiniteDimensional (IntermediateField.adjoin k {x}) F

def ArtinGaloisStruct336 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (P : Place k F),
  IsDiscreteValuationRing P.R

def ArtinGaloisStruct448 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) → ∃ P : Place k F, 0 < P.nat_deg_exists_lem x

def ArtinGaloisStruct150 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (P Q : Place k F),
  P ≠ Q → ∃ z : F, z ≠ 0 ∧ 0 < P.nat_deg_exists_lem z ∧ Q.nat_deg_exists_lem z ≤ 0

def ArtinGaloisStruct450 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (S : Finset (Place k F)) (P : Place k F), P ∈ S →
    ∃ u : F, u ≠ 0 ∧ 0 < P.nat_deg_exists_lem u ∧ ∀ Q ∈ S, Q ≠ P → Q.nat_deg_exists_lem u < 0

def FinrankSumStruct16 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (x : F)
  (S : Finset (Place k F)), (∀ c : k, x ≠ algebraMap k F c) →
    ∑ P ∈ S, max 0 (P.nat_deg_exists_lem x) ≤ (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)

def FinrankStruct48 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (A B : SchemesCurvesNs8 k F), A ≤ B →
    (Module.finrank k (matrixDef_200 k B) : ℤ) ≤ Module.finrank k (matrixDef_200 k A) + (B - A).deg_ne_lem

def FinrankStruct146 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) → ∃ c : ℤ, ∀ r : ℕ,
    (r : ℤ) * Module.finrank (IntermediateField.adjoin k {x}) F - c ≤
      Module.finrank k (matrixDef_200 k ((r : ℤ) • matrixLinearDef_1382 k x))

def FinrankStruct138 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F],
  ∃ γ : ℤ, ∀ E : SchemesCurvesNs8 k F, E.deg_ne_lem + 1 - γ ≤ Module.finrank k (matrixDef_200 k E)

def FinrankStruct30 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (A B : SchemesCurvesNs8 k F), A ≤ B → FiniteDimensional k (mvpolyPolyDef_588 k A) →
    FiniteDimensional k (mvpolyPolyDef_588 k B) ∧ (finrankDef_8 k A : ℤ) - finrankDef_8 k B =
      (B - A).deg_ne_lem - ((Module.finrank k (matrixDef_200 k B) : ℤ) - Module.finrank k (matrixDef_200 k A))

def FinrankStruct12 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F],
  ∃ γ : ℤ, ∀ E : SchemesCurvesNs8 k F, FiniteDimensional k (mvpolyPolyDef_588 k E) ∧
    (Module.finrank k (matrixDef_200 k E) : ℤ) - finrankDef_8 k E = E.deg_ne_lem + 1 - γ

def ArtinGaloisStruct44 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (lam mu : (Place k F → F) →ₗ[k] k) (E E' : SchemesCurvesNs8 k F),
    (∀ α ∈ submoduleDef_54 E ⊔ prod_eq_lem_8 k F, lam α = 0) → (∀ α ∈ submoduleDef_54 E' ⊔ prod_eq_lem_8 k F, mu α = 0) →
    (∃ α ∈ submoduleDef_68 k F, lam α ≠ 0) → ∃ f : F, ∀ α ∈ submoduleDef_68 k F, mu α = lam (fun P => f * α P)

def SumStruct98 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (Φ : Frame k F),
  ∃ lam : (Place k F → F) →ₗ[k] k,
    (∀ α ∈ submoduleDef_68 k F, ∀ S : Finset (Place k F), (∀ P ∉ S, P.suppSumProdDef (-(Φ.K P)) (α P)) →
      lam α = ∑ P ∈ S, Φ.tensor_liouville_le_lem_2 P (α P)) ∧ ∀ α ∈ prod_eq_lem_8 k F, lam α = 0

def FinrankStruct76 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ : Frame k F) (E : SchemesCurvesNs8 k F), finrankDef_8 k E = Module.finrank k (matrixDef_200 k (Φ.K - E))

def FinrankStruct36 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ : Frame k F), Module.finrank k (submoduleDef_60 k F) = Module.finrank k (matrixDef_200 k Φ.K)

def SuppStruct2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (Φ : Frame k F),
  (Function.support fun P : Place k F => -(P.nat_deg_exists_lem (Φ.D P.polynomial_rings_exists_lem_18))).Finite

def ArtinGaloisStruct180 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (P : Place k F) (a : Derivation ℤ F F) (b : Derivation ℤ k k),
    (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    ∃ c : ℤ, ∀ f : F, P.suppSumProdDef 0 f → P.suppSumProdDef (-c) (a f)

def ArtinGaloisStruct426 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], MatrixLinearNs232 k (RatFunc k)

def SubmoduleStruct26 : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V)
  (W : Submodule k V) (n : ℕ) (h : ∀ v ∈ W, φ v ∈ W), FiniteDimensional k W →
    (∀ v, (φ ^ n) v ∈ W) → IsArtinGaloisExistsPred216 φ ∧ artinGaloisDef_1542 φ = LinearMap.trace k W (φ.restrict h)

def SubmoduleStruct82 : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
  (A B : Submodule k V) (π f g : V →ₗ[k] V), (∀ v, π v ∈ A) → (∀ v ∈ A, π v = v) →
    FiniteDimensional k ↥(A ⊓ B) → FiniteDimensional k (V ⧸ (A ⊔ B)) →
    (∀ v ∈ B, f v ∈ B) → (∀ v ∈ B, g v ∈ B) → f ∘ₗ g = g ∘ₗ f →
    (∃ W : Submodule k V, FiniteDimensional k W ∧ ∀ a ∈ A, f a ∈ A ⊔ W) →
    (∃ W : Submodule k V, FiniteDimensional k W ∧ ∀ a ∈ A, g a ∈ A ⊔ W) →
    IsArtinGaloisExistsPred216 (π ∘ₗ f ∘ₗ π ∘ₗ g - π ∘ₗ g ∘ₗ π ∘ₗ f) ∧ artinGaloisDef_282 π f g = 0

def ArtinGaloisStruct506 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ : Frame k F) (P : Place k F) (f g : F) (π : F →ₗ[k] F), (∀ v, π v ∈ P.R) → (∀ v ∈ P.R, π v = v) →
    IsArtinGaloisExistsPred216 (π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) ∧
    artinGaloisDef_282 π (LinearMap.mulLeft k f) (LinearMap.mulLeft k g) = Φ.tensor_liouville_le_lem_2 P (f * Φ.D g)

def IsArtinGaloisEqPred1468 : Prop := ArtinGaloisStruct326

def IsArtinGaloisEqPred692 : Prop := ArtinGaloisStruct30

def IsArtinGaloisEqPred2118 : Prop := ArtinGaloisStruct526

def IsArtinGaloisEqPred1956 : Prop := ArtinGaloisStruct426

def IsArtinGaloisEqPred2162 : Prop := ArtinGaloisStruct326 → ArtinGaloisStruct336

def IsArtinGaloisEqPred1884 : Prop := ArtinGaloisStruct336 → ArtinGaloisStruct316 ∧ ArtinGaloisStruct216 ∧ ArtinGaloisStruct412 ∧ ArtinGaloisStruct296 ∧ ArtinGaloisStruct334

def IsArtinGaloisEqPred1216 : Prop := ArtinGaloisStruct336 → ArtinGaloisStruct326 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct298

def IsArtinGaloisEqPred590 : Prop := ArtinGaloisStruct336 → ArtinGaloisStruct326 → ArtinGaloisStruct316 → ArtinGaloisStruct296 → ArtinGaloisStruct448

def IsArtinGaloisEqPred1542 : Prop := ArtinGaloisStruct448 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct294

def IsArtinGaloisEqPred1524 : Prop := ArtinGaloisStruct336 → ArtinGaloisStruct316 → ArtinGaloisStruct296 → ArtinGaloisStruct150

def IsArtinGaloisEqPred1720 : Prop := ArtinGaloisStruct150 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct450

def IsArtinGaloisEqPred458 : Prop := ArtinGaloisStruct450 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct334 → ArtinGaloisStruct22

def IsArtinGaloisEqPred2036 : Prop := ArtinGaloisStruct22 → ArtinGaloisStruct326 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct334 → ArtinGaloisStruct298 →
  FinrankSumStruct16

def IsArtinGaloisEqPred472 : Prop := FinrankSumStruct16 → ArtinGaloisStruct316 → ArtinGaloisStruct412 → AbsStruct76

def IsArtinGaloisEqPred1508 : Prop := ArtinGaloisStruct448 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct446

def IsArtinGaloisEqPred1520 : Prop := ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct230

def IsArtinGaloisEqPred1144 : Prop := ArtinGaloisStruct230 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct334 → ArtinGaloisStruct298 → ArtinGaloisStruct446 →
  ArtinGaloisStruct182 ∧ FinrankStruct48

def IsArtinGaloisEqPred1684 : Prop := ArtinGaloisStruct326 → ArtinGaloisStruct230 → ArtinGaloisStruct182 → FinrankStruct48 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → AbsStruct76 →
  ArtinGaloisStruct22 → FinrankStruct146

def IsArtinGaloisEqPred250 : Prop := FinrankStruct146 → FinrankSumStruct16 → ArtinGaloisStruct182 → FinrankStruct48 → ArtinGaloisStruct326 → AbsStruct76 → ArtinGaloisStruct316 → FinrankStruct102

def IsArtinGaloisEqPred2050 : Prop := FinrankStruct102 → AbsStruct76 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct318

def IsArtinGaloisEqPred558 : Prop := FinrankStruct146 → FinrankStruct102 → ArtinGaloisStruct318 → ArtinGaloisStruct182 → FinrankStruct48 → ArtinGaloisStruct230 → AbsStruct76 → ArtinGaloisStruct316 → ArtinGaloisStruct216 →
  ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct22 → FinrankStruct138

def IsArtinGaloisEqPred1828 : Prop := ArtinGaloisStruct22 → ArtinGaloisStruct182 → FinrankStruct48 → ArtinGaloisStruct230 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 →
  ArtinGaloisStruct334 → ArtinGaloisStruct298 → FinrankStruct30

def IsArtinGaloisEqPred1862 : Prop := FinrankStruct30 → FinrankStruct138 → ArtinGaloisStruct182 → FinrankStruct48 → ArtinGaloisStruct318 → ArtinGaloisStruct230 → ArtinGaloisStruct22 → ArtinGaloisStruct316 → ArtinGaloisStruct216 →
  ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct298 → ArtinGaloisStruct334 → FinrankStruct12

def IsArtinGaloisEqPred1526 : Prop := FinrankStruct12 → ArtinGaloisStruct182 → FinrankStruct48 → ArtinGaloisStruct230 → ArtinGaloisStruct318 → AbsStruct76 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 →
  ArtinGaloisStruct296 → ArtinGaloisStruct44

def IsArtinGaloisEqPred872 : Prop := ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct298 → ArtinGaloisStruct334 → ArtinGaloisStruct274 ∧ SumStruct102

def IsArtinGaloisEqPred2046 : Prop := ArtinGaloisStruct274 → SumStruct102 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct298 → ArtinGaloisStruct354

def IsArtinGaloisEqPred1872 : Prop := ArtinGaloisStruct336 → ArtinGaloisStruct150 → ArtinGaloisStruct448 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct326 → ArtinGaloisStruct410

def IsArtinGaloisEqPred1916 : Prop := ArtinGaloisStruct326 → ArtinGaloisStruct30 → ArtinGaloisStruct526 → IsLinearRecurrenceLtPred6

def IsArtinGaloisEqPred2116 : Prop := ArtinGaloisStruct326 → ArtinGaloisStruct30 → ArtinGaloisStruct190

def IsArtinGaloisEqPred470 : Prop := ArtinGaloisStruct410 → ArtinGaloisStruct326 → IsLinearRecurrenceLtPred6 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct298 →
  ArtinGaloisStruct150 → ArtinGaloisStruct180

def IsArtinGaloisEqPred658 : Prop := ArtinGaloisStruct180 → ArtinGaloisStruct274 → SumStruct102 → ArtinGaloisStruct354 → IsLinearRecurrenceLtPred6 → ArtinGaloisStruct190 → ArtinGaloisStruct316 →
  ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct298 → SumStruct90

def IsArtinGaloisEqPred2144 : Prop := AbsStruct76 → FinrankStruct102 → SumStruct90 → ArtinGaloisStruct354 → ArtinGaloisStruct190 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 →
  ArtinGaloisStruct334 → SuppStruct2

def IsArtinGaloisEqPred444 : Prop := SumStruct90 → ArtinGaloisStruct354 → ArtinGaloisStruct190 → ArtinGaloisStruct316 → ArtinGaloisStruct334 → SuppStruct2 → IsLinearRecurrenceLtPred6 → ArtinGaloisStruct216 →
  ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct500

def IsArtinGaloisEqPred1192 : Prop := ArtinGaloisStruct354 → SumStruct102 → ArtinGaloisStruct274 → SumStruct90 → ArtinGaloisStruct190 → IsLinearRecurrenceLtPred6 → ArtinGaloisStruct316 →
  ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct298 → ArtinGaloisStruct48

def IsArtinGaloisEqPred1712 : Prop := ArtinGaloisStruct190 → ArtinGaloisStruct312

def IsArtinGaloisEqPred2008 : Prop := ArtinGaloisStruct354 → ArtinGaloisStruct274 → SumStruct102 → ArtinGaloisStruct48 → ArtinGaloisStruct500 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 →
  ArtinGaloisStruct296 → ArtinGaloisStruct298 → ArtinGaloisStruct334 → ArtinGaloisStruct480 ∧ ArtinGaloisStruct404 ∧ ArtinGaloisStruct148

def IsArtinGaloisEqPred2250 : Prop := ArtinGaloisStruct354 → ArtinGaloisStruct274 → SumStruct90 → ArtinGaloisStruct48 → ArtinGaloisStruct190 → ArtinGaloisStruct316 → ArtinGaloisStruct334 → ArtinGaloisStruct216 →
  ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct366

def IsCoreArithmeticEqPred134 : Prop := SubmoduleStruct26

def IsArtinGaloisEqPred1140 : Prop := SubmoduleStruct26 → SubmoduleStruct82

def IsArtinGaloisEqPred894 : Prop := SubmoduleStruct26 → ArtinGaloisStruct354 → ArtinGaloisStruct274 → SumStruct102 → SumStruct90 → ArtinGaloisStruct190 → ArtinGaloisStruct316 →
  ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct298 → ArtinGaloisStruct334 → ArtinGaloisStruct506

def IsArtinGaloisEqPred1230 : Prop := SubmoduleStruct82 → ArtinGaloisStruct506 → SubmoduleStruct26 → FinrankStruct12 → ArtinGaloisStruct446 → ArtinGaloisStruct230 → ArtinGaloisStruct182 → ArtinGaloisStruct316 →
  ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct334 → ArtinGaloisStruct22 → ArtinGaloisStruct312 → SumStruct20

def IsArtinGaloisEqPred1310 : Prop := SumStruct20 → ArtinGaloisStruct480 → ArtinGaloisStruct404 → SuppStruct2 → ArtinGaloisStruct500 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 →
  SumStruct98

def IsArtinGaloisEqPred1302 : Prop := ArtinGaloisStruct44 → SumStruct98 → FinrankStruct12 → ArtinGaloisStruct480 → ArtinGaloisStruct404 → ArtinGaloisStruct148 → ArtinGaloisStruct500 → ArtinGaloisStruct230 →
  ArtinGaloisStruct22 → ArtinGaloisStruct274 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct334 → ArtinGaloisStruct298 → ArtinGaloisNs52

def IsArtinGaloisEqPred236 : Prop := ArtinGaloisNs52 → FinrankStruct12 → SumStruct98 → ArtinGaloisStruct230 → ArtinGaloisStruct182 → ArtinGaloisStruct480 → ArtinGaloisStruct404 → ArtinGaloisStruct148 → ArtinGaloisStruct500 →
  ArtinGaloisStruct22 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct334 → FinrankStruct76

def IsArtinGaloisEqPred746 : Prop := IsLinearRecurrenceLtPred6 → ArtinGaloisStruct190 → ArtinGaloisStruct500 → ArtinGaloisStruct230 → SuppStruct2 → SumStruct90 → ArtinGaloisStruct316 → ArtinGaloisStruct216 →
  ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct334 → FinrankStruct36

def IsArtinGaloisEqPred1656 : Prop := FinrankStruct12 → FinrankStruct76 → FinrankStruct36 → ArtinGaloisStruct446 → ArtinGaloisStruct230 → ArtinGaloisStruct182 → ArtinGaloisStruct412 →
  FinrankStruct134

def IsArtinGaloisEqPred1296 : Prop := FinrankStruct134 → ArtinGaloisStruct446 → ArtinGaloisStruct230 → ArtinGaloisStruct182 → ArtinGaloisStruct412 → ArtinGaloisStruct278

def IsArtinGaloisEqPred448 : Prop := ArtinGaloisStruct318 → AbsStruct76 → ArtinGaloisStruct230 → ArtinGaloisStruct316 → ArtinGaloisStruct602

def IsArtinGaloisEqPred1124 : Prop := FinrankStruct134 → ArtinGaloisStruct278 → ArtinGaloisStruct602 → ArtinGaloisStruct182 → FinrankStruct48 → ArtinGaloisStruct230 → ArtinGaloisStruct318 → AbsStruct76 → ArtinGaloisStruct316 →
  IsLinearRecurrenceLtPred6 → ArtinGaloisStruct294 → FinrankStruct84 ∧ FinrankStruct118 ∧ FinrankStruct114

def IsArtinGaloisEqPred1730 : Prop := FinrankStruct134 → FinrankStruct84 → ArtinGaloisStruct22 → ArtinGaloisStruct230 → ArtinGaloisStruct602 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 →
  ArtinGaloisStruct296 → IsLinearRecurrenceLtPred6 → ArtinGaloisStruct50

def IsArtinGaloisEqPred2020 : Prop := FinrankStruct134 → ArtinGaloisStruct278 → FinrankStruct84 → FinrankStruct102 → ArtinGaloisStruct230 → ArtinGaloisStruct318 → AbsStruct76 → ArtinGaloisStruct316 → IsLinearRecurrenceLtPred6 →
  ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct268

def IsArtinGaloisEqPred1092 : Prop := ArtinGaloisStruct230 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct368

def IsArtinGaloisEqPred2190 : Prop := ArtinGaloisStruct368 → FinrankStruct134 → FinrankStruct84 → ArtinGaloisStruct602 → ArtinGaloisStruct230 → ArtinGaloisStruct182 → ArtinGaloisStruct316 → IsLinearRecurrenceLtPred6 →
  ArtinGaloisStruct108

def IsArtinGaloisEqPred1168 : Prop := ArtinGaloisStruct426 → ArtinGaloisStruct336 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct488

def IsArtinGaloisEqPred296 : Prop := ArtinGaloisStruct426 → ArtinGaloisStruct488 → ArtinGaloisStruct278 → ArtinGaloisStruct500 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct334 →
  IsLinearRecurrenceLtPred6 → ArtinGaloisStruct346

def IsArtinGaloisEqPred1844 : Prop := ArtinGaloisStruct326 → ArtinGaloisStruct234

def IsArtinGaloisEqPred794 : Prop := ArtinGaloisStruct326 → ArtinGaloisStruct678

def IsArtinGaloisEqPred460 : Prop := ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct334 → ArtinGaloisStruct600

def IsArtinGaloisEqPred1796 : Prop := ArtinGaloisStruct600 → FinrankStruct102 → ArtinGaloisStruct50 → AbsStruct76 → ArtinGaloisStruct446 → ArtinGaloisStruct448 → ArtinGaloisStruct316 → ArtinGaloisStruct216 →
  ArtinGaloisStruct412 → ArtinGaloisStruct296 → FinrankSumStruct18

def IsArtinGaloisEqPred620 : Prop := ArtinGaloisStruct600 → FinrankSumStruct18 → ArtinGaloisStruct230 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct334 → ArtinGaloisStruct540

def IsArtinGaloisEqPred1758 : Prop := FinrankSumStruct18 → ArtinGaloisStruct600 → ArtinGaloisStruct410 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct334 → ArtinGaloisStruct298 →
  ArtinGaloisStruct22 → SumStruct50

def IsArtinGaloisEqPred1768 : Prop := FinrankSumStruct18 → ArtinGaloisStruct600 → SumStruct50 → ArtinGaloisStruct410 → ArtinGaloisStruct298 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 →
  ArtinGaloisStruct22 → CoeffNatDegSumStruct

def IsArtinGaloisEqPred1610 : Prop := FinrankSumStruct18 → ArtinGaloisStruct600 → ArtinGaloisStruct278 → ArtinGaloisStruct500 → IsLinearRecurrenceLtPred6 → ArtinGaloisStruct30 → SuppStruct2 → SumStruct90 →
  ArtinGaloisStruct354 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct334 → AbsStruct76 → IsTendstoNeZeroPred4

def IsArtinGaloisEqPred348 : Prop := FinrankSumStruct18 → ArtinGaloisStruct600 → ArtinGaloisStruct22 → ArtinGaloisStruct262 → SumStruct50 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 →
  ArtinGaloisStruct296 → GaloisStruct2

def IsArtinGaloisEqPred1896 : Prop := GaloisStruct2 → FinrankSumStruct18 → ArtinGaloisStruct600 → ArtinGaloisStruct262 → ArtinGaloisStruct354 → SumStruct102 → ArtinGaloisStruct274 →
  ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct298 → IsArtinGaloisLePred4

def IsArtinGaloisEqPred510 : Prop := FinrankStruct134 → ArtinGaloisStruct278 → FinrankStruct84 → FinrankStruct118 → ArtinGaloisStruct678 → FinrankSumStruct18 → ArtinGaloisStruct600 → IsTendstoNeZeroPred4 →
  FinrankStruct102 → ArtinGaloisStruct230 → AbsStruct76 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → AbsStruct62

def IsArtinGaloisEqPred680 : Prop := ArtinGaloisStruct326 → ArtinGaloisNs2936

def IsArtinGaloisEqPred1786 : Prop := ArtinGaloisStruct326 → ArtinGaloisStruct350

def IsArtinGaloisEqPred2092 : Prop := ArtinGaloisStruct336 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct334 → ArtinGaloisStruct410 → ArtinGaloisStruct448 →
  ArtinGaloisStruct600 → IsArtinGaloisExistsPred152

def IsArtinGaloisEqPred544 : Prop := ArtinGaloisStruct30 → ArtinGaloisStruct526 → IsArtinGaloisExistsPred584

def IsArtinGaloisEqPred1210 : Prop := IsArtinGaloisExistsPred152 → ArtinGaloisStruct230 → ArtinGaloisStruct182 → FinrankStruct134 → ArtinGaloisStruct278 → FinrankStruct84 → FinrankStruct48 →
  IsLinearRecurrenceLtPred6 → IsFinrankEqZeroPred6

def IsArtinGaloisEqPred1590 : Prop := IsFinrankEqZeroPred6 → IsArtinGaloisExistsPred584 → IsArtinGaloisExistsPred152 → ArtinGaloisStruct500 → FinrankStruct134 → SuppStruct2 →
  IsLinearRecurrenceLtPred6 → IsArtinGaloisEqPred1476

def IsArtinGaloisEqPred112 : Prop := ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct296 → ArtinGaloisStruct262

def IsArtinGaloisEqPred732 : Prop := ArtinGaloisStruct262 → ArtinGaloisStruct326 → ArtinGaloisStruct542

end Arithmetic2.CoreArithmeticNs3662
