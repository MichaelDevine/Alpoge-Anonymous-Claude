module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.WittVector.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

section Field

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def IsSeparableEqPred10 {ι : Type} (x : ι → K) : Prop :=
  IsTranscendenceBasis k x ∧ Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) K


def matrixLinearDef_1404 {R : Type} [CommRing R] (p : ℕ) {g : ℕ} (x : Fin g → R)
    (c : (Fin g → Fin p) → R) : R :=
  ∑ a, c a ^ p * ∏ j, x j ^ (a j : ℕ)

variable (p : ℕ) (K)

structure WittMvpolyPolyStruct6 (C : Ω[K⁄k] →+ Ω[K⁄k]) : Prop where
  schemes_curves_eq_of_scheme_lem_452 : ∀ (f : K) (ω : Ω[K⁄k]), C (f ^ p • ω) = f • C ω
  map_exact : ∀ f : K, C (KaehlerDifferential.D k K f) = 0
  prop_fld_880 : ∀ f : K,
    C (f ^ (p - 1) • KaehlerDifferential.D k K f) = KaehlerDifferential.D k K f

end Field

section ConvexMeasureNs280

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (σ : Type)

def wittMvpolyPolyDef_26 (j : σ) : WittVector p (MvPolynomial (σ × Fin 2) k) :=
  WittVector.mk p fun n => if n = 0 then X (j, 0) else if n = 1 then X (j, 1) else 0

variable {σ}

def wittMvpolyPolyDef_40 (F : MvPolynomial σ (WittVector p k)) (n : ℕ) : MvPolynomial (σ × Fin 2) k :=
  (eval₂ (WittVector.map (C : k →+* MvPolynomial (σ × Fin 2) k)) (wittMvpolyPolyDef_26 p k σ) F).coeff n

def mvpolyPolyDerivDef_58 (j : σ) (P : MvPolynomial (σ × Fin 2) k) : MvPolynomial (σ × Fin 2) k :=
  pderiv (j, 0) P - X (j, 0) ^ (p - 1) * pderiv (j, 1) P

def IsWittSubspaceLtPred (P : MvPolynomial σ k) : MvPolynomial (σ × Fin 2) k :=
  rename (fun j => (j, (0 : Fin 2))) P

def core_arithmetic_le_lem_82 (F : MvPolynomial σ (WittVector p k)) : MvPolynomial σ k :=
  map (WittVector.constantCoeff : WittVector p k →+* k) F

end ConvexMeasureNs280


section Module

variable (p : ℕ) [Fact p.Prime] (k : Type) {K σ κ : Type} [Field k] [Field K] [Algebra k K]

def wittMvpolyPolyDef_2 (ξ : σ → K) : σ × Fin 2 → K := fun v => if v.2 = 0 then ξ v.1 else 0

def IsWittMvpolyPolyLtPred (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K × (σ → K) :=
  (aeval (wittMvpolyPolyDef_2 ξ) (wittMvpolyPolyDef_40 p k F 1),
    fun j => aeval (wittMvpolyPolyDef_2 ξ) (pderiv (j, 1) (wittMvpolyPolyDef_40 p k F 1)))

def submoduleWittMvpolyDef_8 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    Submodule K (K × (σ → K)) :=
  Submodule.span K (Set.range fun i => IsWittMvpolyPolyLtPred p k ξ (G i))

abbrev WittMvpolyPolyStruct38 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) : Type :=
  (K × (σ → K)) ⧸ submoduleWittMvpolyDef_8 p k ξ G

def wittMvpolyDef_20 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    K →ₗ[K] WittMvpolyPolyStruct38 p k ξ G :=
  (submoduleWittMvpolyDef_8 p k ξ G).mkQ ∘ₗ LinearMap.inl K K (σ → K)

def wittMvpolyDef_44 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k))
    (F : MvPolynomial σ (WittVector p k)) : WittMvpolyPolyStruct38 p k ξ G :=
  Submodule.Quotient.mk (IsWittMvpolyPolyLtPred p k ξ F)

abbrev WittMvpolyPolyStruct4 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) : Type :=
  (σ → K) ⧸ (submoduleWittMvpolyDef_8 p k ξ G).map (LinearMap.snd K K (σ → K))

def wittMvpolyDef_26 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    WittMvpolyPolyStruct38 p k ξ G →ₗ[K] WittMvpolyPolyStruct4 p k ξ G :=
  Submodule.mapQ _ _ (LinearMap.snd K K (σ → K)) (Submodule.le_comap_map _ _)

def matrixDef_134 (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : σ → K :=
  fun j => aeval ξ (pderiv j (core_arithmetic_le_lem_82 p k F))

def mvpolyPolyDef_778 (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K :=
  aeval ξ (core_arithmetic_le_lem_82 p k F)

structure WittMvpolyStruct4 [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    Prop where
  schemes_curves_ne_zero_lem_170 : IntermediateField.adjoin k (Set.range ξ) = ⊤
  polynomial_rings_le_lem_78 : ∀ i, mvpolyPolyDef_778 p k ξ (G i) = 0
  independent : LinearIndependent K fun i => matrixDef_134 p k ξ (G i)
  relations : ∀ b : σ → K, ∑ j, b j • KaehlerDifferential.D k K (ξ j) = 0 ↔
    b ∈ Submodule.span K (Set.range fun i => matrixDef_134 p k ξ (G i))

variable [Fintype σ]

def sumDef_612 (ξ : σ → K) (v : K × (σ → K)) : Ω[K⁄k] × (σ → Ω[K⁄k]) :=
  (KaehlerDifferential.D k K v.1 - ∑ j, (v.2 j * ξ j ^ (p - 1)) • KaehlerDifferential.D k K (ξ j),
    fun j => KaehlerDifferential.D k K (v.2 j))

end Module

end Arithmetic2.AbelianHeights
