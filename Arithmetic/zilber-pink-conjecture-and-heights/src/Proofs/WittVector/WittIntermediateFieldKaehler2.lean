module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.WittVector.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

section Field

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def intermediateFieldDef_77 {ι : Type} (x : ι → K) : Prop :=
  IsTranscendenceBasis k x ∧ Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) K


def sumProdDef_17 {R : Type} [CommRing R] (p : ℕ) {g : ℕ} (x : Fin g → R)
    (c : (Fin g → Fin p) → R) : R :=
  ∑ a, c a ^ p * ∏ j, x j ^ (a j : ℕ)

variable (p : ℕ) (K)

structure KaehlerStruct (C : Ω[K⁄k] →+ Ω[K⁄k]) : Prop where
  aux_sym_4344 : ∀ (f : K) (ω : Ω[K⁄k]), C (f ^ p • ω) = f • C ω
  map_exact : ∀ f : K, C (KaehlerDifferential.D k K f) = 0
  fld_1153 : ∀ f : K,
    C (f ^ (p - 1) • KaehlerDifferential.D k K f) = KaehlerDifferential.D k K f

end Field

section AuxNs1114

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (σ : Type)

def wittMvpolyDef_6 (j : σ) : WittVector p (MvPolynomial (σ × Fin 2) k) :=
  WittVector.mk p fun n => if n = 0 then X (j, 0) else if n = 1 then X (j, 1) else 0

variable {σ}

def wittMvpolyRingHomDef_6 (F : MvPolynomial σ (WittVector p k)) (n : ℕ) : MvPolynomial (σ × Fin 2) k :=
  (eval₂ (WittVector.map (C : k →+* MvPolynomial (σ × Fin 2) k)) (wittMvpolyDef_6 p k σ) F).coeff n

def mvpolyDef_234 (j : σ) (P : MvPolynomial (σ × Fin 2) k) : MvPolynomial (σ × Fin 2) k :=
  pderiv (j, 0) P - X (j, 0) ^ (p - 1) * pderiv (j, 1) P

def aux_decl_236 (P : MvPolynomial σ k) : MvPolynomial (σ × Fin 2) k :=
  rename (fun j => (j, (0 : Fin 2))) P

def aux_decl_260 (F : MvPolynomial σ (WittVector p k)) : MvPolynomial σ k :=
  map (WittVector.constantCoeff : WittVector p k →+* k) F

end AuxNs1114


section Module

variable (p : ℕ) [Fact p.Prime] (k : Type) {K σ κ : Type} [Field k] [Field K] [Algebra k K]

def auxDef_747 (ξ : σ → K) : σ × Fin 2 → K := fun v => if v.2 = 0 then ξ v.1 else 0

def wittMvpolyDef_2 (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K × (σ → K) :=
  (aeval (auxDef_747 ξ) (wittMvpolyRingHomDef_6 p k F 1),
    fun j => aeval (auxDef_747 ξ) (pderiv (j, 1) (wittMvpolyRingHomDef_6 p k F 1)))

def wittMvpolySubmoduleDef_21 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    Submodule K (K × (σ → K)) :=
  Submodule.span K (Set.range fun i => wittMvpolyDef_2 p k ξ (G i))

abbrev wittMvpolyDef_12 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) : Type :=
  (K × (σ → K)) ⧸ wittMvpolySubmoduleDef_21 p k ξ G

def wittMvpolyLinearMapDef_4 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    K →ₗ[K] wittMvpolyDef_12 p k ξ G :=
  (wittMvpolySubmoduleDef_21 p k ξ G).mkQ ∘ₗ LinearMap.inl K K (σ → K)

def aux_decl_988 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k))
    (F : MvPolynomial σ (WittVector p k)) : wittMvpolyDef_12 p k ξ G :=
  Submodule.Quotient.mk (wittMvpolyDef_2 p k ξ F)

abbrev wittMvpolyLinearMapDef_2 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) : Type :=
  (σ → K) ⧸ (wittMvpolySubmoduleDef_21 p k ξ G).map (LinearMap.snd K K (σ → K))

def wittMvpolySubmoduleDef_16 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    wittMvpolyDef_12 p k ξ G →ₗ[K] wittMvpolyLinearMapDef_2 p k ξ G :=
  Submodule.mapQ _ _ (LinearMap.snd K K (σ → K)) (Submodule.le_comap_map _ _)

def auxDef_1714 (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : σ → K :=
  fun j => aeval ξ (pderiv j (aux_decl_260 p k F))

def auxDef_7241 (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K :=
  aeval ξ (aux_decl_260 p k F)

structure WittIntermediateFieldKaehlerStruct [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    Prop where
  aux_sym_9916 : IntermediateField.adjoin k (Set.range ξ) = ⊤
  aux_sym_597 : ∀ i, auxDef_7241 p k ξ (G i) = 0
  independent : LinearIndependent K fun i => auxDef_1714 p k ξ (G i)
  relations : ∀ b : σ → K, ∑ j, b j • KaehlerDifferential.D k K (ξ j) = 0 ↔
    b ∈ Submodule.span K (Set.range fun i => auxDef_1714 p k ξ (G i))

variable [Fintype σ]

def kaehlerSumDef_2 (ξ : σ → K) (v : K × (σ → K)) : Ω[K⁄k] × (σ → Ω[K⁄k]) :=
  (KaehlerDifferential.D k K v.1 - ∑ j, (v.2 j * ξ j ^ (p - 1)) • KaehlerDifferential.D k K (ξ j),
    fun j => KaehlerDifferential.D k K (v.2 j))

end Module

end aux_sym_5167.aux_sym_6953
