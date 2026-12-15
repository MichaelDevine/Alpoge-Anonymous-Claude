module
public import Mathlib
public import Foundations.WittJets.WittJetPolynomialsIdealEq354

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

def ConvexMeasureNs106 {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}

instance {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : DecidableEq (ConvexMeasureNs106 dep) := Subtype.instDecidableEq

theorem witt_subspace_eq_lem_206 {ι : Type} [Finite ι] (dep : ι → ℕ) : Finite (ConvexMeasureNs106 dep) :=
  Finite.of_injective (fun v : ConvexMeasureNs106 dep => (⟨v.1.1, ⟨v.1.2, v.2⟩⟩ : Σ l, Fin (dep l))) fun v w h => by
    obtain ⟨⟨l, j⟩, core_arithmetic_eq_lem_15176⟩ := v
    obtain ⟨⟨l', j'⟩, hw⟩ := w
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : j = j' := by simpa using h
    subst this; rfl

instance {ι : Type} [Finite ι] (dep : ι → ℕ) : Fintype (ConvexMeasureNs106 dep) := @Fintype.ofFinite _ (witt_subspace_eq_lem_206 dep)

abbrev CoreArithmeticNs16 (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (ConvexMeasureNs106 dep) K

abbrev CombinatoricsGraphNs4 {ι : Type} (dep : ι → ℕ) : Type := ConvexMeasureNs106 dep →₀ ℕ

abbrev ArtinGaloisNs1088 (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def val_iff_lem_160 (v : ConvexMeasureNs106 dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1

def deg_ne_lem (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * val_iff_lem_160 p v) a

def absDef_436 [DecidableEq ι] (a : CombinatoricsGraphNs4 dep) (l : ι) : ℕ := Finsupp.weight (fun v : ConvexMeasureNs106 dep => if v.1.1 = l then p ^ v.1.2 else 0) a

section h_step_hyp_43036
variable (K : Type) [CommRing K] (dep)

def IsSubmoduleAbsLePred (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoreArithmeticNs16 K dep) := restrictSupport K {a | deg_ne_lem p ω a ≤ γ}
def IsSubmoduleAbsLtPred2 (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoreArithmeticNs16 K dep) := restrictSupport K {a | deg_ne_lem p ω a < γ}
def IsSubmoduleAbsLePred4 (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoreArithmeticNs16 K dep) := restrictSupport K {a | γ ≤ deg_ne_lem p ω a}
def IsSubmoduleAbsLtPred6 (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoreArithmeticNs16 K dep) := restrictSupport K {a | γ < deg_ne_lem p ω a}
def submoduleAbsDef_16 (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoreArithmeticNs16 K dep) := restrictSupport K {a | deg_ne_lem p ω a = γ}

abbrev submoduleDef_258 (T : ℝ) : Submodule K (CoreArithmeticNs16 K dep) := IsSubmoduleAbsLtPred2 p dep K 1 T

abbrev SubmoduleStruct50 (T : ℝ) : Type := Module.Dual K (submoduleDef_258 p dep K T)

def poly_deriv_ne_zero_of_inf_place_finrank_lem (T : ℝ) (N : Submodule K (CoreArithmeticNs16 K dep)) : Submodule K (SubmoduleStruct50 p dep K T) :=
  (N.comap (submoduleDef_258 p dep K T).subtype).dualAnnihilator
end h_step_hyp_43036

variable [Fact p.Prime]

section maps
variable {p} (K : Type) [CommRing K]

def ev (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : ArtinGaloisNs1088 p ι S) : CoreArithmeticNs16 K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2

def ArtinGaloisNs1088.map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : ArtinGaloisNs1088 p ι S) : ArtinGaloisNs1088 p ι S' :=
  fun l => WittVector.map f (z l)

variable (p dep) in
def threeSiteGhzOrWittVar : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : ConvexMeasureNs106 dep) else 0

variable (p dep) in
def core_arithmetic_eq_of_prime_lem_4 : CoreArithmeticNs16 K dep →ₐ[K] CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep :=
  ev K dep (ArtinGaloisNs1088.map (C : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) (threeSiteGhzOrWittVar p dep K) + threeSiteGhzOrWittVar p dep (CoreArithmeticNs16 K dep))

variable (p) in
def D (I : CombinatoricsGraphNs4 dep) : Module.End K (CoreArithmeticNs16 K dep) :=
  ((lcoeff (CoreArithmeticNs16 K dep) I).restrictScalars K).comp (core_arithmetic_eq_of_prime_lem_4 p dep K).toLinearMap

variable (dep) in
def mvpoly_poly_eq_lem_4 (y : ArtinGaloisNs1088 p ι K) : CoreArithmeticNs16 K dep →ₐ[K] CoreArithmeticNs16 K dep :=
  ev K dep (ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K dep) y + threeSiteGhzOrWittVar p dep K)

variable (dep) in
def submoduleDef_36 (y : ArtinGaloisNs1088 p ι K) (ω : ι → ℝ) (θ : ℝ) : Submodule K (CoreArithmeticNs16 K dep) :=
  (IsSubmoduleAbsLtPred6 p dep K ω θ).comap (mvpoly_poly_eq_lem_4 dep K y).toLinearMap

variable (p) in
def wittDef_82 (y : ι → ℤ) : ArtinGaloisNs1088 p ι K := fun l => (y l : WittVector p K)

def ArtinGaloisNs1088.convexMeasureDef_12 {S : Type} [CommRing S] (i : ι → ℕ) (z : ArtinGaloisNs1088 p ι S) : ArtinGaloisNs1088 p ι S :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (z l)
end maps

def wittSubspaceDef_564 [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0

def wittSubspaceDef_1006 (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n

def wittSubspaceDef_596 {n : ℕ} (v : Fin 6 × Fin n) : ConvexMeasureNs106 (wittSubspaceDef_1006 n) :=
  ⟨(v.1.castSucc, v.2), by
    have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
    simp [wittSubspaceDef_1006, this]⟩

def wittSubspaceDef_448 (n : ℕ) : ConvexMeasureNs106 (wittSubspaceDef_1006 n) := ⟨(6, 0), by simp [wittSubspaceDef_1006]⟩

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
