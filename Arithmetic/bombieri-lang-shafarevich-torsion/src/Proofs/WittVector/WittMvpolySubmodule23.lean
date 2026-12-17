module
public import Mathlib
public import Foundations.WittVector.WittMvpolyPolyEq3

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

def aux_sym_384 {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}

instance {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : DecidableEq (aux_sym_384 dep) := Subtype.instDecidableEq

theorem aux_lem_2179 {ι : Type} [Finite ι] (dep : ι → ℕ) : Finite (aux_sym_384 dep) :=
  Finite.of_injective (fun v : aux_sym_384 dep => (⟨v.1.1, ⟨v.1.2, v.2⟩⟩ : Σ l, Fin (dep l))) fun v w h => by
    obtain ⟨⟨l, j⟩, aux_sym_6589⟩ := v
    obtain ⟨⟨l', j'⟩, hw⟩ := w
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : j = j' := by simpa using h
    subst this; rfl

instance {ι : Type} [Finite ι] (dep : ι → ℕ) : Fintype (aux_sym_384 dep) := @Fintype.ofFinite _ (aux_lem_2179 dep)

abbrev AuxStruct4 (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (aux_sym_384 dep) K

abbrev aux_sym_87 {ι : Type} (dep : ι → ℕ) : Type := aux_sym_384 dep →₀ ℕ

abbrev aux_sym_3628 (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def aux_sym_3308 (v : aux_sym_384 dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1

def aux_sym_377 (ω : ι → ℝ) (a : aux_sym_87 dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * aux_sym_3308 p v) a

def aux_sym_8248 [DecidableEq ι] (a : aux_sym_87 dep) (l : ι) : ℕ := Finsupp.weight (fun v : aux_sym_384 dep => if v.1.1 = l then p ^ v.1.2 else 0) a

section h_step_38003
variable (K : Type) [CommRing K] (dep)

def submoduleDef_45 (ω : ι → ℝ) (γ : ℝ) : Submodule K (AuxStruct4 K dep) := restrictSupport K {a | aux_sym_377 p ω a ≤ γ}
def submoduleDef_41 (ω : ι → ℝ) (γ : ℝ) : Submodule K (AuxStruct4 K dep) := restrictSupport K {a | aux_sym_377 p ω a < γ}
def submoduleDef_52 (ω : ι → ℝ) (γ : ℝ) : Submodule K (AuxStruct4 K dep) := restrictSupport K {a | γ ≤ aux_sym_377 p ω a}
def submoduleDef_80 (ω : ι → ℝ) (γ : ℝ) : Submodule K (AuxStruct4 K dep) := restrictSupport K {a | γ < aux_sym_377 p ω a}
def submoduleDef_85 (ω : ι → ℝ) (γ : ℝ) : Submodule K (AuxStruct4 K dep) := restrictSupport K {a | aux_sym_377 p ω a = γ}

abbrev aux_sym_8139 (T : ℝ) : Submodule K (AuxStruct4 K dep) := submoduleDef_41 p dep K 1 T

abbrev aux_sym_5392 (T : ℝ) : Type := Module.Dual K (aux_sym_8139 p dep K T)

def aux_decl_558 (T : ℝ) (N : Submodule K (AuxStruct4 K dep)) : Submodule K (aux_sym_5392 p dep K T) :=
  (N.comap (aux_sym_8139 p dep K T).subtype).dualAnnihilator
end h_step_38003

variable [Fact p.Prime]

section maps
variable {p} (K : Type) [CommRing K]

def ev (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : aux_sym_3628 p ι S) : AuxStruct4 K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2

def aux_sym_3628.map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : aux_sym_3628 p ι S) : aux_sym_3628 p ι S' :=
  fun l => WittVector.map f (z l)

variable (p dep) in
def aux_sym_3790 : aux_sym_3628 p ι (AuxStruct4 K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : aux_sym_384 dep) else 0

variable (p dep) in
def aux_sym_1175 : AuxStruct4 K dep →ₐ[K] AuxStruct4 (AuxStruct4 K dep) dep :=
  ev K dep (aux_sym_3628.map (C : AuxStruct4 K dep →+* AuxStruct4 (AuxStruct4 K dep) dep) (aux_sym_3790 p dep K) + aux_sym_3790 p dep (AuxStruct4 K dep))

variable (p) in
def D (I : aux_sym_87 dep) : Module.End K (AuxStruct4 K dep) :=
  ((lcoeff (AuxStruct4 K dep) I).restrictScalars K).comp (aux_sym_1175 p dep K).toLinearMap

variable (dep) in
def aux_sym_79 (y : aux_sym_3628 p ι K) : AuxStruct4 K dep →ₐ[K] AuxStruct4 K dep :=
  ev K dep (aux_sym_3628.map (C : K →+* AuxStruct4 K dep) y + aux_sym_3790 p dep K)

variable (dep) in
def submoduleComapDef (y : aux_sym_3628 p ι K) (ω : ι → ℝ) (θ : ℝ) : Submodule K (AuxStruct4 K dep) :=
  (submoduleDef_80 p dep K ω θ).comap (aux_sym_79 dep K y).toLinearMap

variable (p) in
def wittDef_21 (y : ι → ℤ) : aux_sym_3628 p ι K := fun l => (y l : WittVector p K)

def aux_sym_3628.aux_decl_111 {S : Type} [CommRing S] (i : ι → ℕ) (z : aux_sym_3628 p ι S) : aux_sym_3628 p ι S :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (z l)
end maps

def aux_sym_5845 [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0

def auxDef_13604 (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n

def aux_sym_6265 {n : ℕ} (v : Fin 6 × Fin n) : aux_sym_384 (auxDef_13604 n) :=
  ⟨(v.1.castSucc, v.2), by
    have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
    simp [auxDef_13604, this]⟩

def aux_sym_4387 (n : ℕ) : aux_sym_384 (auxDef_13604 n) := ⟨(6, 0), by simp [auxDef_13604]⟩

end aux_sym_4249.AuxNs4096.aux_sym_9450
