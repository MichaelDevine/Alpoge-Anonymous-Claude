import Proofs.NumberField.NumberFieldMvpolyFinrank138

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_349 IsDedekindDomain
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

section Target
variable {F : Type} [Field F] [NumberField F]

def auxDef_426 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (a b : R) : R := eval ![a, b] G

def mvpolyFinrankIdealDef_2 (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.intValuation (auxDef_426 G a b) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F

end Target

abbrev AuxNs4792 (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

namespace AuxNs4792
variable {r : ℕ}
abbrev aux_sym_1845 : AuxNs4792 r := .inl 0
abbrev aux_decl_84 : AuxNs4792 r := .inl 1
abbrev beta : AuxNs4792 r := .inl 2
abbrev aux_sym_216 : AuxNs4792 r := .inl 3
abbrev aux_sym_1180 : AuxNs4792 r := .inl 7
abbrev aux_sym_2686 : AuxNs4792 r := .inl 8
end AuxNs4792

def auxDef_79 (s l m : ℕ) : ℕ := 2 * aux_sym_4230 m * (l + s)
def auxDef_11499 (s l m : ℕ) : ℕ := aux_sym_4230 m * (l - (2 * s + 1))
def auxDef_7454 (r s l m : ℕ) : ℕ := aux_sym_4230 m * ((r - 1) * l - (s + 1) * r)
def auxDef_12073 (s l m : ℕ) : ℕ := (m + 1) * auxDef_79 s l m
def auxDef_2895 (q m : ℕ) : ℕ := 4 * q * (m + 1)
def auxDef_10147 (q s l m : ℕ) : ℕ := auxDef_2895 q m * auxDef_11499 s l m
def auxDef_9390 (q s l m κ : ℕ) : ℕ := auxDef_10147 q s l m + κ + 1
def auxDef_4798 (d q s l m κ : ℕ) : ℕ → ℕ
  | 0 => auxDef_11499 s l m
  | j + 1 => (8 * d) ^ (j + 1) * auxDef_9390 q s l m κ
def auxDef_3049 (q r : ℕ) (τ : AuxNs4792 r → ℝ) : ℝ :=
  max (τ AuxNs4792.aux_sym_1845) (max (τ AuxNs4792.aux_decl_84) ((r * τ AuxNs4792.beta + τ AuxNs4792.aux_sym_216) / q))
def auxDef_13068 (d q r s l m κ : ℕ) (τ : AuxNs4792 r → ℝ) : ℕ → ℝ
  | 0 => d * ((auxDef_10147 q s l m + auxDef_79 s l m) * auxDef_3049 q r τ - auxDef_7454 r s l m * τ AuxNs4792.beta)
  | j + 1 => (d * (auxDef_10147 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1),
               (auxDef_4798 d q s l m κ (i + 1) : ℝ)) *
      auxDef_3049 q r τ
def aux_decl_644 (d q r s l m κ : ℕ) : ℕ :=
  100 * d * q * r ^ 4 * (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 d q s l m κ (d + 1))

section AuxNs5881
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def auxDef_10120 (θ : WittVector p K) (e : ℕ) : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_2553 3 (m + 1))) :=
  ![aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 0,
    WittVector.map (C : K →+* AuxStruct4 K (auxDef_2553 3 (m + 1))) θ * aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 0 +
      aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1 ^ e * aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2]

def wittSubmoduleComapDef (θ : WittVector p K) (e : ℕ) (g : ℝ) : Submodule K (AuxStruct4 K (auxDef_2553 2 (m + 1))) :=
  ⨅ I : aux_sym_87 (auxDef_2553 2 (m + 1)), (submoduleDef_121 p K m (g - (e + m + 1) * aux_sym_377 p 1 I)).comap
    ((ev K _ (auxDef_10120 p K m θ e)).toLinearMap ∘ₗ D p K I)

def wittSubmoduleIInfDef {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) :
    Submodule K (AuxStruct4 K (auxDef_2553 2 (m + 1))) :=
  submoduleDef_45 p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r),
        wittSubmoduleComapDef p K m (θ v) e (T * ((e - 1) * l - s * e))

def wittSubmoduleDef_3 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) :
    Submodule K (AuxStruct4 K (auxDef_2553 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ wittSubmoduleIInfDef p K m θ r l T s, ∃ A ∈ submoduleDef_45 p _ K 1 δ, x = P * A}

end AuxNs5881

def wittMvpolyPrimeDef_10 (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p]
      (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      aux_sym_2528 p _ K h ∈ wittSubmoduleDef_3 p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ

def auxDef_4770 (q s : ℕ) (aux_sym_2417 kf : ℕ → ℕ) : Prop := ∀ l, wittMvpolyPrimeDef_10 q s l (aux_sym_2417 l) (kf l)

end aux_sym_5167.AuxNs477
