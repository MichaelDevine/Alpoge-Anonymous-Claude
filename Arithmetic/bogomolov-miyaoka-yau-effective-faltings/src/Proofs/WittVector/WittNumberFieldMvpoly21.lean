module
public import Proofs.NumberField.NumberFieldMvpolyFinrank62

@[expose] public section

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

def numberFieldMvpolyFinrankDef_88 (d q : ℕ) (δ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, (∀ i, aux_sym_2211 (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → auxDef_426 G a b ≠ 0 →
      A * (aux_sym_7133 F + B) ≤ aux_sym_4157.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * aux_sym_4157.ht ((a : F) / b) ≤ mvpolyFinrankIdealDef_2 q G a b

abbrev AuxNs4792 (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

namespace AuxNs4792
variable {r : ℕ}
abbrev aux_sym_1845 : AuxNs4792 r := .inl 0
abbrev aux_decl_84 : AuxNs4792 r := .inl 1
abbrev beta : AuxNs4792 r := .inl 2
abbrev aux_sym_216 : AuxNs4792 r := .inl 3
abbrev zeta : AuxNs4792 r := .inl 4
abbrev aux_sym_5108 : AuxNs4792 r := .inl 5
abbrev lead : AuxNs4792 r := .inl 6
abbrev aux_sym_1180 : AuxNs4792 r := .inl 7
abbrev aux_sym_2686 : AuxNs4792 r := .inl 8
abbrev aux_decl_365 (j : Fin (r ^ 2 + 1)) : AuxNs4792 r := .inr j
end AuxNs4792

section Relations
variable (R : Type) [CommRing R] (r : ℕ)

def aux_sym_530 (G : MvPolynomial (Fin 2) R) : MvPolynomial (AuxNs4792 r) R := aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] G

def mvpolyProdDef_17 : MvPolynomial (AuxNs4792 r) R := ∏ j, X (AuxNs4792.aux_decl_365 j) ^ ex r j

def mvpolyProdDef_8 : MvPolynomial (AuxNs4792 r) R := ∏ j, X (AuxNs4792.aux_decl_365 j) ^ (ex r j - 1)

def aux_sym_282 (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) : Fin 5 → MvPolynomial (AuxNs4792 r) R :=
  ![C s₀ ^ r * aux_sym_530 R r G - X AuxNs4792.beta ^ r * X AuxNs4792.aux_sym_216,
    C n₀ * aux_sym_530 R r G - mvpolyProdDef_17 R r * X AuxNs4792.aux_sym_5108,
    X AuxNs4792.zeta * X AuxNs4792.beta - C s₀,
    X AuxNs4792.lead - X AuxNs4792.aux_sym_1845 ^ K' * mvpolyProdDef_8 R r,
    X AuxNs4792.aux_sym_1180 * X AuxNs4792.aux_sym_1845 + X AuxNs4792.aux_sym_2686 * X AuxNs4792.aux_decl_84 - C M]

end Relations

def aux_sym_195 (r : ℕ) : ℕ → AuxNs4792 r
  | 0 => AuxNs4792.lead
  | _ + 1 => AuxNs4792.aux_sym_1845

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
  | j + 1 => (d * (auxDef_10147 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), (auxDef_4798 d q s l m κ (i + 1) : ℝ)) *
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

def wittSubmoduleIInfDef {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) : Submodule K (AuxStruct4 K (auxDef_2553 2 (m + 1))) :=
  submoduleDef_45 p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), wittSubmoduleComapDef p K m (θ v) e (T * ((e - 1) * l - s * e))

def wittSubmoduleDef_3 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) : Submodule K (AuxStruct4 K (auxDef_2553 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ wittSubmoduleIInfDef p K m θ r l T s, ∃ A ∈ submoduleDef_45 p _ K 1 δ, x = P * A}

end AuxNs5881

def wittMvpolyPrimeDef_10 (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      aux_sym_2528 p _ K h ∈ wittSubmoduleDef_3 p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ

def auxDef_4770 (q s : ℕ) (aux_sym_2417 kf : ℕ → ℕ) : Prop := ∀ l, wittMvpolyPrimeDef_10 q s l (aux_sym_2417 l) (kf l)

section AuxNs5867
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

abbrev auxDef_654 : AuxNs4792 r × Fin d → ℕ := fun _ => m + 1

def wittMvpolyRingHomDef_3 (ρ : Fin d → Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) :
    aux_sym_3628 p (Fin 5 × Fin d) (AuxStruct4 K (auxDef_654 d r m)) :=
  fun x => eval₂ (WittVector.map (C : K →+* AuxStruct4 K (auxDef_654 d r m))) (fun y => aux_sym_3790 p (auxDef_654 d r m) K (y, x.2)) (ρ x.2 x.1)

def wittMvpolySubmoduleDef_25 (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) (τ : AuxNs4792 r → ℝ)
    (γ : ℕ → ℝ) (g : ℕ → ℕ) : ℕ → Submodule K (AuxStruct4 K (auxDef_654 d r m)) :=
  null (κ := Fin 5 × Fin d) (φ := Unit) p K (m + 1) k (wittMvpolyRingHomDef_3 p K d r m ρ) (fun x => τ x.1) γ
    fun j _ => (∏ i, aux_sym_2528 p (auxDef_654 d r m) K (X (aux_sym_195 r j, i))) ^ g j

end AuxNs5867

structure AuxNs3964 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q : ℕ) where
  lead : Fin d → WittVector p K
  root : Fin d → Fin q → WittVector p K
  witt_fld : Fin d → Fin 3 → WittVector p K
  aux_sym_10551 : ∀ i, IsUnit (lead i)
  coeff_fld_2 : ∀ i, Function.Injective fun v => (root i v).coeff 0
  aux_sym_6100 : ∀ i c, IsUnit (witt_fld i c)

def AuxNs3964.aux_sym_198 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d q : ℕ} (L : AuxNs3964 p K d q) (i : Fin d) :
    MvPolynomial (Fin 2) (WittVector p K) :=
  C (L.lead i) * ∏ v, (X 1 - C (L.root i v) * X 0)

def AuxNs3964.aux_decl_31 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d q : ℕ} (L : AuxNs3964 p K d q) (r K' : ℕ)
    (i : Fin d) : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K) :=
  aux_sym_282 (WittVector p K) r K' (L.aux_sym_198 i) (L.witt_fld i 0) (L.witt_fld i 1) (L.witt_fld i 2)

end aux_sym_5167.AuxNs477
