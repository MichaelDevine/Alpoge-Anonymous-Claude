module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height IsDedekindDomain Real Module MvPolynomial

variable {F : Type} [Field F]

def aux_decl_39 (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0

def auxDef_7984 (a b c u : Fin 2 → F) : F := aux_decl_39 a u * aux_decl_39 b c / (aux_decl_39 a b * aux_decl_39 u c)

def auxDef_10038 {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → aux_decl_39 (x i) (x j) ≠ 0

def auxDef_4335 {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F :=
  auxDef_7984 (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))

def prodDef_24 {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, aux_decl_39 (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure AuxNs2124 (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

namespace AuxNs2124

variable {δ : ℕ} (f : AuxNs2124 F δ)

def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)

def auxDef_7416 (x : Fin 2 → F) : Prop :=
  x ≠ 0 ∧ ∃ i j, i < j ∧ aux_decl_39 (f.lift^[i] x) (f.lift^[j] x) = 0

def auxDef_2468 (B : ℕ) : Prop :=
  {P : Projectivization F (Fin 2 → F) | f.auxDef_7416 P.rep}.encard ≤ B

def AuxNs39 (g : AuxNs2124 F δ) (M : GL (Fin 2) F) : Prop :=
  ∀ x, g.lift ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift x)

def AuxNs3507 : Prop := f.auxDef_7416 ![0, 1] ∧ f.auxDef_7416 ![1, 1] ∧ f.auxDef_7416 ![1, 0]

variable [NumberField F]

def size : ℝ :=
  logHeight (fun p : Fin 2 × Fin (δ + 1) =>
    (f.form p.1).coeff (Finsupp.single 0 (p.2 : ℕ) + Finsupp.single 1 (δ - p.2))) + finrank ℚ F

def AuxNs285 : Prop :=
  f.AuxNs3507 ∧ (∀ g M, f.AuxNs39 g M → g.AuxNs3507 → f.size ≤ g.size) ∧
    IntermediateField.adjoin ℚ {t : F | f.auxDef_7416 ![t, 1]} = ⊤

end AuxNs2124

def choice {δ k : ℕ} (f : AuxNs2124 F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i

def mvpolyDef_47 {k : ℕ} (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

variable [NumberField F] {k : ℕ}

def idealLogSumDef_2 (x : Fin k → Fin 2 → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ q, v.valuation F (auxDef_4335 x q) ≠ 1),
    log (Ideal.absNorm v.asIdeal)

def sumDef_78 (x : Fin k → Fin 2 → F) : ℝ := ∑ q : Fin 4 ↪ Fin k, logHeight₁ (auxDef_4335 x q)

def numberFieldFinrankDef_53 : Prop :=
  ∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : AuxNs2124 F δ, f.auxDef_2468 B

end aux_sym_5167.AuxNs1607
