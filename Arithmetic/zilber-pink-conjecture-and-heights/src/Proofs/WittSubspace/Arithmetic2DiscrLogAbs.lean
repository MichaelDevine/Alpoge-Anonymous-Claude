module
public import Proofs.CoreArithmetic.Arithmetic2Mono

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField

def discrLogAbsDef_16 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def cRel (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (cRel k k + normFormConstant k + primitiveElementConstant k)
def IsWittSubspaceLePred76 (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

theorem discr_abs_le_lem_20 (F : Type) [Field F] [NumberField F] : 1 ≤ discrLogAbsDef_16 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discrLogAbsDef_16
  linarith

theorem witt_subspace_le_lem_776 (k : ℕ) : 0 < blockSize k := by
  unfold blockSize primitiveElementConstant
  positivity

theorem witt_subspace_le_lem_208 (k : ℕ) : k ^ 2 ≤ blockSize k := by
  unfold blockSize
  have h1 : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
  have h2 : 1 ≤ cRel k k + normFormConstant k + primitiveElementConstant k := by
    have : 0 < primitiveElementConstant k := by unfold primitiveElementConstant; positivity
    omega
  calc k ^ 2 ≤ (k + 1) ^ 2 * 1 := by rw [mul_one]; exact h1
    _ ≤ 32 * (k + 1) ^ 2 * (cRel k k + normFormConstant k + primitiveElementConstant k) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) h2

structure PolyStruct14 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  rank : Module.finrank ℚ F = d
  monic : f.Monic
  nat_deg_fld : f.natDegree = d
  root : Polynomial.aeval θ f = 0
  indep : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  artin_galois_eq_lem_1140 : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne : Δ ≠ 0
  prop_fld_2086 : artinGaloisDef Δ ≤ primitiveElementConstant d * discrLogAbsDef_16 F
  prop_fld_1834 : ∀ i, artinGaloisDef (f.coeff i) ≤ primitiveElementConstant d * discrLogAbsDef_16 F
  hθ : Real.log (max 1 (house (θ : F))) ≤ primitiveElementConstant d * discrLogAbsDef_16 F
  coord : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  prop_fld_682 : ∀ x a, artinGaloisDef (co x a) ≤ Real.log (max 1 (house (x : F))) + primitiveElementConstant d * discrLogAbsDef_16 F

def IsMvpolyPolySuppLePred16 {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

def mvpolyPolyMvpolyDef_436 {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) : MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

def IsMvpolyPolyPropPred36 (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k' : ℕ) (ρ' : κ → MvPolynomial ι ℤ)
    (τ' : ι → ℝ) (γ' : ℕ → ℝ) (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ null (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k' (fun i => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ' i)) τ' γ'
      (fun j _ => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z') G = 0

def IsWittMvpolyPropPred8 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (σ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ _ (X (u j, i))) ^ g j) s,
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end Arithmetic2
