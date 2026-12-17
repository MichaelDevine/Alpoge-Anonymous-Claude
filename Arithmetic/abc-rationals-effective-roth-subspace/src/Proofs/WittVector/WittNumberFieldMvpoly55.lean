import Proofs.Measure.MeasurableMeasureIntegral5
import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.WittVector.WittNumberFieldMvpoly52
import Proofs.Submodule.FinrankSubmoduleZmod2
import Proofs.Measure.MeasureFilterNnreal5
import Proofs.NumberField.NumberFieldMvpolyFinrank128
import Proofs.NumberField.NumberFieldCard3
import Proofs.MvPolynomial.MvpolyCard4
import Proofs.MvPolynomial.MvpolySubmodulePrimeNeZero
import Proofs.Prime.CoprimeLogFinset
import Proofs.NumberField.NumberFieldFinrankIdeal23
import Proofs.Prime.Coprime

section

noncomputable section

namespace aux_sym_4781.AuxNs4956

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

def auxDef_2466 (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def auxDef_13275 (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def auxDef_4141 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def auxDef_10304 (k : ℕ) : ℕ :=
  32 * (k + 1) ^ 2 * (auxDef_4141 k k + auxDef_13275 k + auxDef_2466 k)

def auxDef_4297 (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

theorem aux_le_lem_1225 (k : ℕ) : k ^ 2 ≤ auxDef_10304 k := by
  have : 0 < auxDef_2466 k := by unfold auxDef_2466; positivity
  calc k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
    _ ≤ auxDef_10304 k := by unfold auxDef_10304; nlinarith

structure NumberFieldPolyFinrankStruct (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  finrank_eq : Module.finrank ℚ F = d
  monic : f.Monic
  natDegree_eq : f.natDegree = d
  aeval_eq_zero : Polynomial.aeval θ f = 0
  linearIndependent : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  aux_sym_7186 : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne_zero : Δ ≠ 0
  fld_2940 : aux_sym_5167.aux_sym_17 Δ ≤ auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F
  coeff_fld_3 : ∀ i, aux_sym_5167.aux_sym_17 (f.coeff i) ≤ auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F
  aux_sym_2870 : Real.log (max 1 (house (θ : F))) ≤ auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F
  aux_sym_684 : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  log_le_of_number_field_poly_lem :
    ∀ x a, aux_sym_5167.aux_sym_17 (co x a) ≤ Real.log (max 1 (house (x : F))) + auxDef_2466 d *
        aux_sym_5167.aux_sym_349.aux_sym_7133 F

def aux_sym_45 {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

def numberFieldMvpolyEvalDef_7 {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type}
    (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) :
    MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

def mvpolyPrimeAevalDef_20 (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (ρ' : κ → MvPolynomial ι ℤ) (τ' : ι → ℝ) (γ' : ℕ → ℝ)
    (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ aux_sym_5167.null (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k
      (fun i => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ' i)) τ' γ'
      (fun j _ => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z') G = 0

def wittNumberFieldMvpolyDef_9 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ aux_sym_5167.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k
      (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
        (fun l => aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q.2)) (ρ q.1))
      (fun q => τ q.1) γ (fun j _ => (∏ i, aux_sym_2528 p _ _ (X (u j, i))) ^ g j) s,
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end aux_sym_4781.AuxNs4956
