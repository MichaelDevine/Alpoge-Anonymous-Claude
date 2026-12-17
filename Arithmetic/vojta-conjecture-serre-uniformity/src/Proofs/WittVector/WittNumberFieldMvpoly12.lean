module
public import Proofs.NumberField.NumberFieldComputableCard2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

def numberFieldLogDef_31 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

def aux_sym_1105 (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def aux_decl_541 (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def auxDef_4974 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def aux_sym_10515 (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (auxDef_4974 k k + aux_decl_541 k + aux_sym_1105 k)
def auxDef_4297 (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

theorem le_of_number_field_lem_57 (F : Type) [Field F] [NumberField F] : 1 ≤ numberFieldLogDef_31 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold numberFieldLogDef_31
  linarith

theorem aux_lt_lem_759 (k : ℕ) : 0 < aux_sym_10515 k := by
  unfold aux_sym_10515 aux_sym_1105
  positivity

theorem aux_le_lem_1841 (k : ℕ) : k ^ 2 ≤ aux_sym_10515 k := by
  unfold aux_sym_10515
  have h1 : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
  have h2 : 1 ≤ auxDef_4974 k k + aux_decl_541 k + aux_sym_1105 k := by
    have : 0 < aux_sym_1105 k := by unfold aux_sym_1105; positivity
    omega
  calc k ^ 2 ≤ (k + 1) ^ 2 * 1 := by rw [mul_one]; exact h1
    _ ≤ 32 * (k + 1) ^ 2 * (auxDef_4974 k k + aux_decl_541 k + aux_sym_1105 k) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) h2

structure NumberFieldPolyFinrankStruct2 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  rank : Module.finrank ℚ F = d
  monic : f.Monic
  poly_fld_7 : f.natDegree = d
  root : Polynomial.aeval θ f = 0
  indep : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  aux_sym_1393 : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne : Δ ≠ 0
  fld_2610 : aux_sym_17 Δ ≤ aux_sym_1105 d * numberFieldLogDef_31 F
  coeff_fld_4 : ∀ i, aux_sym_17 (f.coeff i) ≤ aux_sym_1105 d * numberFieldLogDef_31 F
  hθ : Real.log (max 1 (house (θ : F))) ≤ aux_sym_1105 d * numberFieldLogDef_31 F
  coord : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  log_fld_19 : ∀ x a, aux_sym_17 (co x a) ≤ Real.log (max 1 (house (x : F))) + aux_sym_1105 d * numberFieldLogDef_31 F

def aux_sym_5556 {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

def numberFieldMvpolyEvalDef_11 {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) : MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

def mvpolyPrimeAevalDef_3 (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k' : ℕ) (ρ' : κ → MvPolynomial ι ℤ)
    (τ' : ι → ℝ) (γ' : ℕ → ℝ) (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ null (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k' (fun i => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ' i)) τ' γ'
      (fun j _ => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z') G = 0

def wittNumberFieldMvpolyDef_15 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, aux_sym_2528 p _ _ (X (u j, i))) ^ g j) s,
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end aux_sym_5167
