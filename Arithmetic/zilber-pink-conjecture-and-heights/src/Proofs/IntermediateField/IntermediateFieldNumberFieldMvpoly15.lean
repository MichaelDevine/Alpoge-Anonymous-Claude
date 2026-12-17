import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.K
open MvPolynomial Matrix Filter

def aux_sym_7508 (K : Type) [Field K] (P : ∀ (α β : Type) [AuxNs165 K α] [AuxNs165 K β], ℕ → Prop) : Prop :=
  ∀ (α β : Type) [AuxNs165 K α] [AuxNs165 K β] (R : ℕ), aux_sym_6058 R → aux_decl_368 K α ≤ R → aux_decl_368 K β ≤ R → P α β R

def ringHomComplexNormDef : Prop := ∀ R (z : ℂ), aux_sym_1701 R z → ‖z‖ ≤ R + 1 ∧ (z ≠ 0 → 1 ≤ (R + 1) * ‖z‖) ∧ aux_sym_1701 R z⁻¹ ∧ (∀ σ : ℂ ≃+* ℂ, aux_sym_1701 R (σ z)) ∧
  IsIntegral ℤ (R.factorial * z) ∧ (Ab R fun _ V => z ∈ V) ∧ ∀ q : ℚ, z = q → q.den ≤ R ∧ |q.num| ≤ R
def complexDef_149 : Prop := (aux_sym_7508 ℂ fun α β _ _ R => ∀ (a : α) (b : β), auxDef_6426 ℂ R a → aux_sym_9152 ℂ R a b → auxDef_6426 ℂ (A 1 R) b) ∧
  (aux_sym_7508 ℝ fun α β _ _ R => ∀ (a : α) (b : β), auxDef_6426 ℝ R a → aux_sym_9152 ℝ R a b → auxDef_6426 ℝ (A 1 R) b) ∧
  ∀ R (z : ℂ), aux_sym_6058 R → (aux_sym_1701 R z → auxDef_6426 ℝ (A 1 R) z) ∧ (auxDef_6426 ℝ R z → aux_sym_1701 (A 1 R) z)
def auxDef_9620 : Prop := ∀ R (S : Set ℂ), aux_sym_6058 R → (∀ z ∈ S, aux_sym_1701 R z) → S.Finite ∧ S.ncard ≤ A 1 R ∧ ∃ ζ, aux_sym_1701 (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧
  IntermediateField.adjoin ℚ {ζ} = IntermediateField.adjoin ℚ S ∧
  (∀ z ∈ S, ∃ q : Polynomial ℚ, q.natDegree ≤ A 1 R ∧ (∀ i, aux_sym_1701 (A 1 R) (q.coeff i)) ∧ Polynomial.aeval ζ q = z) ∧
  ∀ [NumberField (IntermediateField.adjoin ℚ S)], Module.finrank ℚ (IntermediateField.adjoin ℚ S) ≤ A 1 R ∧
    |NumberField.discr (IntermediateField.adjoin ℚ S)| ≤ A 1 R
def finrankDef_7 : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) k η, aux_sym_6058 R → Fintype.card σ ≤ R →
  Fintype.card τ ≤ R → aux_sym_4240 k η x → aux_sym_9152 ℂ R x z → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ A 1 R * Module.finrank ℚ k ∧
    aux_sym_4240 k' (A 1 R * (η + 1)) z
def auxDef_961 : Prop := ∀ (σ : Type) [Fintype σ] R (𝓛 : Set (σ → ℂ)), aux_sym_6058 R → Fintype.card σ ≤ R → (∀ l ∈ 𝓛, auxDef_6426 ℂ R l) →
  let U := {x : σ → ℚ | ∀ l ∈ 𝓛, l ⬝ᵥ (fun i => (x i : ℂ)) = 0}
  let S := {x ∈ U | ∀ i, (x i).den = 1 ∧ |x i| ≤ A 1 R}
  (∀ x ∈ U, (∀ i, (x i).den = 1) → x ∈ AddSubgroup.closure S) ∧ ∀ P : MvPolynomial σ ℂ, P.totalDegree ≤ R →
    (∃ x ∈ U, eval (fun i => (x i : ℂ)) P ≠ 0) → ∃ x ∈ S, eval (fun i => (x i : ℂ)) P ≠ 0

def aux_sym_1728 {K : Type} [Field K] (T : aux_sym_4578 K) : Prop := aux_sym_7508 K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (A 1 R) w a w' a' →
  ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
def auxDef_12621 : Prop := aux_sym_1728 auxDef_12410
def auxDef_5810 : Prop := aux_sym_1728 auxDef_4665
def auxDef_8317 : Prop := aux_sym_1728 complexDef_579
def auxDef_4762 (K : Type) [Field K] : Prop := aux_sym_7508 K fun α β _ _ R => aux_sym_7951 K R (id : α → α) ∧ aux_sym_7951 K R (Prod.fst : α × β → α) ∧
  aux_sym_7951 K R (Prod.snd : α × β → β) ∧ (∀ b : β, auxDef_6426 K R b → aux_sym_7951 K R fun _ : α => b) ∧
  (∀ (γ : Type) [AuxNs165 K γ] (f : α → β) (g : β → γ), aux_sym_7951 K R f → aux_sym_7951 K R g → aux_sym_7951 K (A 1 R) (g ∘ f)) ∧
  (∀ (ι : Type) (s : Finset ι) (f : ι → α → K), s.card ≤ R → (∀ i ∈ s, aux_sym_7951 K R (f i)) →
    aux_sym_7951 K (A 1 R) (fun a => ∑ i ∈ s, f i a) ∧ aux_sym_7951 K (A 1 R) fun a => ∏ i ∈ s, f i a) ∧
  ∀ (T : aux_sym_4578 K) (f : α → β) S, aux_sym_7951 K R f → auxDef_1846 T R S → auxDef_1846 T (A 1 R) fun w a => S w (f a)
def AuxNs3713 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop), aux_sym_6058 R → Fintype.card σ ≤ R → aux_sym_7604 R S →
  aux_sym_6662 (A 1 R) S ∧ (aux_sym_5796 (A 1 R) fun _ => S) ∧ ∀ τ : ℂ ≃+* ℂ, (∀ z, aux_sym_1701 R z → τ z = z) → ∀ x, S x → S (τ ∘ x)
def auxDef_6781 {K : Type} [Field K] (T : aux_sym_4578 K) : Prop := aux_sym_7508 K fun α β _ _ R => ∀ S : T.W → α × β → Prop, auxDef_1846 T R S → ∀ w a b, S w (a, b) →
  (∃ b', S w (a, b') ∧ aux_sym_9152 K (A 2 R) a b') ∧ ({b' | S w (a, b')}.Countable → aux_sym_9152 K (A 2 R) a b ∧ {b' | S w (a, b')}.ncard ≤ A 2 R)
def auxDef_5996 : Prop := auxDef_6781 auxDef_12410
def auxDef_7849 : Prop := auxDef_6781 auxDef_4665
def auxDef_8298 : Prop := ∀ R, aux_sym_6058 R → (∀ S : ℝ → Prop, aux_sym_6662 R S → (∃ᶠ u in atTop, S u) → ∀ u ≥ (A 1 R : ℝ), S u) ∧
  ∀ S : ℝ × ℝ → Prop, aux_sym_6662 R S → ∀ t ≥ (A 1 R : ℝ), (∃ᶠ u in atTop, S (t, u)) → ∀ u ≥ t ^ A 1 R, S (t, u)
def auxDef_13882 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℝ) → Prop), aux_sym_6058 R → Fintype.card σ ≤ R → aux_sym_6662 R S →
  (interior {x | S x}).Nonempty → ∃ q : σ → ℚ, (∀ i, aux_sym_1701 (A 5 R) (q i)) ∧
    ∀ x, dist x (fun i => (q i : ℝ)) ≤ 1 / A 5 R → S x
def aux_sym_9435 : Prop := ∀ R (S : ValuationSubring ℂ → Unit → Prop), aux_sym_6058 R → aux_sym_5796 R S →
  (∀ b, ∃ p : ℕ, p.Prime ∧ b < p ∧ ∃ V : ValuationSubring ℂ, V.valuation p < 1 ∧ S V ()) → Ab R fun _ V => S V ()
def aux_sym_5670 : Prop := ∀ R (S : ValuationSubring ℂ → ℂ × ℂ → Prop) (V : ValuationSubring ℂ) (c : ℕ), aux_sym_6058 R → aux_sym_5796 R S →
  (∀ x y u u', V.valuation u = 1 → V.valuation u' = 1 → S V (x, y) → S V (u * x, u' * y)) →
  (∀ x ∈ V, ∀ y, S V (x, y) → (c.factorial * x) ^ c * y ∈ V) →
  ∀ x ∈ V, ∀ y, S V (x, y) → ((A 1 R).factorial * x) ^ A 1 R * y ∈ V
def submoduleComplexCardDef : Prop := ∀ (σ : Type) [Fintype σ] R (U : Submodule ℂ (σ → ℂ)), aux_sym_6058 R → Fintype.card σ ≤ R → aux_sym_7604 R (· ∈ U) →
  U = Submodule.span ℂ {x ∈ U | auxDef_6426 ℂ (A 5 R) x}

def mvpolyMatrixSubmoduleDef_3 : Prop := ∀ (k σ μ ν : Type) [Field k] [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ k)), aux_sym_6058 R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, (M i j).totalDegree ≤ R) →
  (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {y | M *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ A 1 R}) ∧
  ∀ x d, (∀ i, ((M *ᵥ x) i).totalDegree ≤ d) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ A 1 R * (d + 1)
def complexDef_177 : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ ℂ)), aux_sym_6058 R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, AuxNs30 R (M i j)) → Ab (A 3 R) fun _ V => ∀ x,
    (∀ i m, ((M *ᵥ x) i).coeff m ∈ V) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j m, (y j).coeff m ∈ V
def auxDef_9569 : Prop := ∀ (α σ : Type) [AuxNs165 ℂ α] [Fintype σ] R (S : α × (σ → ℂ) → Prop) a, aux_sym_6058 R → aux_decl_368 ℂ α ≤ R → Fintype.card σ ≤ R →
  aux_sym_7604 R S → let I := vanishingIdeal ℂ {x | S (a, x)}
  I.minimalPrimes.ncard ≤ A 4 R ∧ ∀ q ∈ insert I I.minimalPrimes, q = Ideal.span {f ∈ q | f.totalDegree ≤ A 4 R} ∧
    (auxDef_6426 ℂ R a → q = Ideal.span {f ∈ q | AuxNs30 (A 9 R) f})
def auxDef_12942 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [Algebra (MvPolynomial σ ℂ) L] R (η : L)
  (q : Polynomial (MvPolynomial σ ℂ)), aux_sym_6058 R → Fintype.card σ ≤ R → Function.Injective (algebraMap (MvPolynomial σ ℂ) L) →
  q.Monic → Irreducible q → q.natDegree ≤ R → (∀ i, (q.coeff i).totalDegree ≤ R) → Polynomial.aeval η q = 0 →
  let N := {g : Fin q.natDegree → MvPolynomial σ ℂ |
    IsIntegral (MvPolynomial σ ℂ) ((∑ i, g i • η ^ (i : ℕ)) / Polynomial.aeval η q.derivative)}
  ∀ g ∈ N, g ∈ Submodule.span (MvPolynomial σ ℂ) {g' ∈ N | ∀ i, (g' i).totalDegree ≤ A 9 R}

end aux_sym_4729.K
