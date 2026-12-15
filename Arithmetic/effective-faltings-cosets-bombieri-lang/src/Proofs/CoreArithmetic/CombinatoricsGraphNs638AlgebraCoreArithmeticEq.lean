module

public import Proofs.ConvexMeasure.HeightsPrimeExistsPred2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs638
open CoreArithmeticNs3666 MatrixLinearNs370 Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section MatrixLinearNs1134
variable {R : Type} [CommRing R] [Fintype R] {E : σ → towerBound → R}

theorem core_arithmetic_eq_lem_11714 (hE : MatrixLinearNs1134 fun ω δ => E δ ω) (coeff_ne_zero_of_val_lem : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    MatrixLinearNs1134 fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  obtain ⟨β, rfl⟩ := hβ
  let e : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (β * x α + χ * x γ)
      invFun := fun y => update y α (↑β⁻¹ * (y α - χ * y γ))
      left_inv := fun x => by simp [update_of_ne coeff_ne_zero_of_val_lem.symm]
      right_inv := fun y => by simp [update_of_ne coeff_ne_zero_of_val_lem.symm] }
  convert hE.comp (convex_measure_eq_lem_4216 e) using 1
  funext ω δ
  exact apply_update (fun _ (Z : towerBound → R) => Z ω) E α _ δ

theorem prime_integral_eq_lem (hE : MatrixLinearNs1134 fun ω δ => E δ ω) (coeff_ne_zero_of_val_lem : α ≠ γ) : MatrixLinearNs1134 fun ω => (E α ω, E γ ω) :=
  hE.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨update (fun _ => x.2) α x.1, by simp [update_of_ne coeff_ne_zero_of_val_lem.symm]⟩)
end MatrixLinearNs1134

section MatrixLinearNs726
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem convex_measure_prop_lem_20 {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * zmodZmodDef_120 β = zmodZmodDef_120 χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  have cast : ((β.val * s.val : ℤ) : ZMod p) = ((χ.val : ℤ) : ZMod p) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 cast
  refine ⟨k, ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  push_cast at this
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  linear_combination this

theorem zmod_ne_lem_94 (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (zmodZmodDef_120 χ).val + p * χ' := by
  refine ⟨(χ.val / p : ℕ), ?_⟩
  rw [zmodZmodDef_120, ZMod.val_natCast, one_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem prime_zmod_eq_lem_8 {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have ideal_dvd_lem_2 : ¬ (p : ℤ) ∣ t.val - s.val := fun d => h (by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 d)
  have := (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by
    rw [Nat.cast_pow]
    exact (prime.irreducible.coprime_iff_not_dvd.2 ideal_dvd_lem_2).pow_left)
  simpa using this
end MatrixLinearNs726

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {E : σ → towerBound → ZMod (p ^ n)}

def zmodZmodDef_22 (E : σ → towerBound → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) (ω : towerBound) : ZMod (p ^ n) := E α ω + s.val * E γ ω
def poly_eq_lem_2 (E : σ → towerBound → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) : σ → towerBound → ZMod (p ^ n) :=
  update E α (zmodZmodDef_22 E α γ s)
def tensorLiouvilleDef_8 (E : σ → towerBound → ZMod (p ^ n)) (α γ : σ) (s t : ZMod p) : σ → towerBound → ZMod (p ^ n) :=
  update (poly_eq_lem_2 E α γ s) γ (zmodZmodDef_22 E α γ t)

section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]

theorem zmod_ne_lem_42 (s : ZMod p) : poly_eq_lem_2 E α γ s = update E α fun ω => 1 * E α ω + s.val * E γ ω := by
  simp only [one_mul]
  rfl

theorem zmod_eq_lem_1182 (coeff_ne_zero_of_val_lem : α ≠ γ) (s t : ZMod p) : tensorLiouvilleDef_8 E α γ s t = update (poly_eq_lem_2 E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * poly_eq_lem_2 E α γ s γ ω + 1 * poly_eq_lem_2 E α γ s α ω := by
  rw [tensorLiouvilleDef_8]
  congr 1
  funext ω
  simp only [poly_eq_lem_2, zmodZmodDef_22, update_self, update_of_ne coeff_ne_zero_of_val_lem.symm]
  ring

theorem prime_abs_ne_of_zmod_lem (coeff_ne_zero_of_val_lem : α ≠ γ) (s t : ZMod p) : tensorLiouvilleDef_8 E α γ t s ∘ Equiv.swap α γ = tensorLiouvilleDef_8 E α γ s t := by
  funext δ
  rcases eq_or_ne δ α with rfl | hα
  · simp [tensorLiouvilleDef_8, poly_eq_lem_2, update_of_ne coeff_ne_zero_of_val_lem]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp [tensorLiouvilleDef_8, poly_eq_lem_2, update_of_ne coeff_ne_zero_of_val_lem]
  · simp [tensorLiouvilleDef_8, poly_eq_lem_2, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : MatrixLinearNs1134 fun ω δ => E δ ω) (coeff_ne_zero_of_val_lem : α ≠ γ)
include hE coeff_ne_zero_of_val_lem

omit [Fact p.Prime] in
theorem matrix_linear_prop_of_zmod_lem_22 (s : ZMod p) : MatrixLinearNs1134 fun ω δ => poly_eq_lem_2 E α γ s δ ω :=
  zmod_ne_lem_42 (E := E) s ▸ core_arithmetic_eq_lem_11714 hE coeff_ne_zero_of_val_lem isUnit_one _

theorem core_arithmetic_prop_lem_3102 {s t : ZMod p} (h : s ≠ t) : MatrixLinearNs1134 fun ω δ => tensorLiouvilleDef_8 E α γ s t δ ω :=
  zmod_eq_lem_1182 (E := E) coeff_ne_zero_of_val_lem s t ▸ core_arithmetic_eq_lem_11714 (matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem s) coeff_ne_zero_of_val_lem.symm (prime_zmod_eq_lem_8 h) _

variable {W : MatrixLinearNs370.primeZmodDef_40 p} {η : ℝ} {Λ : Finset ℝ} (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem convex_measure_eq_of_zmod_lem_318 {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, core_arithmetic_eq_of_matrix_lem_476 (fun j => w (α, l, j)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  obtain ⟨β, rfl⟩ := hβ
  simpa using 𝒥.wittSubspaceDef_454 E w α γ β χ 0 coeff_ne_zero_of_val_lem hE h

theorem core_arithmetic_eq_of_zmod_lem_258 {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, core_arithmetic_eq_of_matrix_lem_476 (fun j => w (α, l, j)) (m + 1) ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (poly_eq_lem_2 E α γ s) w := by
  obtain ⟨β, rfl⟩ := hβ
  rw [← 𝒥.wittSubspaceDef_454 (poly_eq_lem_2 E α γ s) w α γ β χ' 1 coeff_ne_zero_of_val_lem (matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem s) h, poly_eq_lem_2, update_idem]
  congr 2
  funext ω
  simp only [hs, zmodZmodDef_22, update_self, update_of_ne coeff_ne_zero_of_val_lem.symm, Fin.val_one, pow_one]
  ring

theorem core_arithmetic_eq_of_zmod_lem_68 (s : ZMod p) (h : ∀ l m, core_arithmetic_eq_of_matrix_lem_476 (fun j => w (α, l, j)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => w (γ, l, j)) m) :
    𝒥.comb (poly_eq_lem_2 E α γ s) w = 𝒥.comb E w := by
  rw [zmod_ne_lem_42, convex_measure_eq_of_zmod_lem_318 hE coeff_ne_zero_of_val_lem 𝒥 isUnit_one _ h]

theorem core_arithmetic_eq_of_zmod_lem_62 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, core_arithmetic_eq_of_matrix_lem_476 (fun j => w (γ, l, j)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => w (α, l, j)) m) :
    𝒥.comb (poly_eq_lem_2 E α γ s) w = 𝒥.comb (tensorLiouvilleDef_8 E α γ s t) w := by
  rw [zmod_eq_lem_1182 coeff_ne_zero_of_val_lem, convex_measure_eq_of_zmod_lem_318 (matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem s) coeff_ne_zero_of_val_lem.symm 𝒥 (prime_zmod_eq_lem_8 hst) _ h]

theorem core_arithmetic_eq_of_zmod_lem_26 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, core_arithmetic_eq_of_matrix_lem_476 (fun j => w (γ, l, j)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => w (α, l, j)) m) :
    𝒥.comb (poly_eq_lem_2 E α γ t) w = 𝒥.comb (tensorLiouvilleDef_8 E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  rw [core_arithmetic_eq_of_zmod_lem_62 hE coeff_ne_zero_of_val_lem 𝒥 hst.symm h, ← prime_abs_ne_of_zmod_lem coeff_ne_zero_of_val_lem s t]
  exact 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (core_arithmetic_prop_lem_3102 hE coeff_ne_zero_of_val_lem hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs638
