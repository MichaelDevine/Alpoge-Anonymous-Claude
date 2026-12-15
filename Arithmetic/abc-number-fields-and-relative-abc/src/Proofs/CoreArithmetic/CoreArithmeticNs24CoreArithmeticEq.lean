module

public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasureNs88

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs24
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
noncomputable section

lemma core_arithmetic_eq_lem_5392 {D i u m : ℕ} {p : TensorLiouvilleNs32} {X X' A : Type} [Fintype A] {f : X → ConvexMeasureNs1494} {f' : X → A → ConvexMeasureNs1494}
    {n : X → A → Bool → ℕ} (h : ConvexMeasureNs88 D i p u m f f' n) (r : X' → X) :
    ConvexMeasureNs88 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma core_arithmetic_eq_lem_7872 {p : TensorLiouvilleNs32} {h u u' σ : ℕ} (H : p.MatrixLinearNs364 h u σ) (e : u' ≤ u) : p.MatrixLinearNs364 h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) H.2⟩

lemma card_eq_lem_586 (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun (α := A) (β := B)

def ArtinGaloisNs1000 {MatrixLinearNs2282 A : Type} [Fintype MatrixLinearNs2282] (n : A → Bool → ℕ) (σ : ℕ) (a : MatrixLinearNs2282 → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma core_arithmetic_prop_lem_3930 {MatrixLinearNs718 : Frame} {h i c u m m' σ : ℕ} {p : TensorLiouvilleNs32} {Z MatrixLinearNs948 MatrixLinearNs2282 X A₁ A₂ : Type} [Fintype Z] [Fintype MatrixLinearNs948]
    [Fintype MatrixLinearNs2282] [Fintype A₁] [Fintype A₂] {f : X → ConvexMeasureNs1494} {F₁ : X → A₁ → ConvexMeasureNs1494} {G : X × A₁ → A₂ → ConvexMeasureNs1494}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : ConvexMeasureNs88 MatrixLinearNs718.D i p u m f F₁ fun _ => n₁)
    (E₂ : ConvexMeasureNs88 MatrixLinearNs718.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : MatrixLinearNs718.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card MatrixLinearNs2282 * (m' + m + u * (p.m + 2)) + MatrixLinearNs718.s ≤ h)
    (hp : p.MatrixLinearNs364 h (card MatrixLinearNs2282 * u) σ) (ρ : Z × MatrixLinearNs948 × MatrixLinearNs948 → MatrixLinearNs2282 → X) :
    CoreArithmeticNs1732 MatrixLinearNs718 h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : MatrixLinearNs2282 → A₁, ∑ y₂ : MatrixLinearNs2282 → A₂,
      propIndicator (ArtinGaloisNs1000 n₁ σ y₁ ∧ ArtinGaloisNs1000 n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hc' : c + (card MatrixLinearNs2282 * m' + card MatrixLinearNs2282 * m) + card MatrixLinearNs2282 * u * (p.m + 2) + MatrixLinearNs718.s ≤ h := by
    rw [mul_add, mul_add, ← mul_assoc] at hc; omega
  have PolynomialRingsNs1186 : MatrixLinearNs718.Flat i (i + 1) h := hF.core_arithmetic_prop_lem_12 le_rfl (by omega) (by omega)
  have MatrixLinearNs1124 : MatrixLinearNs718.Flat (i + 1) (i + 1 + 1) h := hF.core_arithmetic_prop_lem_12 (by omega) (by omega) le_rfl
  have R₁ := (ConvexMeasureNs88.sum_prod_mem_of_mvpoly_poly_lem fun t : MatrixLinearNs2282 => core_arithmetic_eq_lem_5392 E₁ fun x => ρ x t).rw (h := h) (c := c) PolynomialRingsNs1186 (by omega) hp
  have hn : ∀ _ : Z × MatrixLinearNs948 × MatrixLinearNs948, ∑ y₁ : MatrixLinearNs2282 → A₁, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (propIndicator (ArtinGaloisNs1000 n₁ σ y₁)) ≤ 2 ^ (card MatrixLinearNs2282 * m') := fun _ => by
    refine (sum_le_card_nsmul _ _ 1 fun _ _ => convex_measure_le_lem_1518 _).trans ?_
    rw [card_univ, card_eq_lem_586, nsmul_one, mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hA _
  have R₂ := ((ConvexMeasureNs88.sum_prod_mem_of_mvpoly_poly_lem fun t : MatrixLinearNs2282 => core_arithmetic_eq_lem_5392 E₂ fun x : MatrixLinearNs2282 → X × A₁ => x t).sum_eq_lem_44
    (fun _ y₁ => propIndicator (ArtinGaloisNs1000 n₁ σ y₁)) (fun x y₁ t => (ρ x t, y₁ t)) (fun _ _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem) hn).rw
    (h := h) (c := c) MatrixLinearNs1124 hc' hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  rw [← mul_assoc, tensor_liouville_eq_zero_lem_10, and_comm]
  rfl

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs24
