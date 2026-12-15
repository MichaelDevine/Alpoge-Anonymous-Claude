module
public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasureNs88Part2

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
    ConvexMeasureNs88 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) :=
  fun x => h (r x)

lemma core_arithmetic_eq_lem_7872 {p : TensorLiouvilleNs32} {h u u' σ : ℕ} (H : p.MatrixLinearNs364 h u σ) (e : u' ≤ u) : p.MatrixLinearNs364 h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (by gcongr) H.2⟩

lemma card_eq_lem_586 (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun

def ArtinGaloisNs1000 {MatrixLinearNs2282 A : Type} [Fintype MatrixLinearNs2282] (n : A → Bool → ℕ) (σ : ℕ) (a : MatrixLinearNs2282 → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma core_arithmetic_prop_lem_3930 {MatrixLinearNs718 : Frame} {h i c u m m' σ : ℕ} {p : TensorLiouvilleNs32} {Z MatrixLinearNs948 MatrixLinearNs2282 X A₁ A₂ : Type} [Fintype Z] [Fintype MatrixLinearNs948]
    [Fintype MatrixLinearNs2282] [Fintype A₁] [Fintype A₂] {f : X → ConvexMeasureNs1494} {F₁ : X → A₁ → ConvexMeasureNs1494} {G : X × A₁ → A₂ → ConvexMeasureNs1494}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : ConvexMeasureNs88 MatrixLinearNs718.D i p u m f F₁ fun _ => n₁)
    (E₂ : ConvexMeasureNs88 MatrixLinearNs718.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : MatrixLinearNs718.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card MatrixLinearNs2282 * (m' + m + u * (p.m + 2)) + MatrixLinearNs718.s ≤ h)
    (hp : p.MatrixLinearNs364 h (card MatrixLinearNs2282 * u) σ) (ρ : Z × MatrixLinearNs948 × MatrixLinearNs948 → MatrixLinearNs2282 → X) :
    CoreArithmeticNs1732 MatrixLinearNs718 h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : MatrixLinearNs2282 → A₁, ∑ y₂ : MatrixLinearNs2282 → A₂,
      propIndicator (ArtinGaloisNs1000 n₁ σ y₁ ∧ ArtinGaloisNs1000 n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hF₁ := hF.core_arithmetic_prop_lem_12 le_rfl (by omega) (by omega : i + 1 ≤ i + 2)
  have hF₂ := hF.core_arithmetic_prop_lem_12 (by omega : i ≤ i + 1) (by omega) le_rfl
  have R₁ := (ConvexMeasureNs88.sum_prod_mem_of_mvpoly_poly_lem fun t => core_arithmetic_eq_lem_5392 E₁ fun q : Z × MatrixLinearNs948 × MatrixLinearNs948 => ρ q t).rw (h := h) (c := c) hF₁
    (by nlinarith [Nat.zero_le (card MatrixLinearNs2282 * m')]) hp
  have hn : ∀ q : Z × MatrixLinearNs948 × MatrixLinearNs948, ∑ y₁ : MatrixLinearNs2282 → A₁, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (propIndicator (ArtinGaloisNs1000 n₁ σ y₁) : ConvexMeasureNs1494) ≤ 2 ^ (card MatrixLinearNs2282 * m') := by
    intro q
    calc ∑ y₁ : MatrixLinearNs2282 → A₁, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (propIndicator (ArtinGaloisNs1000 n₁ σ y₁) : ConvexMeasureNs1494) ≤ ∑ h_step_hyp_60534 : MatrixLinearNs2282 → A₁, (1 : ℝ) :=
          sum_le_sum fun y _ => convex_measure_le_lem_1518 _
      _ = card (MatrixLinearNs2282 → A₁) := by simp
      _ ≤ 2 ^ (card MatrixLinearNs2282 * m') := by
          rw [card_eq_lem_586, mul_comm, pow_mul]; exact_mod_cast Nat.pow_le_pow_left hA _
  have E₂' := (ConvexMeasureNs88.sum_prod_mem_of_mvpoly_poly_lem fun t => core_arithmetic_eq_lem_5392 E₂ fun x : (Z × MatrixLinearNs948 × MatrixLinearNs948) × (MatrixLinearNs2282 → A₁) => (ρ x.1 t, x.2 t)).sum_eq_lem_44
    (fun _ y₁ => propIndicator (ArtinGaloisNs1000 n₁ σ y₁)) (fun q y₁ => (q, y₁))
    (fun _ y₁ => by unfold propIndicator; split_ifs; exacts [by exact_mod_cast WittSubspaceNs1200.combinatorics_graph_eq_lem_22 (1 : ℤ), WittSubspaceNs1200.mvpoly_poly_eq_lem_20]) hn
  have R₂ := E₂'.rw (h := h) (c := c) hF₂ (by nlinarith) hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  simp only [ArtinGaloisNs1000, ← mul_assoc, tensor_liouville_eq_zero_lem_10, and_comm]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs24
