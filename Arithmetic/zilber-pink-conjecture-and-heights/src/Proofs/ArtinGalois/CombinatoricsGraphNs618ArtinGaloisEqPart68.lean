module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMemPart9
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmetic60

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2280
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_9290 {w : CombinatoricsGraphNs232 L} {prop_fld_1632 : CoreArithmeticNs3364} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ]
    {IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.ArtinGaloisNs2060 prop_fld_1632 σ κ IsComplexAnalyticMemPred2 β c) {N₁ N₂ : κ → ℕ} (h₁ : U.ConvexMeasureNs1540 N₁)
    (h₂ : U.ConvexMeasureNs1540 N₂) {X₁ : ∀ α, towerBound → convexMeasureDef_696 w.D (N₁ α)} {X₂ : ∀ α, towerBound → convexMeasureDef_696 w.D (N₂ α)} (hN : N₁ = N₂)
    (hX : HEq X₁ X₂) : U.artinGaloisDef_1594 N₁ h₁ X₁ = U.artinGaloisDef_1594 N₂ h₂ X₂ := by
  subst hN
  cases hX
  rfl

theorem artin_galois_eq_lem_8156 (w : CombinatoricsGraphNs232 L) {n n' : ℕ} (e : n = n') (X : towerBound → convexMeasureDef_696 w.D n)
    (h : (towerBound → convexMeasureDef_696 w.D n) = (towerBound → convexMeasureDef_696 w.D n')) : w.artinGaloisDef_1058 1 (cast h X) = w.artinGaloisDef_1058 1 X := by
  subst e
  rfl

theorem artin_galois_eq_lem_9302 {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ} {α : κ} (h : α ∈ S) :
    IsArtinGaloisMemPred70 S N N' α = N' α := by
  simp [IsArtinGaloisMemPred70, h]

theorem artin_galois_eq_lem_3950 {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ} {α : κ} (h : α ∉ S) :
    IsArtinGaloisMemPred70 S N N' α = N α := by
  simp [IsArtinGaloisMemPred70, h]

theorem artin_galois_prop_lem_1398 (w : CombinatoricsGraphNs232 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (Y' : ∀ α, towerBound → convexMeasureDef_696 w.D (N' α)) {α : κ} (h : α ∈ S) :
    HEq (IsArtinGaloisPropPred112 w S Y Y' α) (Y' α) := by
  unfold IsArtinGaloisPropPred112
  split
  · exact cast_heq _ _
  · contradiction

theorem artin_galois_prop_lem_2638 (w : CombinatoricsGraphNs232 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (Y' : ∀ α, towerBound → convexMeasureDef_696 w.D (N' α)) {α : κ} (h : α ∉ S) :
    HEq (IsArtinGaloisPropPred112 w S Y Y' α) (Y α) := by
  unfold IsArtinGaloisPropPred112
  split
  · contradiction
  · exact cast_heq _ _

theorem artin_galois_eq_lem_7036 (w : CombinatoricsGraphNs232 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (Y' : ∀ α, towerBound → convexMeasureDef_696 w.D (N' α)) {α : κ} (h : α ∈ S) :
    w.artinGaloisDef_1058 1 (IsArtinGaloisPropPred112 w S Y Y' α) = w.artinGaloisDef_1058 1 (Y' α) := by
  unfold IsArtinGaloisPropPred112
  split
  · exact artin_galois_eq_lem_8156 w (artin_galois_eq_lem_9302 h).symm _ _
  · contradiction

theorem artin_galois_eq_lem_9624 (w : CombinatoricsGraphNs232 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (Y' : ∀ α, towerBound → convexMeasureDef_696 w.D (N' α)) {α : κ} (h : α ∉ S) :
    w.artinGaloisDef_1058 1 (IsArtinGaloisPropPred112 w S Y Y' α) = w.artinGaloisDef_1058 1 (Y α) := by
  unfold IsArtinGaloisPropPred112
  split
  · contradiction
  · exact artin_galois_eq_lem_8156 w (artin_galois_eq_lem_3950 h).symm _ _

theorem artin_galois_le_lem_1418 (hH : IsExpGaloisExistsPred L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : ∀ α, K.IsLogCardNeZeroPred2 (N α)) (hN' : ∀ α, K.IsLogCardNeZeroPred2 (N' α))
      (Y : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (Y' : ∀ α, towerBound → convexMeasureDef_696 w.D (N' α)) (ArtinGaloisMemNs : κ → ℕ) [∀ α, NeZero (ArtinGaloisMemNs α)]
      (Z : ∀ α, towerBound → convexMeasureDef_696 w.D (ArtinGaloisMemNs α)), (∀ α, K.IsLogCardNeZeroPred2 (ArtinGaloisMemNs α)) → (∀ α, ArtinGaloisMemNs α * K.Γ ≤ 2 * N α) →
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S → MatrixLinearNs1134 (fun o => ((fun α => IsArtinGaloisPropPred112 w S Y Y' α o), Z α₀ o))) →
      (∀ S : Finset κ, MatrixLinearNs1134 (fun o α => IsArtinGaloisPropPred112 w S Y Y' α o)) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      (∀ α, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (Y' α) o ≠ w.artinGaloisDef_1058 1 (Y α) o + m * w.artinGaloisDef_1058 1 (Z α) o) ≤ sc.τ / 4) →
      dist (w.primeDef_126 p (K.U.artinGaloisDef_1594 N' (K.artin_galois_prop_lem_2710 hN') Y')) (w.primeDef_126 p (K.U.artinGaloisDef_1594 N (K.artin_galois_prop_lem_2710 hN) Y)) ≤
        Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
  obtain ⟨c₂, hc₂⟩ := artin_galois_ne_lem_164 hH
  refine ⟨c₂, fun c hc cF w sc g val_fld_3224 σ p κ _ _ K N N' _ _ hN hN' Y Y' ArtinGaloisMemNs _ Z h_le_hyp_12500 h_step_hyp_50910 val_fld_4958 polynomial_rings_le_lem_644 m hm h_le_hyp_5840 hY => ?_⟩
  have hS : ∀ (S : Finset κ) (α : κ), K.IsLogCardNeZeroPred2 (IsArtinGaloisMemPred70 S N N' α) := fun S α => by
    unfold IsArtinGaloisMemPred70
    split_ifs
    exacts [hN' α, hN α]
  have key : ∀ S : Finset κ,
      dist (w.primeDef_126 p (K.U.artinGaloisDef_1594 (IsArtinGaloisMemPred70 S N N') (K.artin_galois_prop_lem_2710 (hS S)) (IsArtinGaloisPropPred112 w S Y Y')))
        (w.primeDef_126 p (K.U.artinGaloisDef_1594 N (K.artin_galois_prop_lem_2710 hN) Y)) ≤ S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · rw [artin_galois_eq_lem_9290 K.U (K.artin_galois_prop_lem_2710 (hS ∅)) (K.artin_galois_prop_lem_2710 hN)
        (funext fun α => artin_galois_eq_lem_3950 (Finset.notMem_empty α))
        (Function.hfunext rfl fun α α' h => by
          cases h
          exact artin_galois_prop_lem_2638 w Y Y' (Finset.notMem_empty α))]
      simp
    · intro a S ha ih
      have core_arithmetic_exists_lem_630 := hc₂ c hc cF w sc g val_fld_3224 σ p κ K a (IsArtinGaloisMemPred70 S N N') (IsArtinGaloisMemPred70 (insert a S) N N')
        (K.artin_galois_prop_lem_2710 (hS S)) (K.artin_galois_prop_lem_2710 (hS _)) (hS S) (hS _)
        (fun α hα => by simp [IsArtinGaloisMemPred70, hα]) (IsArtinGaloisPropPred112 w S Y Y') (IsArtinGaloisPropPred112 w (insert a S) Y Y')
        (fun α hα => by
          by_cases h_step_hyp_2708 : α ∈ S
          · exact (artin_galois_prop_lem_1398 w Y Y' (Finset.mem_insert_of_mem h_step_hyp_2708)).trans
              (artin_galois_prop_lem_1398 w Y Y' h_step_hyp_2708).symm
          · exact (artin_galois_prop_lem_2638 w Y Y' (by simp [hα, h_step_hyp_2708])).trans
              (artin_galois_prop_lem_2638 w Y Y' h_step_hyp_2708).symm)
        (ArtinGaloisMemNs a) (Z a) (h_le_hyp_12500 a) (by rw [artin_galois_eq_lem_3950 ha]; exact h_step_hyp_50910 a) (val_fld_4958 S a ha) (polynomial_rings_le_lem_644 _) m hm h_le_hyp_5840
        (by
          rw [artin_galois_eq_lem_7036 w Y Y' (Finset.mem_insert_self a S), artin_galois_eq_lem_9624 w Y Y' ha]
          exact hY a)
      calc _ ≤ _ := dist_triangle _ (w.primeDef_126 p (K.U.artinGaloisDef_1594 (IsArtinGaloisMemPred70 S N N') (K.artin_galois_prop_lem_2710 (hS S))
              (IsArtinGaloisPropPred112 w S Y Y'))) _
        _ ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) + S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := add_le_add core_arithmetic_exists_lem_630 ih
        _ = (insert a S).card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
          rw [Finset.card_insert_of_notMem ha]
          push_cast
          ring
  have h := key Finset.univ
  rw [artin_galois_eq_lem_9290 K.U (K.artin_galois_prop_lem_2710 (hS _)) (K.artin_galois_prop_lem_2710 hN')
    (funext fun α => artin_galois_eq_lem_9302 (Finset.mem_univ α))
    (Function.hfunext rfl fun α α' h => by
      cases h
      exact artin_galois_prop_lem_1398 w Y Y' (Finset.mem_univ α))] at h
  simpa [Finset.card_univ] using h

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2280
