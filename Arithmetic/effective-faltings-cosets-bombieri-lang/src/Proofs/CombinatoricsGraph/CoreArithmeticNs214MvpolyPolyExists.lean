module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214Mono
import Proofs.CombinatoricsGraph.CoreArithmeticNs212DataCoreArithmetic58

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev IsMvpolyPolyExistsPred176 (D PolynomialRingsNs2078 : Type) :=
  Σ q : combinatoricsGraphDef_78 D PolynomialRingsNs2078 ⊕ ArtinGaloisNs636 D PolynomialRingsNs2078, Fin (q.elim (fun _ => 640) fun _ => 1279)

open PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs212 in
theorem star (D PolynomialRingsNs2078 : Type) [Fintype D] [Fintype PolynomialRingsNs2078] (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : CoreArithmeticNs3622) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ), 𝒜.ConvexMeasureSitesNs2 → 𝒜.k < 𝒜.km →
    MatrixLinearNs1970 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    CombinatoricsGraphNs734 𝒜 c nR N (fun (k : D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) b o => (combinatorics_graph_eq_lem_5482 π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.matrix_linear_le_lem_4 c' ≤ 𝒜.nb →
    CombinatoricsGraphNs734 (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X)) (fun (k : IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) b => core_arithmetic_eq_lem_9548 π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith)), by
      rw [add_sub_cancel, Real.sq_sqrt (by linarith)]⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * ((1 + ε) * (1 + ε⁻¹)))
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (ArtinGaloisNs636 D PolynomialRingsNs2078) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨c₂, hn⟩ := norm (combinatoricsGraphDef_78 D PolynomialRingsNs2078 ⊕ ArtinGaloisNs636 D PolynomialRingsNs2078) (Fin 5) sumDef_10 (by rintro (_ | _) <;> simp)
    (card (combinatoricsGraphDef_78 D PolynomialRingsNs2078) * (c₁ + 2) + card (MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) + card (ArtinGaloisNs636 D PolynomialRingsNs2078 × Fin 4) + 22 * c₁ + 7000) hε
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + (t + 4) * card (ArtinGaloisNs636 D PolynomialRingsNs2078) + t + card (MatrixLinearNs380 D PolynomialRingsNs2078) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk ⟨A, ⟨ψ, hψ, hsplit⟩, hA⟩
    ⟨R, Λ, _, _, cl, n, convexMeasureDef_462, V, hR, h_step_hyp_32208, hst, h_eq_hyp_9796, hK, hΨ⟩ hz hB hnb log_height_finrank_log_le_lem_8 => ?_⟩
  have hG : 4 * card (ArtinGaloisNs636 D PolynomialRingsNs2078) ≤ (t + 4) * card (ArtinGaloisNs636 D PolynomialRingsNs2078) := Nat.mul_le_mul_right _ (by omega)
  have h_val_ne_zero_hyp_18 : c₂ * (2 * K + 1) + 40 * (K + 1) ≤ c' * (K + 1) :=
    le_trans (by nlinarith) (Nat.mul_le_mul_right (K + 1) (by omega : 2 * c₂ + 40 ≤ c'))
  obtain ⟨V', h_step_hyp_43926, s₁⟩ := sum_exists_lem_8 ok hk hψ h_step_hyp_32208 (fun k o ω => (hK k o ω).trans (by omega)) (hR.trans hnb)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (core_arithmetic_le_lem_6024 (by omega))) log_height_finrank_log_le_lem_8)
    (le_trans (by
      rw [Fintype.card_prod, Fintype.card_prod _ X]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (le_trans (CoreArithmeticNs3798.fin.mono (by omega)) core_arithmetic_le_lem_266)) log_height_finrank_log_le_lem_8) hst
  obtain ⟨n', hn'⟩ : ∃ n' : combinatoricsGraphDef_198 D PolynomialRingsNs2078 → X → (R ⊕ ((ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) → ℕ,
    n' = fun k o ω => n k o fun r => ω (.inl r) := ⟨_, rfl⟩
  rw [← hn'] at s₁
  have h_step_hyp_30256 : ∀ k o, CoreArithmeticNs1426 𝒜.Γ c (n' k o) := fun k o => hn' ▸ (h_eq_hyp_9796 k o).comp _
  have hK' : ∀ k o ω, n' k o ω ≤ K := fun k o ω => hn' ▸ hK ..
  have h_le_hyp_12496 : ∀ ω, CoreArithmeticNs3170 𝒜.σ₁ (IsCombinatoricsGraphLtPred34 convexMeasureDef_462 (𝒜.P.i₀ + 𝒜.k)) ω → ∑ k, ∑ o, (n' k o ω : ℝ) ^ 2 ≤ Ψ :=
    fun ω hω => hn' ▸ hΨ _ (combinatorics_graph_le_lem_3194 hω)
  have hμ := fun o => hc₁ ▸ combinatorics_graph_prop_lem_808 (fun u b => Sum.inr (u, b)) o h_step_hyp_30256
  have polynomial_rings_eq_lem_4394 : ∀ ω o g row, (core_arithmetic_le_lem_90 n' (fun u b => Sum.inr (u, b)) o ω g).2 row ≤
      8 * complexAnalyticDef_134 (core_arithmetic_le_lem_90 n' (fun u b => Sum.inr (u, b)) o ω g).1 := fun ω o g row =>
    core_arithmetic_exists_lem_1162 (c := complexAnalyticDef_134 (combinatoricsGraphDef_286 (n' · · ω) o g)) (by have := combinatorics_graph_iff_lem_394 (n := (n' · · ω)) o g; have := hK' (absDef_32 g) o ω; omega)
  have s₂ := CoreArithmeticNs212.tensorLiouvilleDef_8 (𝒜 := 𝒜.next 1) hA hsplit hμ hK' (by dsimp only; omega) (fun ω hω => sum_le_lem_8 (h_le_hyp_12496 ω hω) hB) s₁
  have s₃ := combinatorics_graph_lt_lem_326 (𝒜 := 𝒜.next 1) (fun o => (hμ o).map opt) (fun _ _ _ => rfl) s₂
  refine (hn (𝒜.next 1) X X _ _ (fun q b => core_arithmetic_eq_lem_9548 π q b) _ (2 * K) _ (3 * B) _ _ V' h_step_hyp_43926
    (fun q b => (core_arithmetic_eq_lem_9548 π q b).injective)
    (fun q p o => (combinatorics_graph_eq_lem_2624 (fun k o => (h_step_hyp_30256 k o).mono (by omega)) hμ (fun o => (hμ o).map opt) q p o).mono (by omega))
    (s₃.mono (by omega) le_rfl) (fun q p o ω => combinatorics_graph_le_lem_406 (fun _ _ => rfl) (polynomial_rings_eq_lem_4394 ω) (hK' · · ω) q p o)
    (by dsimp only; omega)
    (fun ω hω => (sum_le_lem_1372 (fun _ _ => rfl) (polynomial_rings_eq_lem_4394 ω)).trans (Nat.mul_le_mul_left 3 (sum_le_lem_8 (h_le_hyp_12496 ω hω) hB)))
    fun ω hω => sum_le_lem_1052 (𝒜 := 𝒜.next 1) hε (fun k o => (hK' k o ω).trans (by dsimp only; omega)) (sum_le_lem_554 hω)
      (h_le_hyp_12496 ω hω)).mono (by omega) ?_ ?_ (by omega) ?_
  · have : card (ArtinGaloisNs636 D PolynomialRingsNs2078) * 3 ≤ c' := by omega
    rw [Fintype.card_sum, Fintype.card_prod,        Fintype.card_prod, Fintype.card_prod _ X, Fintype.card_fin,
      show card (Bool ⊕ Unit) = 3 by simp]
    nlinarith [Nat.mul_le_mul_right (card           X * 𝒜.z) this]
  · nlinarith [Nat.mul_le_mul_right B (by omega : 31 ≤ c'),
      Nat.mul_le_mul_right (card X) (by omega : 4 * card (ArtinGaloisNs636 D PolynomialRingsNs2078) ≤ c')]
  · have pos : 0 ≤ (1 + ε) * (1 + ε⁻¹) := by positivity
    have h1 : ((1 + δ) * card (ArtinGaloisNs636 D PolynomialRingsNs2078) + c₂ : ℝ) ≤ c' := by
      have : t * card (ArtinGaloisNs636 D PolynomialRingsNs2078) + c₂ ≤ c' := by rw [add_mul] at hc'; omega
      refine le_trans ?_ (Nat.cast_le.2 this); push_cast; gcongr; linarith
    have h2 : (2 * ((1 + ε) * (1 + ε⁻¹)) : ℝ) ≤ c' :=
      le_trans (by linarith) (Nat.cast_le.2 (by omega : t ≤ c'))
    have h3 := mul_le_mul_of_nonneg_right h1 (card X).cast_nonneg
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
    rw [← hεδ] at h3 ⊢
    dsimp only
    linarith

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
