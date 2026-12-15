module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214MonoPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs212DataCombinatoricsGraphLe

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
    ∃ c', ∀ (𝒜 : CoreArithmeticNs3622) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ),
    𝒜.ConvexMeasureSitesNs2 → 𝒜.k < 𝒜.km →
    MatrixLinearNs1970 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    CombinatoricsGraphNs734 𝒜 c nR N (fun (k : D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) b o => (combinatorics_graph_eq_lem_5482 π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.matrix_linear_le_lem_4 c' ≤ 𝒜.nb →
    CombinatoricsGraphNs734 (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X))
      (fun (k : IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) b => core_arithmetic_eq_lem_9548 π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (ArtinGaloisNs636 D PolynomialRingsNs2078) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨ε, hε0, h_step_hyp_15482⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, by simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : 1 < 1 + δ),
      by simpa using Real.sq_sqrt (by linarith : 0 ≤ 1 + δ)⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * (1 + ε) * (1 + ε⁻¹))
  obtain ⟨c₂, hc₂⟩ := norm (combinatoricsGraphDef_78 D PolynomialRingsNs2078 ⊕ ArtinGaloisNs636 D PolynomialRingsNs2078) (Fin 5) sumDef_10 (by rintro (_ | _) <;> simp)
    (card (combinatoricsGraphDef_78 D PolynomialRingsNs2078) * (c₁ + 2) + card (MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) + card (ArtinGaloisNs636 D PolynomialRingsNs2078 × Fin 4) + 22 * c₁ + 7000)
    hε0
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + t * card (ArtinGaloisNs636 D PolynomialRingsNs2078) + 4 * card (ArtinGaloisNs636 D PolynomialRingsNs2078) + t +
    card (MatrixLinearNs380 D PolynomialRingsNs2078) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk hX h_le_hyp_12420 hz hB hnR hnb => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, convexMeasureDef_462, V, hR, hV, hS, hO, hK, hΨ⟩ := h_le_hyp_12420
  obtain ⟨A, ⟨ψ, hψ, h_step_hyp_58592⟩, hA⟩ := hX
  have h2K : 2 * (K + 1) ≤ c' * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  have h_val_ne_zero_hyp_18 : K < 𝒜.z := by omega
  have hzs : 𝒜.z ≤ 𝒜.Γ.matrix_linear_le_lem_4 c' := (Nat.le_self_pow (by omega) _).trans core_arithmetic_le_lem_266
  obtain ⟨V', hV', hS'⟩ := sum_exists_lem_8 ok hk hψ hV (fun _ _ _ => (hK ..).trans h_val_ne_zero_hyp_18.le)
    (hR.trans hnR)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (core_arithmetic_le_lem_6024 (by omega))) hnb)
    (le_trans (by
      rw [Fintype.card_prod _ (Fin _), Fintype.card_prod (ArtinGaloisNs636 D PolynomialRingsNs2078) X, Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hzs) hnb) hS
  set bit := fun u b => (.inr (u, b) : R ⊕ ((ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin 𝒜.z) × (Bool ⊕ Unit))
  set n' := fun k o (ω : R ⊕ ((ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) =>
    n k o fun r => ω (.inl r)
  have core_arithmetic_le_lem_1142 : ∀ k o, CoreArithmeticNs1426 𝒜.Γ c (n' k o) := fun k o => (hO k o).comp Sum.inl
  have hμ : ∀ o, CoreArithmeticNs1426 𝒜.Γ c₁ (core_arithmetic_le_lem_90 n' bit o) := fun o => by rw [hc₁]; exact combinatorics_graph_prop_lem_808 bit o core_arithmetic_le_lem_1142
  have ho : ∀ o, CoreArithmeticNs1426 𝒜.Γ c₁ fun ω => opt (core_arithmetic_le_lem_90 n' bit o ω) := fun o => (hμ o).map opt
  have h_ideal_norm_ideal_ne_zero_hyp_6 : ∀ k o ω, n' k o ω ≤ K := fun _ _ _ => hK ..
  have hr : ∀ ω o g row, (core_arithmetic_le_lem_90 n' bit o ω g).2 row ≤ 8 * complexAnalyticDef_134 (core_arithmetic_le_lem_90 n' bit o ω g).1 := fun ω o g _ =>
    core_arithmetic_exists_lem_1162 ((Nat.div_le_self _ _).trans ((min_le_left _ _).trans ((h_ideal_norm_ideal_ne_zero_hyp_6 _ o ω).trans h_val_ne_zero_hyp_18.le)))
  have h_step_hyp_23424 : c₂ * (2 * K + 1) ≤ c' * (K + 1) := by
    nlinarith [Nat.mul_le_mul_right (K + 1) (show 2 * c₂ ≤ c' by omega)]
  have val_fld_6544 := combinatorics_graph_lt_lem_326 (𝒜 := 𝒜.next 1) ho (by intros; rfl) (tensorLiouvilleDef_8 hA h_step_hyp_58592 hμ h_ideal_norm_ideal_ne_zero_hyp_6
    (by show 2 * K ≤ 𝒜.z; omega) (fun ω h => sum_le_lem_8 (hΨ _ (combinatorics_graph_le_lem_3194 h)) hB) hS')
  refine (hc₂ (𝒜.next 1) X X _ _ (core_arithmetic_eq_lem_9548 π · ·)
    (fun q p o ω => IsMvpolyPolyCardExistsPred10 π cl (n' · · ω) (core_arithmetic_le_lem_90 n' bit · ω) (fun o => opt (core_arithmetic_le_lem_90 n' bit o ω)) q p o)
    (2 * K) _ (3 * B) _ _ _ hV' (fun _ _ => Equiv.injective _)
    (fun q p o => (combinatorics_graph_eq_lem_2624 (fun _ _ => (core_arithmetic_le_lem_1142 ..).mono (by omega)) hμ ho q p o).mono (by omega))
    (val_fld_6544.mono (by omega) le_rfl) (fun q p o ω => combinatorics_graph_le_lem_406 (by intros; rfl) (hr ω) (h_ideal_norm_ideal_ne_zero_hyp_6 · · ω) q p o)
    (h_step_hyp_23424.trans_lt hz)
    (fun ω h => (sum_le_lem_1372 (by intros; rfl) (hr ω)).trans
      (Nat.mul_le_mul_left 3 (sum_le_lem_8 (hΨ _ (combinatorics_graph_le_lem_3194 h)) hB)))
    (fun ω h => sum_le_lem_1052 (bit := bit) hε0 (fun k o => (h_ideal_norm_ideal_ne_zero_hyp_6 k o ω).trans h_val_ne_zero_hyp_18.le)
      (sum_le_lem_554 h) (hΨ _ (combinatorics_graph_le_lem_3194 h)))).mono (by omega) ?_ ?_ h_step_hyp_23424 ?_
  · rw [Fintype.card_sum (α := R), Fintype.card_prod _ (Bool ⊕ Unit), Fintype.card_prod _ (Fin _),
      Fintype.card_prod (ArtinGaloisNs636 D PolynomialRingsNs2078) X, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (show 3 * card (ArtinGaloisNs636 D PolynomialRingsNs2078) ≤ c' by omega)]
  · nlinarith [Nat.mul_le_mul_right B (show 31 ≤ c' by omega),
      Nat.mul_le_mul_right (card X) (show 4 * card (ArtinGaloisNs636 D PolynomialRingsNs2078) ≤ c' by omega)]
  · have hw : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁ := by positivity
    nlinarith [congrArg (· * (Ψ / 640 + card (ArtinGaloisNs636 D PolynomialRingsNs2078) * card X)) h_step_hyp_15482,
      mul_le_mul_of_nonneg_right
        (show 1 + δ ≤ t by linarith [show 0 ≤ 2 * (1 + ε) * (1 + ε⁻¹) by positivity])
        (by positivity : (0 : ℝ) ≤ card (ArtinGaloisNs636 D PolynomialRingsNs2078) * card X),
      mul_le_mul_of_nonneg_right (show 2 * (1 + ε) * (1 + ε⁻¹) ≤ t by linarith) hw,
      mul_le_mul_of_nonneg_right (show (c₂ : ℝ) + t * card (ArtinGaloisNs636 D PolynomialRingsNs2078) ≤ c' by
        exact_mod_cast (by omega : c₂ + t * card (ArtinGaloisNs636 D PolynomialRingsNs2078) ≤ c')) (Nat.cast_nonneg (card X)),
      mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ c' by exact_mod_cast (by omega : t ≤ c')) hw]
end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
