import Proofs.AbelianHeights.MatrixLinearNs2836VectorMatrixLinearNs2306
import Proofs.CombinatoricsGraph.ArtinGaloisNs2118MvpolyPolyEq
import Proofs.ArtinGalois.CoreArithmeticNs2522PolynomialRingsExists
import Proofs.CoreArithmetic.ConvexMeasureNs2232CoreArithmeticLe
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open CombinatoricsGraphNs334 Height Module NumberField Arithmetic2.V.EffectiveForm CoreArithmeticNs2522 CoreArithmeticNs1168.K
open scoped Nat

namespace ArtinGaloisNs2118

theorem polynomial_rings_exists_lem_4 {g M : ℕ} (hM : M ≠ 0) (h₄ : 4 ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) :
    ∃ χ : MatrixLinearNs1568 (Fin g) 2 → MatrixLinearNs1568 (Fin g) M, PolynomialRingsNs452 χ ∧ ∀ c, matrixDef_668 M Ω (χ c) ≠ 0 := by
  obtain ⟨χ, a, b⟩ := core_arithmetic_ne_zero_lem_420 core_arithmetic_eq_lem_21238 core_arithmetic_eq_lem_9618 hM h₄ h
  exact ⟨χ, a, fun c => by
    rw [core_arithmetic_eq_lem_9660 h.1]
    exact mul_ne_zero (Complex.exp_ne_zero _) (b c)⟩

theorem artin_galois_le_lem_3198 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g M k A N : ℕ} (hM : 0 < M) (hk : 0 < k)
    (hN : 4 ^ g * (4 * k + 1) = N + 1) :
    abelianHeightsDef_44 (abelianHeightsDef (G (g + M + A)) N) ≤ G^[99] (g + M + k + A) := by
  have h4 : k + 1 ≤ 4 ^ k := Nat.lt_pow_self (by norm_num)
  have hD : 2 * (4 ^ g * (4 * k + 1)) ≤ G (g + M + k + A) :=
    calc 2 * (4 ^ g * (4 * k + 1)) ≤ 2 * (4 ^ g * (8 * 4 ^ k)) := by gcongr; omega
      _ = 4 ^ (g + k + 2) := by ring
      _ ≤ (g + M + k + A + 2) ^ (g + k + 2) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + M + k + A + 2) ^ (g + M + k + A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := hG.2 _
  rw [hN] at hD
  have hA : G (g + M + A) ≤ G (g + M + k + A) := hG.1 (by omega)
  have hB : abelianHeightsDef (G (g + M + A)) N ≤ G^[1 + 1] (g + M + k + A) :=
    hG.core_arithmetic_le_lem_5132 (by rw [Function.iterate_one]; omega) (by rw [Function.iterate_one]; omega)
  exact Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232.core_arithmetic_le_lem_4050 hG hB

end ArtinGaloisNs2118

open ArtinGaloisNs2118 in
theorem artin_galois_eq_lem_7386 : ArtinGaloisNs2118 := by
  intro G G' hG hF g M k n A δ _ Φ hM h4 hk hcov log_height_finrank_log_le_lem_8 τ hτ L _ _ i y ⟨ρ, hy⟩
  obtain ⟨S, _, X, sized, decay, -, fib, -, s, hX⟩ := hF g M k n A δ Φ hM h4 hk hcov log_height_finrank_log_le_lem_8
  have M0 : 0 < M := lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hM
  obtain ⟨χ, hχ, ne⟩ := polynomial_rings_exists_lem_4 M0.ne' h4 hτ
  obtain ⟨ξ, hξ, h₀, h₁⟩ := hX τ hτ
  have hρ : ρ ≠ 0 := fun o => ne (0, 0) (by simp [hy, o])
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 log_height_finrank_log_le_lem_8.pos.ne'
  let _ := i.toAlgebra
  have alg (j : δ) : IsIntegral L (Φ τ j / ρ ^ k) := by
    have h := (mvpoly_poly_eq_lem_28 X fib).polynomial_rings_eq_lem_8 (decay χ hχ) (by positivity) (by omega) s hξ hρ
      (fun a => by
        change IsAlgebraic ℚ (X.base s ξ a / ρ)
        rw [h₀, hy, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hρ]
        exact (Algebra.IsAlgebraic.isAlgebraic (y a)).algHom i.toRatAlgHom)
      (fun c => by change X.base s ξ (χ c) ≠ 0; rw [h₀]; exact ne c) j
    change IsAlgebraic ℚ (X.form s ξ j / ρ ^ (4 * k)) at h
    simp only [h₁] at h
    rw [mul_comm 4 k, pow_mul, ← div_pow] at h
    have := (isAlgebraic_natCast (R := ℚ) n).inv.mul (h.of_pow four_pos)
    rw [mul_div_assoc, inv_mul_cancel_left₀ n0] at this
    exact (this.tower_top L).isIntegral
  let E := IntermediateField.adjoin L (Set.range fun j => Φ τ j / ρ ^ k)
  haveI : FiniteDimensional L E := IntermediateField.finiteDimensional_adjoin fun _ ⟨j, e⟩ => e ▸ alg j
  haveI : NumberField E := .of_module_finite L E
  let w : δ → E := fun j => ⟨_, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hw : Φ τ = ρ ^ k • (algebraMap E ℂ ∘ w) :=
    funext fun j => (mul_div_cancel₀ _ (pow_ne_zero _ hρ)).symm
  refine ⟨E, inferInstance, inferInstance, inferInstance, algebraMap E ℂ, w, rfl, ⟨ρ ^ k, hw⟩, ?_⟩
  have card : Fintype.card (MatrixLinearNs1568 (Fin g) 2) = 4 ^ g := by simp [← mul_pow]
  obtain ⟨N, hN1⟩ : ∃ N, 4 ^ g * (4 * k + 1) = N + 1 := ⟨_, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))).symm⟩
  have hN : Fintype.card (MatrixLinearNs1568 (Fin g) 2) + 4 * k * 4 ^ g = N + 1 := by rw [card, ← hN1]; ring
  obtain ⟨Y, hd, hr, core_arithmetic_eq_lem_15176⟩ := combinatorics_graph_eq_of_card_lem_4 X sized (by omega) χ hN
  obtain ⟨-, cα, -, h_le_hyp_6906, -⟩ := sized.card
  obtain ⟨b₁, b₂, -⟩ := combinatorics_graph_le_lem_1866 (G (g + M + A)) N
  have hi : ∀ z, algebraMap E ℂ (algebraMap L E z) = i z := fun _ => rfl
  have core_arithmetic_ne_zero_lem_86 : ∀ c, y (χ c) ≠ 0 := fun c o => ne c (by simp [hy, o])
  let y' : CoreArithmeticNs3768 g M → E := algebraMap L E ∘ y
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ c, y' (χ c) ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => (map_ne_zero (algebraMap L E)).2 (core_arithmetic_ne_zero_lem_86 c)
  have key := complex_analytic_eq_lem_84 _ _ _ _ _ _ Y Sum.inr Sum.inl
    ((Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul cα cα).trans b₁)) (h_le_hyp_6906.trans (le_trans (by nlinarith) b₂))
    (combinatorics_graph_prop_lem_108 X fib hr core_arithmetic_eq_lem_15176) (fun j => combinatorics_graph_prop_lem_604 X fib (decay χ hχ) (by positivity) hd hr core_arithmetic_eq_lem_15176 j)
    E (algebraMap E ℂ) ((∏ c, y' (χ c)) • w ^ (4 * 4 ^ g)) (fun q => (y' ^ N) q.1 * y' q.2)
    (Y.value s ξ) ⟨s, ξ, hd ▸ hξ, 1, one_ne_zero, (one_smul _ _).symm⟩
    (ρ ^ Fintype.card (MatrixLinearNs1568 (Fin g) 2) * ((n : ℂ) ^ 4 * ρ ^ (4 * k)) ^ 4 ^ g) (ρ ^ (N + 1))
    (mul_ne_zero (pow_ne_zero _ hρ) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) (pow_ne_zero _ hρ))))
    (funext fun j => by
      simp only [core_arithmetic_eq_lem_15176, prodDef_32, Function.comp_apply, Sum.elim_inl, h₀, h₁, hy, hw, Pi.smul_apply, Pi.pow_apply,
        smul_eq_mul, map_mul, map_prod, map_pow, y', hi, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ]
      ring)
    (funext fun q => by
      simp only [core_arithmetic_eq_lem_15176, prodDef_32, Function.comp_apply, Sum.elim_inr, h₀, hy, Pi.smul_apply, smul_eq_mul, map_mul,
        Pi.pow_apply, map_pow, y', hi]
      ring)
  rw [logHeight_smul_eq_logHeight _ mvpoly_poly_tot_deg_le_lem_206, logHeight_pow] at key
  have up := CombinatoricsGraphNs334.log_height_le_lem_4 (y' ^ N) y'
  rw [logHeight_pow] at up
  have m : (0 : ℝ) < finrank L E := Nat.cast_pos.2 finrank_pos
  have d : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have f : (finrank ℚ E : ℝ) = finrank ℚ L * finrank L E := by rw [← finrank_mul_finrank ℚ L E, Nat.cast_mul]
  have hy' : logHeight y' = finrank L E * logHeight y := by
    have := LinearRecurrenceNs142.AbelianHeightsNs252.log_height_finrank_eq_lem_24 (algebraMap L E) y
    rw [f, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  have log_le_fld_16 : (N : ℝ) + 1 = 4 ^ g * (4 * k + 1) := by exact_mod_cast hN1.symm
  have CombinatoricsGraphNs332 : (abelianHeightsDef_44 (abelianHeightsDef (G (g + M + A)) N) : ℝ) ≤ G' (g + M + k + A) := by
    exact_mod_cast (artin_galois_le_lem_3198 hG.1 M0 hk hN1).trans (hG.2 _)
  have e1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have P0 : 0 ≤ (finrank L E : ℝ) * logHeight y := mul_nonneg m.le (logHeight_nonneg y)
  have A1 : (N : ℝ) * (finrank L E * logHeight y) + finrank L E * logHeight y =
      4 ^ g * (4 * k + 1) * (finrank L E * logHeight y) := by rw [← log_le_fld_16]; ring
  have A2 : (abelianHeightsDef_44 (abelianHeightsDef (G (g + M + A)) N) : ℝ) * (finrank ℚ L * finrank L E) ≤
      G' (g + M + k + A) * (finrank ℚ L * finrank L E) := mul_le_mul_of_nonneg_right CombinatoricsGraphNs332 (by positivity)
  have MatrixLinearNs2338 : (G' (g + M + k + A) : ℝ) * (finrank ℚ L * finrank L E) ≤
      4 * 4 ^ g * (G' (g + M + k + A) * (finrank ℚ L * finrank L E)) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have MatrixLinearNs224 : 0 ≤ 3 * 4 ^ g * ((finrank L E : ℝ) * logHeight y) := by positivity
  rw [hy'] at up
  rw [f] at key
  push_cast at key
  rw [abelianHeightsDef_280, div_le_iff₀ m]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 * 4 ^ g)
  linarith

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
