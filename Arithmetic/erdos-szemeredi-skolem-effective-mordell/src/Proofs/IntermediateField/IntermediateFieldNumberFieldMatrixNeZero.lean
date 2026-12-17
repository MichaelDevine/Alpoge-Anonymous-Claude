import Proofs.NumberField.NumberFieldMvpolyMatrixDefs6
import Proofs.Norm.ComplexNormExp
import Proofs.IntermediateField.IntermediateFieldMatrixFinrankNeZero
import Proofs.General.AuxLeLemmas3
import Proofs.General.AuxLeLemmas21

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open AuxNs2315 Height Module NumberField aux_sym_5167.V.aux_sym_7037 AuxNs4304 AuxNs2092.K
open scoped Nat

namespace AuxNs4569

theorem aux_ne_zero_lem_11 {g M : ℕ} (hM : M ≠ 0) (h₄ : 4 ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) :
    ∃ χ : aux_sym_6119 (Fin g) 2 → aux_sym_6119 (Fin g) M, AuxNs1392 χ ∧ ∀ c, matrixComplexDef_138 M Ω (χ c) ≠ 0 := by
  obtain ⟨χ, a, b⟩ := aux_ne_zero_lem_614 aux_lem_27458 aux_lem_12432 hM h₄ h
  exact ⟨χ, a, fun c => by
    rw [aux_eq_lem_6215 h.1]
    exact mul_ne_zero (Complex.exp_ne_zero _) (b c)⟩

theorem aux_le_lem_9153 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g M k A N : ℕ} (hM : 0 < M) (hk : 0 < k)
    (hN : 4 ^ g * (4 * k + 1) = N + 1) :
    auxDef_629 (auxDef_23 (G (g + M + A)) N) ≤ G^[99] (g + M + k + A) := by
  have h4 : k + 1 ≤ 4 ^ k := Nat.lt_pow_self (by norm_num)
  have hD : 2 * (4 ^ g * (4 * k + 1)) ≤ G (g + M + k + A) :=
    calc 2 * (4 ^ g * (4 * k + 1)) ≤ 2 * (4 ^ g * (8 * 4 ^ k)) := by gcongr; omega
      _ = 4 ^ (g + k + 2) := by ring
      _ ≤ (g + M + k + A + 2) ^ (g + k + 2) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + M + k + A + 2) ^ (g + M + k + A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := hG.2 _
  rw [hN] at hD
  have hA : G (g + M + A) ≤ G (g + M + k + A) := hG.1 (by omega)
  have hB : auxDef_23 (G (g + M + A)) N ≤ G^[1 + 1] (g + M + k + A) :=
    hG.aux_le_lem_7996 (by rw [Function.iterate_one]; omega) (by rw [Function.iterate_one]; omega)
  exact aux_sym_5167.AuxNs2305.AuxNs6858.aux_le_lem_6197 hG hB

end AuxNs4569

open AuxNs4569 in
theorem aux_lem_23570 : AuxNs4569 := by
  intro G G' hG hF g M k n A δ _ Φ hM h4 hk hcov aux_sym_2965 τ hτ L _ _ i y ⟨ρ, hy⟩
  obtain ⟨S, _, X, sized, decay, -, fib, -, s, hX⟩ := hF g M k n A δ Φ hM h4 hk hcov aux_sym_2965
  have M0 : 0 < M := lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hM
  obtain ⟨χ, hχ, ne⟩ := aux_ne_zero_lem_11 M0.ne' h4 hτ
  obtain ⟨ξ, hξ, h₀, h₁⟩ := hX τ hτ
  have hρ : ρ ≠ 0 := fun o => ne (0, 0) (by simp [hy, o])
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_2965.pos.ne'
  let _ := i.toAlgebra
  have alg (j : δ) : IsIntegral L (Φ τ j / ρ ^ k) := by
    have h := (aux_sym_352 X fib).aux_lem_21 (decay χ hχ) (by positivity) (by omega) s hξ hρ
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
  have card : Fintype.card (aux_sym_6119 (Fin g) 2) = 4 ^ g := by simp [← mul_pow]
  obtain ⟨N, hN1⟩ : ∃ N, 4 ^ g * (4 * k + 1) = N + 1 := ⟨_, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))).symm⟩
  have hN : Fintype.card (aux_sym_6119 (Fin g) 2) + 4 * k * 4 ^ g = N + 1 := by rw [card, ← hN1]; ring
  obtain ⟨Y, hd, hr, aux_sym_6589⟩ := eq_of_card_lem_18 X sized (by omega) χ hN
  obtain ⟨-, cα, -, h_step_24808, -⟩ := sized.card
  obtain ⟨b₁, b₂, -⟩ := aux_le_lem_6283 (G (g + M + A)) N
  have hi : ∀ z, algebraMap E ℂ (algebraMap L E z) = i z := fun _ => rfl
  have aux_sym_1030 : ∀ c, y (χ c) ≠ 0 := fun c o => ne c (by simp [hy, o])
  let y' : aux_sym_10374 g M → E := algebraMap L E ∘ y
  have aux_sym_8200 : ∏ c, y' (χ c) ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => (map_ne_zero (algebraMap L E)).2 (aux_sym_1030 c)
  have key := aux_lem_2919 _ _ _ _ _ _ Y Sum.inr Sum.inl
    ((Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul cα cα).trans b₁)) (h_step_24808.trans (le_trans (by nlinarith) b₂))
    (aux_lem_2984 X fib hr aux_sym_6589) (fun j => aux_lem_13242 X fib (decay χ hχ) (by positivity) hd hr aux_sym_6589 j)
    E (algebraMap E ℂ) ((∏ c, y' (χ c)) • w ^ (4 * 4 ^ g)) (fun q => (y' ^ N) q.1 * y' q.2)
    (Y.value s ξ) ⟨s, ξ, hd ▸ hξ, 1, one_ne_zero, (one_smul _ _).symm⟩
    (ρ ^ Fintype.card (aux_sym_6119 (Fin g) 2) * ((n : ℂ) ^ 4 * ρ ^ (4 * k)) ^ 4 ^ g) (ρ ^ (N + 1))
    (mul_ne_zero (pow_ne_zero _ hρ) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) (pow_ne_zero _ hρ))))
    (funext fun j => by
      simp only [aux_sym_6589, complexProdDef_3, Function.comp_apply, Sum.elim_inl, h₀, h₁, hy, hw, Pi.smul_apply, Pi.pow_apply,
        smul_eq_mul, map_mul, map_prod, map_pow, y', hi, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ]
      ring)
    (funext fun q => by
      simp only [aux_sym_6589, complexProdDef_3, Function.comp_apply, Sum.elim_inr, h₀, hy, Pi.smul_apply, smul_eq_mul, map_mul,
        Pi.pow_apply, map_pow, y', hi]
      ring)
  rw [logHeight_smul_eq_logHeight _ aux_sym_8200, logHeight_pow] at key
  have up := AuxNs2315.le_of_number_field_lem (y' ^ N) y'
  rw [logHeight_pow] at up
  have m : (0 : ℝ) < finrank L E := Nat.cast_pos.2 finrank_pos
  have d : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have f : (finrank ℚ E : ℝ) = finrank ℚ L * finrank L E := by rw [← finrank_mul_finrank ℚ L E, Nat.cast_mul]
  have hy' : logHeight y' = finrank L E * logHeight y := by
    have := aux_sym_9224.aux_sym_4554.finrank_of_ring_hom_lem (algebraMap L E) y
    rw [f, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  have aux_sym_3331 : (N : ℝ) + 1 = 4 ^ g * (4 * k + 1) := by exact_mod_cast hN1.symm
  have aux_sym_3383 : (auxDef_629 (auxDef_23 (G (g + M + A)) N) : ℝ) ≤ G' (g + M + k + A) := by
    exact_mod_cast (aux_le_lem_9153 hG.1 M0 hk hN1).trans (hG.2 _)
  have e1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have P0 : 0 ≤ (finrank L E : ℝ) * logHeight y := mul_nonneg m.le (logHeight_nonneg y)
  have A1 : (N : ℝ) * (finrank L E * logHeight y) + finrank L E * logHeight y =
      4 ^ g * (4 * k + 1) * (finrank L E * logHeight y) := by rw [← aux_sym_3331]; ring
  have A2 : (auxDef_629 (auxDef_23 (G (g + M + A)) N) : ℝ) * (finrank ℚ L * finrank L E) ≤
      G' (g + M + k + A) * (finrank ℚ L * finrank L E) := mul_le_mul_of_nonneg_right aux_sym_3383 (by positivity)
  have aux_sym_8971 : (G' (g + M + k + A) : ℝ) * (finrank ℚ L * finrank L E) ≤
      4 * 4 ^ g * (G' (g + M + k + A) * (finrank ℚ L * finrank L E)) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have aux_sym_705 : 0 ≤ 3 * 4 ^ g * ((finrank L E : ℝ) * logHeight y) := by positivity
  rw [hy'] at up
  rw [f] at key
  push_cast at key
  rw [numberFieldFinrankDef_41, div_le_iff₀ m]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 * 4 ^ g)
  linarith

end aux_sym_5167.aux_sym_6953.AuxNs6656
