module
public import Proofs.WittVector.WittMvpolyFinrank
public import Foundations.MvPolynomial.MvpolyPolyEnnrealEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs27
open scoped ENNReal

theorem prod_eq_of_ennreal_nnreal_lem (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    ennrealFinsuppSumDef p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ aux_sym_10461 p v)⁻¹ := by
  rw [← aux_sym_6310.sum_prod_eq_of_ennreal_lem]
  unfold ennrealFinsuppSumDef
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem ne_zero_of_prime_ennreal_lem (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    ennrealFinsuppSumDef p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      ennrealFinsuppSumDef p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [prod_eq_of_ennreal_nnreal_lem]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : aux_sym_10461 p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def ennrealNnrealDef_6 (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem aux_eq_lem_3087 {N : ℕ} (hN : N ≠ 0) : ennrealNnrealDef_6 N ^ N = 2⁻¹ := by
  unfold ennrealNnrealDef_6
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem aux_lt_lem_138 (N : ℕ) : 0 < ennrealNnrealDef_6 N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem aux_lt_lem_972 {N : ℕ} (hN : N ≠ 0) : ennrealNnrealDef_6 N < 1 := by
  by_contra h
  have h1 : 1 ≤ ennrealNnrealDef_6 N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [aux_eq_lem_3087 hN] at h1
  exact absurd h1 (by norm_num)

end aux_sym_5167.aux_sym_10678.AuxNs27

theorem aux_sym_5167.aux_sym_10678.AuxNs27.prime_lem_7 : ∀ (p : ℕ) [Fact p.Prime], aux_sym_5167.aux_sym_10678.AuxNs27.ennrealDef_4 p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := aux_sym_5167.aux_sym_10678.AuxNs27.aux_lt_lem_972 hN
  exact ⟨_, aux_sym_5167.aux_sym_10678.AuxNs27.aux_lt_lem_138 _, hx, aux_sym_5167.aux_sym_10678.AuxNs27.aux_eq_lem_3087 hN,
    aux_sym_5167.aux_sym_10678.AuxNs27.ne_zero_of_prime_ennreal_lem p hx⟩
