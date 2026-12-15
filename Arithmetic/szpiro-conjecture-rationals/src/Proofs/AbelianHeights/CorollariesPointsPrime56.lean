module

public import Proofs.AbelianHeights.CorollariesNormIff

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

private abbrev primeDef_56 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

private theorem abelian_heights_eq_of_prime_lem_50 (p : ℕ) [Fact p.Prime] :
    (primeDef_56.baseChange ℤ_[p]).Δ = ((-11 ^ 5 : ℤ) : ℤ_[p]) := by
  simp [baseChange, Δ, b₂, b₄, b₆, b₈]
  norm_num

private theorem abelian_heights_eq_of_prime_lem_6 (p : ℕ) [Fact p.Prime] :
    (primeDef_56.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
  simp [baseChange, c₄, b₂, b₄]
  norm_num

private theorem abelian_heights_prop_of_prime_lem_20 (p : ℕ) [hp : Fact p.Prime] (h : p ≠ 11) :
    IsAbsEqZeroPred26 (primeDef_56.baseChange ℤ_[p]) (.val_fld_2236 0) := by
  refine ⟨by simp, ?_, Or.inl rfl⟩
  rw [abelian_heights_eq_of_prime_lem_50, zero_add, pow_one, ← PadicInt.norm_lt_one_iff_dvd,
    PadicInt.norm_int_lt_one_iff_dvd, dvd_neg]
  intro hd
  exact h ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).1
    (hp.out.dvd_of_dvd_pow (n := 5) (by exact_mod_cast hd)))

private theorem abelian_heights_prop_of_prime_lem_56 [Fact (Nat.Prime 11)] :
    IsAbsEqZeroPred26 (primeDef_56.baseChange ℤ_[11]) (.val_fld_2236 5) := by
  refine ⟨?_, ?_, Or.inr ?_⟩
  · rw [abelian_heights_eq_of_prime_lem_50, PadicInt.pow_p_dvd_int_iff]
    exact ⟨-1, by norm_num⟩
  · rw [abelian_heights_eq_of_prime_lem_50, PadicInt.pow_p_dvd_int_iff]
    norm_num
  · rw [abelian_heights_eq_of_prime_lem_6, ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]
    norm_num

private theorem abelian_heights_eq_of_prime_lem_40 [Fact (Nat.Prime 11)] :
    (primeDef_56.baseChange ℤ_[11]).baseChange ℚ_[11] = ⟨0, -1, 1, -10, -20⟩ := by
  ext <;> simp [baseChange] <;> rfl

section Points

variable {F : Type*} [Field F] [CharZero F] {W : WeierstrassCurve F}

private theorem abelian_heights_prop_lem_196 (hW : W = ⟨0, -1, 1, -10, -20⟩) :
    W.toAffine.Nonsingular 5 5 := by
  subst hW
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num

variable [DecidableEq F]

private theorem abelian_heights_eq_zero_lem_232 (hW : W = ⟨0, -1, 1, -10, -20⟩) :
    5 • Affine.Point.some 5 5 (abelian_heights_prop_lem_196 hW) = 0 := by
  subst hW
  have hQ : (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.Nonsingular 16 (-61) := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    norm_num
  have hy₁ : (5 : F) ≠ (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.negY 5 5 := by
    simp [Affine.negY]
    norm_num
  have hy₂ : (-61 : F) ≠ (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.negY 16 (-61) := by
    simp [Affine.negY]
    norm_num
  have h₂ : Affine.Point.some 5 5 (abelian_heights_prop_lem_196 rfl) +
      Affine.Point.some 5 5 (abelian_heights_prop_lem_196 rfl) = Affine.Point.some 16 (-61) hQ := by
    rw [Affine.Point.add_self_of_Y_ne hy₁, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy₁]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
    norm_num
  have h₄ : Affine.Point.some 16 (-61) hQ + .some 16 (-61) hQ =
      -Affine.Point.some 5 5 (abelian_heights_prop_lem_196 rfl) := by
    rw [Affine.Point.add_self_of_Y_ne hy₂, Affine.Point.neg_some, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy₂]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
    norm_num
  set P := Affine.Point.some 5 5 (abelian_heights_prop_lem_196 (F := F) rfl)
  have h₅ : 5 • P = (P + P) + (P + P) + P := by abel
  rw [h₅, h₂, h₄, neg_add_cancel]

end Points

private theorem abelian_heights_prop_of_prime_lem [Fact (Nat.Prime 11)] :
    IsNormIffPred (primeDef_56.baseChange ℤ_[11]) 5 5 := by
  have hdvd (n : ℕ) (h : 11 ∣ n) : ‖(n : ℚ_[11])‖ < 1 := Padic.norm_natCast_lt_one_iff.2 h
  have h_step_hyp_48100 : ((10 : ℤ_[11]) : ℚ_[11]) = 10 := PadicInt.coe_natCast 10
  refine ⟨by simpa using Padic.norm_int_le_one (p := 11) 5, ?_, ?_⟩
  · convert hdvd 11 dvd_rfl using 2
    simp [baseChange]
    norm_num
  · rw [← norm_neg]
    convert hdvd 55 (by norm_num) using 2
    simp [baseChange, h_step_hyp_48100]
    norm_num

private theorem abelian_heights_eq_of_prime_lem_46 [Fact (Nat.Prime 11)] (hclosed : IsPrimeNeZeroPred4)
    (coreArithmeticDef_2740 : IsPrimeLePred2) : localIndex (primeDef_56.baseChange ℤ_[11]) = 5 := by
  classical
  obtain ⟨h₁, h₅⟩ := coreArithmeticDef_2740 11 _ 5 abelian_heights_prop_of_prime_lem_56
  set W := primeDef_56.baseChange ℤ_[11]
  set H := AddSubgroup.closure (nonsingularPoints W)
  have hΔ : W.Δ ≠ 0 := by simp [W, abelian_heights_eq_of_prime_lem_50]
  set P := Affine.Point.some 5 5 (abelian_heights_prop_lem_196 abelian_heights_eq_of_prime_lem_40)
  have hP : P ∉ H := by
    rw [← SetLike.mem_coe, hclosed 11 W hΔ,
      abelian_heights_iff_lem_34 W (abelian_heights_prop_lem_196 abelian_heights_eq_of_prime_lem_40)]
    exact not_not.2 abelian_heights_prop_of_prime_lem
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h_step_hyp_30152 : addOrderOf (P : _ ⧸ H) = 5 := by
    apply addOrderOf_eq_prime
    · rw [← QuotientAddGroup.mk_nsmul, abelian_heights_eq_zero_lem_232 abelian_heights_eq_of_prime_lem_40,
        QuotientAddGroup.mk_zero]
    · rwa [Ne, QuotientAddGroup.eq_zero_iff]
  have hdvd : 5 ∣ localIndex W := h_step_hyp_30152 ▸ addOrderOf_dvd_natCard _
  have := Nat.le_of_dvd h₁ hdvd
  simp only [le_max_iff] at h₅
  omega

theorem prime_eq_lem_92 : IsAbelianHeightsEqPred982 := by
  intro hclosed coreArithmeticDef_2740
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have coeff_ne_zero_of_val_lem (p : ℕ) [Fact p.Prime] (h : p ≠ 11) :
      localIndex (primeDef_56.baseChange ℤ_[p]) = 1 := by
    have := coreArithmeticDef_2740 p _ 0 (abelian_heights_prop_of_prime_lem_20 p h)
    simp only [le_max_iff] at this
    omega
  unfold IsAbelianHeightsEqPred58 tamagawaProduct
  rw [finprod_eq_single _ ⟨11, by norm_num⟩]
  · exact abelian_heights_eq_of_prime_lem_46 hclosed coreArithmeticDef_2740
  · rintro ⟨q, hq⟩ h_step_hyp_13484
    have : Fact q.Prime := ⟨hq⟩
    exact coeff_ne_zero_of_val_lem q fun h => h_step_hyp_13484 (Subtype.ext h)

end Corollaries
