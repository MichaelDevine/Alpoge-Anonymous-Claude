module

public import Proofs.Weierstrass.WeierstrassPrimeNorm

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

private abbrev weierstrassDef_15 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

private theorem aux_eq_lem_12360 (p : ℕ) [Fact p.Prime] :
    (weierstrassDef_15.baseChange ℤ_[p]).Δ = ((-11 ^ 5 : ℤ) : ℤ_[p]) := by
  simp [baseChange, Δ, b₂, b₄, b₆, b₈]
  norm_num

private theorem aux_eq_lem_3514 (p : ℕ) [Fact p.Prime] :
    (weierstrassDef_15.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
  simp [baseChange, c₄, b₂, b₄]
  norm_num

private theorem of_prime_lem_81 (p : ℕ) [hp : Fact p.Prime] (h : p ≠ 11) :
    weierstrassDef_58 (weierstrassDef_15.baseChange ℤ_[p]) (.ctor_4 0) := by
  refine ⟨by simp, ?_, Or.inl rfl⟩
  rw [aux_eq_lem_12360, zero_add, pow_one, ← PadicInt.norm_lt_one_iff_dvd,
    PadicInt.norm_int_lt_one_iff_dvd, dvd_neg]
  intro hd
  exact h ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).1
    (hp.out.dvd_of_dvd_pow (n := 5) (by exact_mod_cast hd)))

private theorem of_prime_lem_168 [Fact (Nat.Prime 11)] :
    weierstrassDef_58 (weierstrassDef_15.baseChange ℤ_[11]) (.ctor_4 5) := by
  refine ⟨?_, ?_, Or.inr ?_⟩
  · rw [aux_eq_lem_12360, PadicInt.pow_p_dvd_int_iff]
    exact ⟨-1, by norm_num⟩
  · rw [aux_eq_lem_12360, PadicInt.pow_p_dvd_int_iff]
    norm_num
  · rw [aux_eq_lem_3514, ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]
    norm_num

private theorem eq_of_prime_lem_87 [Fact (Nat.Prime 11)] :
    (weierstrassDef_15.baseChange ℤ_[11]).baseChange ℚ_[11] = ⟨0, -1, 1, -10, -20⟩ := by
  ext <;> simp [baseChange] <;> rfl

section Points

variable {F : Type*} [Field F] [CharZero F] {W : WeierstrassCurve F}

private theorem aux_lem_8978 (hW : W = ⟨0, -1, 1, -10, -20⟩) :
    W.toAffine.Nonsingular 5 5 := by
  subst hW
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num

variable [DecidableEq F]

private theorem aux_eq_zero_lem_2004 (hW : W = ⟨0, -1, 1, -10, -20⟩) :
    5 • Affine.Point.some 5 5 (aux_lem_8978 hW) = 0 := by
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
  have h₂ : Affine.Point.some 5 5 (aux_lem_8978 rfl) +
      Affine.Point.some 5 5 (aux_lem_8978 rfl) = Affine.Point.some 16 (-61) hQ := by
    rw [Affine.Point.add_self_of_Y_ne hy₁, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy₁]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
    norm_num
  have h₄ : Affine.Point.some 16 (-61) hQ + .some 16 (-61) hQ =
      -Affine.Point.some 5 5 (aux_lem_8978 rfl) := by
    rw [Affine.Point.add_self_of_Y_ne hy₂, Affine.Point.neg_some, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy₂]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
    norm_num
  set P := Affine.Point.some 5 5 (aux_lem_8978 (F := F) rfl)
  have h₅ : 5 • P = (P + P) + (P + P) + P := by abel
  rw [h₅, h₂, h₄, neg_add_cancel]

end Points

private theorem of_prime_lem_30 [Fact (Nat.Prime 11)] :
    weierstrassNormDef (weierstrassDef_15.baseChange ℤ_[11]) 5 5 := by
  have hdvd (n : ℕ) (h : 11 ∣ n) : ‖(n : ℚ_[11])‖ < 1 := Padic.norm_natCast_lt_one_iff.2 h
  have h_step_42554 : ((10 : ℤ_[11]) : ℚ_[11]) = 10 := PadicInt.coe_natCast 10
  refine ⟨by simpa using Padic.norm_int_le_one (p := 11) 5, ?_, ?_⟩
  · convert hdvd 11 dvd_rfl using 2
    simp [baseChange]
    norm_num
  · rw [← norm_neg]
    convert hdvd 55 (by norm_num) using 2
    simp [baseChange, h_step_42554]
    norm_num

private theorem eq_of_prime_lem_104 [Fact (Nat.Prime 11)] (hclosed : weierstrassPrimeDef_11)
    (aux_sym_10268 : weierstrassPrimeDef_2) : auxDef_1900 (weierstrassDef_15.baseChange ℤ_[11]) = 5 := by
  classical
  obtain ⟨h₁, h₅⟩ := aux_sym_10268 11 _ 5 of_prime_lem_168
  set W := weierstrassDef_15.baseChange ℤ_[11]
  set H := AddSubgroup.closure (nonsingularPoints_2 W)
  have hΔ : W.Δ ≠ 0 := by simp [W, aux_eq_lem_12360]
  set P := Affine.Point.some 5 5 (aux_lem_8978 eq_of_prime_lem_87)
  have hP : P ∉ H := by
    rw [← SetLike.mem_coe, hclosed 11 W hΔ,
      iff_of_weierstrass_lem_3 W (aux_lem_8978 eq_of_prime_lem_87)]
    exact not_not.2 of_prime_lem_30
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h_step_26621 : addOrderOf (P : _ ⧸ H) = 5 := by
    apply addOrderOf_eq_prime
    · rw [← QuotientAddGroup.mk_nsmul, aux_eq_zero_lem_2004 eq_of_prime_lem_87,
        QuotientAddGroup.mk_zero]
    · rwa [Ne, QuotientAddGroup.eq_zero_iff]
  have hdvd : 5 ∣ auxDef_1900 W := h_step_26621 ▸ addOrderOf_dvd_natCard _
  have := Nat.le_of_dvd h₁ hdvd
  simp only [le_max_iff] at h₅
  omega

theorem aux_lem_10485 : auxDef_11937 := by
  intro hclosed aux_sym_10268
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have aux_sym_8036 (p : ℕ) [Fact p.Prime] (h : p ≠ 11) :
      auxDef_1900 (weierstrassDef_15.baseChange ℤ_[p]) = 1 := by
    have := aux_sym_10268 p _ 0 (of_prime_lem_81 p h)
    simp only [le_max_iff] at this
    omega
  unfold weierstrassDef_6 tamagawaProduct_2
  rw [finprod_eq_single _ ⟨11, by norm_num⟩]
  · exact eq_of_prime_lem_104 hclosed aux_sym_10268
  · rintro ⟨q, hq⟩ h_step_11880
    have : Fact q.Prime := ⟨hq⟩
    exact aux_sym_8036 q fun h => h_step_11880 (Subtype.ext h)

end AuxNs3019
