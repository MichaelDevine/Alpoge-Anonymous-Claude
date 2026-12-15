module
public import Proofs.CoreArithmetic.FieldMatrixMatrix244
public import Proofs.PolynomialRings.FieldIdealPrimeNe

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {L : Type} [Field L] [NumberField L] {P : Nat.Primes}

theorem ideal_prime_eq_lem_4 (P : Nat.Primes) : Prime ((P : ℕ) : ℤ) :=
  Nat.prime_iff_prime_int.mp P.2

instance h_step_hyp_54342 (P : Nat.Primes) : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (ideal_prime_eq_lem_4 P).irreducible

theorem ideal_iff_of_prime_lem_8 (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime] :
    𝔔.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ↔ ((P : ℕ) : 𝓞 L) ∈ 𝔔 := by
  rw [Ideal.liesOver_span_iff ‹𝔔.IsPrime›.ne_top (ideal_prime_eq_lem_4 P)]
  simp

theorem artin_galois_eq_of_ideal_prime_lem_18 (hP : CoreArithmeticNs3170 L P) (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime]
    (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.ramificationIdx ℤ = 1 := by
  haveI : Algebra.IsUnramifiedAt ℤ 𝔔 :=
    (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) (ideal_prime_eq_lem_4 P)).mp hP 𝔔 inferInstance
      (by simpa using h)
  exact Ideal.ramificationIdx_eq_one 𝔔 ℤ

theorem ideal_prod_mem_lem_6 (hP : CoreArithmeticNs3170 L P) :
    Ideal.span {((P : ℕ) : 𝓞 L)} = ∏ 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L), 𝔔 := by
  have coeff_ne_zero_of_val_lem : Ideal.span {((P : ℕ) : ℤ)} ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using (ideal_prime_eq_lem_4 P).ne_zero
  have mvpoly_poly_coeff_eq_lem_106 := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) coeff_ne_zero_of_val_lem
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at mvpoly_poly_coeff_eq_lem_106
  rw [mvpoly_poly_coeff_eq_lem_106]
  refine Finset.prod_congr rfl fun 𝔔 h_prime_hyp_20 => ?_
  have h_mem_hyp_3840 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using h_prime_hyp_20
  haveI := h_mem_hyp_3840.1
  haveI := h_mem_hyp_3840.2
  rw [artin_galois_eq_of_ideal_prime_lem_18 hP 𝔔 ((ideal_iff_of_prime_lem_8 𝔔).mp h_mem_hyp_3840.2), pow_one]

theorem ideal_prime_mem_lem_20 (𝔔 : Ideal (𝓞 L)) [h_prime_hyp_20 : 𝔔.IsPrime] (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.IsMaximal :=
  h_prime_hyp_20.isMaximal fun hb => Nat.cast_ne_zero.mpr P.2.ne_zero (Ideal.mem_bot.mp (hb ▸ h))

theorem artin_galois_prop_of_ideal_prime_lem_16 (hP : CoreArithmeticNs3170 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_step_hyp_63464 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := by
  intro h2
  haveI : 𝔓.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) := (ideal_iff_of_prime_lem_8 𝔓).mpr h_step_hyp_63464
  have coeff_ne_zero_of_val_lem : Ideal.span {((P : ℕ) : ℤ)} ≠ ⊥ := by simpa using (ideal_prime_eq_lem_4 P).ne_zero
  have he := Ideal.ramificationIdx'_eq_ramificationIdx (p := Ideal.span {((P : ℕ) : ℤ)}) (q := 𝔓) coeff_ne_zero_of_val_lem
  rw [artin_galois_eq_of_ideal_prime_lem_18 hP 𝔓 h_step_hyp_63464] at he
  have mvpoly_poly_coeff_eq_lem_106 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) = Ideal.span {((P : ℕ) : 𝓞 L)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hle : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ 𝔓 := by
    rw [mvpoly_poly_coeff_eq_lem_106, Ideal.span_le, Set.singleton_subset_iff]
    exact h_step_hyp_63464
  have h_sum_hyp_116 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ 𝔓 ^ 2 := by
    rw [mvpoly_poly_coeff_eq_lem_106, Ideal.span_le, Set.singleton_subset_iff]
    exact h2
  exact (Ideal.ramificationIdx'_ne_one_iff hle).mpr h_sum_hyp_116 he

theorem ideal_mem_of_prime_lem_8 (hP : CoreArithmeticNs3170 L P) (N : ℕ) (a : 𝓞 L)
    (ha : ∀ 𝔔 : Ideal (𝓞 L), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → a ∈ 𝔔 ^ N) :
    a ∈ Ideal.span {((P : ℕ) : 𝓞 L) ^ N} := by
  classical
  rw [← Ideal.span_singleton_pow, ideal_prod_mem_lem_6 hP, ← Finset.prod_pow,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp only [Submodule.mem_iInf]
    intro 𝔔 h_prime_hyp_20
    have h_mem_hyp_3840 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using h_prime_hyp_20
    haveI := h_mem_hyp_3840.1
    exact ha 𝔔 h_mem_hyp_3840.1 ((ideal_iff_of_prime_lem_8 𝔔).mp h_mem_hyp_3840.2)
  · intro 𝔔 h_prime_hyp_20 h_step_hyp_2432 h_mem_hyp_3840 coeff_ne_zero_of_val_lem
    have h1 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using h_prime_hyp_20
    have h2 : h_step_hyp_2432 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using h_mem_hyp_3840
    haveI := h1.1
    haveI := h2.1
    haveI := ideal_prime_mem_lem_20 𝔔 ((ideal_iff_of_prime_lem_8 𝔔).mp h1.2)
    haveI := ideal_prime_mem_lem_20 h_step_hyp_2432 ((ideal_iff_of_prime_lem_8 h_step_hyp_2432).mp h2.2)
    exact (Ideal.isCoprime_of_isMaximal coeff_ne_zero_of_val_lem).pow

theorem ideal_prime_ne_lem_2 (hP : CoreArithmeticNs3170 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_step_hyp_63464 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ ε : ℕ → 𝓞 L, IsIdealMemPred8 P ε ∧ (∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N) ∧
      ∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N := by
  choose ε prop_fld_734 hε0 using fun N => ideal_prime_ne_lem_24 (L := L) P.2 𝔓 h_step_hyp_63464 N
  refine ⟨ε, fun N => ⟨?_, ?_⟩, prop_fld_734, hε0⟩
  · refine ideal_mem_of_prime_lem_8 hP N _ fun 𝔔 h_prime_hyp_20 h_step_hyp_21724 => ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | coeff_ne_zero_of_val_lem
    · rw [show ε N * ε N - ε N = (ε N - 1) * ε N by ring]
      exact Ideal.mul_mem_right _ _ (prop_fld_734 N)
    · rw [show ε N * ε N - ε N = ε N * (ε N - 1) by ring]
      exact Ideal.mul_mem_right _ _ (hε0 N 𝔔 h_prime_hyp_20 h_step_hyp_21724 coeff_ne_zero_of_val_lem)
  · refine ideal_mem_of_prime_lem_8 hP N _ fun 𝔔 h_prime_hyp_20 h_step_hyp_21724 => ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | coeff_ne_zero_of_val_lem
    · rw [show ε (N + 1) - ε N = (ε (N + 1) - 1) - (ε N - 1) by ring]
      exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (prop_fld_734 (N + 1))) (prop_fld_734 N)
    · exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (hε0 (N + 1) 𝔔 h_prime_hyp_20 h_step_hyp_21724 coeff_ne_zero_of_val_lem))
        (hε0 N 𝔔 h_prime_hyp_20 h_step_hyp_21724 coeff_ne_zero_of_val_lem)

theorem core_arithmetic_exists_lem_704 (hP : CoreArithmeticNs3170 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_step_hyp_63464 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ val : 𝓞 L → ℕ, (∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) ∧ val ((P : ℕ) : 𝓞 L) = 1 := by
  classical
  have hex : ∀ a : 𝓞 L, a ≠ 0 → ∃ n, a ∉ 𝔓 ^ (n + 1) := by
    intro a ha
    by_contra core_arithmetic_eq_lem_7230
    push_neg at core_arithmetic_eq_lem_7230
    apply ha
    have hmem : a ∈ ⨅ i : ℕ, 𝔓 ^ i := by
      rw [Submodule.mem_iInf]
      intro i
      cases i with
      | zero => simp
      | succ n => exact core_arithmetic_eq_lem_7230 n
    have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := 𝔓) ‹𝔓.IsPrime›.ne_top
    exact Ideal.mem_bot.mp (hbot ▸ hmem)
  have key : ∀ (a : 𝓞 L) (ha : a ≠ 0) (n : ℕ), a ∈ 𝔓 ^ n ↔ n ≤ Nat.find (hex a ha) := by
    intro a ha n
    constructor
    · intro hn
      by_contra hlt
      push_neg at hlt
      exact Nat.find_spec (hex a ha) (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hlt) hn)
    · intro hn
      cases n with
      | zero => simp
      | succ m => exact not_not.mp (Nat.find_min (hex a ha) (show m < Nat.find (hex a ha) by omega))
  have hP0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr P.2.ne_zero
  refine ⟨fun a => if ha : a ≠ 0 then Nat.find (hex a ha) else 0, fun a ha n => ?_, ?_⟩
  · dsimp only
    rw [dif_pos ha]
    exact key a ha n
  · dsimp only
    rw [dif_pos hP0]
    have h1 := (key _ hP0 1).mp (by simpa using h_step_hyp_63464)
    have h2 := mt (key _ hP0 2).mpr (artin_galois_prop_of_ideal_prime_lem_16 hP 𝔓 h_step_hyp_63464)
    omega

theorem card_lt_of_ideal_prime_lem (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_step_hyp_63464 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    0 < idealNormIdealIdealDef L P 𝔓 ∧ Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ idealNormIdealIdealDef L P 𝔓 := by
  haveI : 𝔓.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) := (ideal_iff_of_prime_lem_8 𝔓).mpr h_step_hyp_63464
  have hN := Ideal.natAbs_pow_inertiaDeg ((P : ℕ) : ℤ) 𝔓
  rw [Int.natAbs_natCast] at hN
  have hf : idealNormIdealIdealDef L P 𝔓 = 𝔓.inertiaDeg ℤ := by
    unfold idealNormIdealIdealDef
    rw [← hN, Nat.log_pow P.2.one_lt]
  have hcard : Nat.card (𝓞 L ⧸ 𝔓) = Ideal.absNorm 𝔓 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact Ideal.inertiaDeg_pos 𝔓 ℤ
  · rw [hcard, hf, hN]

end AnalyticZeroFree.Field
