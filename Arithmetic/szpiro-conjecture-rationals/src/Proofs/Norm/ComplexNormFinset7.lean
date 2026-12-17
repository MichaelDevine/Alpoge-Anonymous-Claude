module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries7

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace AuxNs3462

open Complex EisensteinSeries

def auxDef_1865 (M : ℕ) (c : ℤ) : Prop := c ≡ 1 [ZMOD M] ∨ c ≡ -1 [ZMOD M]

instance (M : ℕ) : DecidablePred (auxDef_1865 M) := fun _ ↦ by
  unfold auxDef_1865; infer_instance

lemma aux_iff_lem_382 (M : ℕ) (c : ℤ) : auxDef_1865 M (-c) ↔ auxDef_1865 M c := by
  unfold auxDef_1865
  constructor
  · rintro (h | h)
    · right; simpa using h.neg
    · left; simpa using h.neg
  · rintro (h | h)
    · right; simpa using h.neg
    · left; simpa using h.neg

lemma aux_lem_18638 {M : ℕ} (hM : 2 ≤ M) : ¬ auxDef_1865 M 0 := by
  unfold auxDef_1865
  rintro (h | h)
  · have := Int.ModEq.dvd h
    have h1 : (M : ℤ) ∣ 1 := by simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h1
    omega
  · have := Int.ModEq.dvd h
    have h1 : (M : ℤ) ∣ 1 := by simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h1
    omega

def coeff (M n : ℕ) : ℤ :=
  ∑ x ∈ n.divisorsAntidiagonal, if auxDef_1865 M x.1 then (x.2 : ℤ) ^ 3 else 0

noncomputable def term (M : ℕ) (q : ℂ) (x : ℕ+ × ℕ+) : ℂ :=
  if auxDef_1865 M (x.1 : ℕ) then (x.2 : ℂ) ^ 3 * q ^ ((x.1 : ℕ) * x.2) else 0

lemma of_complex_lem_842 (M : ℕ) {q : ℂ} (hq : ‖q‖ < 1) : Summable (term M q) := by
  have h := (summable_prod_mul_pow 3 hq).indicator {x : ℕ+ × ℕ+ | auxDef_1865 M (x.1 : ℕ)}
  refine h.congr fun x ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, term]

lemma complex_coeff_of_norm_lem (M : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (coeff M n : ℂ) * q ^ n) (∑' x, term M q x) := by
  have h1 := sigmaAntidiagonalEquivProd.hasSum_iff.mpr (of_complex_lem_842 M hq).hasSum
  have h2 : HasSum (fun n : ℕ+ ↦ (coeff M n : ℂ) * q ^ (n : ℕ)) (∑' x, term M q x) := by
    refine h1.sigma fun n ↦ ?_
    convert hasSum_fintype _ using 1
    have e : ∀ b : (n : ℕ).divisorsAntidiagonal, (term M q ∘ sigmaAntidiagonalEquivProd) ⟨n, b⟩ =
        (fun x : ℕ × ℕ ↦ if auxDef_1865 M (x.1 : ℕ) then (x.2 : ℂ) ^ 3 * q ^ (x.1 * x.2)
          else 0) b.1 := fun b ↦ rfl
    rw [Fintype.sum_congr _ _ e, Finset.univ_eq_attach]
    erw [Finset.sum_attach ((n : ℕ).divisorsAntidiagonal)
      (fun x : ℕ × ℕ ↦ if auxDef_1865 M (x.1 : ℕ) then (x.2 : ℂ) ^ 3 * q ^ (x.1 * x.2) else 0)]
    simp only [coeff, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
    split_ifs <;> simp
  have h3 : ∀ n ∉ Set.range ((↑) : ℕ+ → ℕ), (coeff M n : ℂ) * q ^ n = 0 := by
    intro n hn
    have : n = 0 := by
      by_contra h
      exact hn ⟨⟨n, Nat.pos_of_ne_zero h⟩, rfl⟩
    subst this
    simp [coeff]
  exact (PNat.coe_injective.hasSum_iff h3).mp h2

lemma complex_sum_eq_lem_28 (τ : ℍ) (c : ℕ+) :
    ∑' d : ℤ, eisSummand 4 ![((c : ℕ) : ℤ), d] τ = (-2 * π * Complex.I) ^ 4 / 6 *
      ∑' m : ℕ+, (m : ℂ) ^ 3 * Function.Periodic.qParam 1 τ ^ ((c : ℕ) * m) := by
  have H := qExpansion_identity_pnat (k := 3) (by norm_num) ⟨c * τ, by simpa using τ.2⟩
  have aux_sym_10106 : ((Nat.factorial 3 : ℕ) : ℂ) = 6 := by norm_num [Nat.factorial]
  have hq (m : ℕ) : cexp (2 * π * Complex.I * (c * τ)) ^ m = Function.Periodic.qParam 1 τ ^ ((c : ℕ) * m) := by
    rw [pow_mul, Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [aux_sym_10106] at H
  convert H using 1
  · refine tsum_congr fun d ↦ ?_
    simp [eisSummand]
  · simp [hq]

noncomputable def complexSumDef_50 (M : ℕ) (τ : ℍ) (c : ℤ) : ℂ :=
  if auxDef_1865 M c then ∑' d : ℤ, eisSummand 4 ![c, d] τ else 0

lemma complex_sum_eq_lem_48 {M : ℕ} (hM : 2 ≤ M) (τ : ℍ) :
    complexSumDef_20 M τ = 2 * ((-2 * π * Complex.I) ^ 4 / 6) *
      ∑' x, term M (Function.Periodic.qParam 1 τ) x := by
  set S : Set (ℤ × ℤ) := {x | auxDef_1865 M x.1}
  have hs : Summable fun x : ℤ × ℤ ↦ S.indicator (fun y ↦ eisSummand 4 ![y.1, y.2] τ) x := by
    simpa using (summable_prod_eisSummand (k := 4) (by norm_num) τ).indicator S
  have aux_sym_10077 (c : ℤ) : ∑' d : ℤ, S.indicator (fun y ↦ eisSummand 4 ![y.1, y.2] τ) (c, d) =
      complexSumDef_50 M τ c := by
    by_cases hc : auxDef_1865 M c <;> simp [S, complexSumDef_50, hc]
  have h1 : complexSumDef_20 M τ =
      ∑' x : ℤ × ℤ, S.indicator (fun y ↦ eisSummand 4 ![y.1, y.2] τ) x := by
    rw [← tsum_subtype S (fun y ↦ eisSummand 4 ![y.1, y.2] τ)]
    let e : {v : Fin 2 → ℤ // v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]} ≃ S :=
      (finTwoArrowEquiv ℤ).subtypeEquiv (q := (· ∈ S)) fun v ↦ Iff.rfl
    rw [← e.tsum_eq]
    refine tsum_congr fun v ↦ ?_
    change eisSummand 4 v.1 τ = eisSummand 4 ![v.1 0, v.1 1] τ
    congr 1
    funext i
    fin_cases i <;> rfl
  have heven : Function.Even (complexSumDef_50 M τ) := by
    intro c
    simp only [complexSumDef_50, aux_iff_lem_382]
    split_ifs
    · rw [← tsum_comp_neg]
      refine tsum_congr fun d ↦ ?_
      simp [eisSummand, ← neg_add, -neg_add_rev, Even.neg_zpow (by decide : Even (-4 : ℤ))]
    · rfl
  rw [h1, hs.tsum_prod, tsum_congr aux_sym_10077,
    tsum_int_eq_zero_add_two_mul_tsum_pnat heven (hs.prod.congr aux_sym_10077)]
  have h0 : complexSumDef_50 M τ 0 = 0 := by simp [complexSumDef_50, aux_lem_18638 hM]
  have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos (by simpa using τ.im_pos)
  rw [h0, zero_add, nsmul_eq_mul, (of_complex_lem_842 M hq).tsum_prod]
  push_cast
  rw [mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun c ↦ ?_
  by_cases hc : auxDef_1865 M ((c : ℕ) : ℤ)
  · simp [complexSumDef_50, hc, complex_sum_eq_lem_28, term]
  · simp [complexSumDef_50, hc, term]

end AuxNs3462

open AuxNs3462 in
theorem aux_lem_23748 : AuxNs3462 := by
  refine ⟨(2 * ((-2 * π * Complex.I) ^ 4 / 6))⁻¹, by simp, fun M hM ↦ ⟨coeff M, fun τ ↦ ?_⟩⟩
  have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos (by simpa using τ.im_pos)
  convert complex_coeff_of_norm_lem M hq using 1
  rw [complex_sum_eq_lem_48 (by omega) τ, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]

end AuxNs3019
