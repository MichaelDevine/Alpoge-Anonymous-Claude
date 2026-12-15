module

public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart2

@[expose] public section

namespace Corollaries

open UpperHalfPlane CongruenceSubgroup Complex
open scoped MatrixGroups ModularForm

private lemma has_sum_prop_lem_10 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : CoreArithmeticNs2810 f a)
    (τ : ℍ) : HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hs := ModularForm.hasSum_qExpansion (f := f) one_pos h1 τ
  convert hs using 3 with n
  exact (hf n).symm

private noncomputable def coreArithmeticDef_2938 (p : ℕ) (hp : 0 < p) (τ : ℍ) (j : ℕ) : ℍ :=
  UpperHalfPlane.mk ((τ + j) / p) (by
    have : (((τ : ℂ) + j) / p).im = τ.im / p := by simp [Complex.div_natCast_im]
    rw [this]; exact div_pos τ.im_pos (by exact_mod_cast hp))

private noncomputable def wittTeichmullerCoeffDef (p : ℕ) (hp : 0 < p) (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk (p * τ) (by
    have : ((p : ℂ) * τ).im = p * τ.im := by simp
    rw [this]; exact mul_pos (by exact_mod_cast hp) τ.im_pos)

private lemma core_arithmetic_eq_lem_16606 (p : ℕ) (hp : 0 < p) (τ : ℍ) (j n : ℕ) :
    Function.Periodic.qParam 1 (coreArithmeticDef_2938 p hp τ j) ^ n =
      Function.Periodic.qParam p τ ^ n * (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j := by
  simp only [Function.Periodic.qParam, coreArithmeticDef_2938, coe_mk, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma core_arithmetic_eq_lem_18072 (p : ℕ) (hp : 0 < p) (τ : ℍ) (m : ℕ) :
    Function.Periodic.qParam p τ ^ (p * m) = Function.Periodic.qParam 1 τ ^ m := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma core_arithmetic_eq_lem_2470 (p : ℕ) (hp : 0 < p) (τ : ℍ) (k : ℕ) :
    Function.Periodic.qParam 1 (wittTeichmullerCoeffDef p hp τ) ^ k = Function.Periodic.qParam 1 τ ^ (p * k) := by
  simp only [Function.Periodic.qParam, wittTeichmullerCoeffDef, coe_mk, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma sum_mem_lem_1254 (p : ℕ) (hp : 0 < p) (n : ℕ) :
    ∑ j ∈ Finset.range p, (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j =
      if p ∣ n then (p : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne'
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).mpr h]
    simp
  · have h1 : cexp (2 * Real.pi * Complex.I / p) ^ n ≠ 1 :=
      fun h' ↦ h ((hζ.pow_eq_one_iff_dvd n).mp h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm n p, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

private lemma inj_prop_lem_12 (p : ℕ) (hp : 0 < p) :
    Function.Injective (fun m : ℕ ↦ p * m) :=
  fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp h

private lemma core_arithmetic_eq_zero_lem_956 (p : ℕ) (F : ℕ → ℂ) (x : ℕ)
    (hx : x ∉ Set.range (fun m : ℕ ↦ p * m)) :
    (if p ∣ x then F x else 0) = 0 := by
  rw [ite_eq_right_iff]
  rintro ⟨c, rfl⟩
  exact absurd ⟨c, rfl⟩ hx

private lemma has_sum_sum_mem_lem_12 {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : CoreArithmeticNs2810 f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (p : ℂ) * a (p * m) * Function.Periodic.qParam 1 τ ^ m)
      (∑ j ∈ Finset.range p, f (coreArithmeticDef_2938 p hp τ j)) := by
  have hj : ∀ j ∈ Finset.range p, HasSum (fun n : ℕ ↦ (a n : ℂ) *
      (Function.Periodic.qParam p τ ^ n * (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j))
      (f (coreArithmeticDef_2938 p hp τ j)) := fun j _ ↦ by
    simpa [core_arithmetic_eq_lem_16606] using has_sum_prop_lem_10 f a hf (coreArithmeticDef_2938 p hp τ j)
  have hF : HasSum (fun n : ℕ ↦ if p ∣ n then (p : ℂ) * a n * Function.Periodic.qParam p τ ^ n
      else 0) (∑ j ∈ Finset.range p, f (coreArithmeticDef_2938 p hp τ j)) := by
    convert hasSum_sum hj using 1
    funext n
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_mem_lem_1254 p hp n]
    split_ifs <;> ring
  rw [← (inj_prop_lem_12 p hp).hasSum_iff (core_arithmetic_eq_zero_lem_956 p _)] at hF
  convert hF using 1
  funext m
  simp [core_arithmetic_eq_lem_18072 p hp]

private lemma has_sum_dvd_lem_2 {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : CoreArithmeticNs2810 f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ if p ∣ m then (a (m / p) : ℂ) * Function.Periodic.qParam 1 τ ^ m else 0)
      (f (wittTeichmullerCoeffDef p hp τ)) := by
  rw [← (inj_prop_lem_12 p hp).hasSum_iff (core_arithmetic_eq_zero_lem_956 p _)]
  convert has_sum_prop_lem_10 f a hf (wittTeichmullerCoeffDef p hp τ) using 1
  funext k
  simp [core_arithmetic_eq_lem_2470, Nat.mul_div_cancel_left k hp]

private lemma sum_mem_lem_1918 {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : CoreArithmeticNs2810 f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (τ : ℍ) :
    ∑ j ∈ Finset.range p, f (coreArithmeticDef_2938 p hp τ j) =
      p * (e * f τ - p * f (wittTeichmullerCoeffDef p hp τ)) := by
  have h2 := (((has_sum_prop_lem_10 f a hf τ).mul_left (e : ℂ)).sub
    ((has_sum_dvd_lem_2 hp f a hf τ).mul_left (p : ℂ))).mul_left (p : ℂ)
  refine (has_sum_sum_mem_lem_12 hp f a hf τ).unique ?_
  convert h2 using 1
  funext m
  rw [hrec m]
  split_ifs <;> push_cast <;> ring

private lemma core_arithmetic_eq_lem_10962 (N : ℕ) (τ : ℍ) :
    denom (matrixDetDef_74 N) τ = (N : ℂ) * τ + 1 := by
  rw [ModularGroup.denom_apply]
  simp [matrixDetDef_74]

private lemma matrix_lt_lem_98 (N : ℕ) : matrixDetDef_74 N ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [matrixDetDef_74]

private lemma core_arithmetic_eq_of_matrix_lem_118 {p K : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 (p * K)) 2) (τ : ℍ)
    (j r : ℕ) (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma0 (p * K))
    (h_eq_hyp_8270 : !![1, (j : ℤ); 0, (p : ℤ) ^ 1] * (matrixDetDef_74 (p * K) : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (r : ℤ); 0, (p : ℤ) ^ 1]) :
    f (coreArithmeticDef_2938 p hp (matrixDetDef_74 (p * K) • τ) j) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (coreArithmeticDef_2938 p hp τ r) := by
  have matrix_linear_eq_lem_8896 := congrFun (congrFun h_eq_hyp_8270 0) 0
  have h_eq_hyp_6922 := congrFun (congrFun h_eq_hyp_8270 0) 1
  have artin_galois_ne_zero_lem_828 := congrFun (congrFun h_eq_hyp_8270 1) 0
  have h_eq_hyp_3380 := congrFun (congrFun h_eq_hyp_8270 1) 1
  simp [matrixDetDef_74, Matrix.mul_apply, Fin.sum_univ_two] at matrix_linear_eq_lem_8896 h_eq_hyp_6922 artin_galois_ne_zero_lem_828 h_eq_hyp_3380
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc : (((p * K : ℕ) : ℂ) * τ + 1) ≠ 0 := by
    rw [← core_arithmetic_eq_lem_10962]; exact denom_ne_zero _ _
  have hden : ((δ 1 0 : ℤ) : ℂ) * ((τ + r) / p) + ((δ 1 1 : ℤ) : ℂ) =
      ((p * K : ℕ) : ℂ) * τ + 1 := by
    field_simp
    have h_eq_hyp_7898 : ((δ 1 0 : ℤ) : ℂ) = p * (p * K) := by exact_mod_cast artin_galois_ne_zero_lem_828.symm
    have h_eq_hyp_9470 : (p : ℂ) = (δ 1 0 : ℤ) * r + (δ 1 1 : ℤ) * p := by exact_mod_cast h_eq_hyp_3380
    push_cast
    linear_combination τ * h_eq_hyp_7898 - h_eq_hyp_9470
  have h_eq_hyp_6120 : ((δ 0 0 : ℤ) : ℂ) = 1 + j * (p * K) := by exact_mod_cast matrix_linear_eq_lem_8896.symm
  have h_eq_hyp_7820 : (j : ℂ) = (δ 0 0 : ℤ) * r + (δ 0 1 : ℤ) * p := by exact_mod_cast h_eq_hyp_6922
  have core_arithmetic_eq_lem_15176 : ((matrixDetDef_74 (p * K) • τ : ℍ) : ℂ) = τ / (((p * K : ℕ) : ℂ) * τ + 1) := by
    rw [coe_specialLinearGroup_apply]
    simp [matrixDetDef_74]
  have matrix_linear_exists_lem_288 : δ • coreArithmeticDef_2938 p hp τ r = coreArithmeticDef_2938 p hp (matrixDetDef_74 (p * K) • τ) j := by
    ext
    rw [coe_specialLinearGroup_apply]
    simp only [coreArithmeticDef_2938, coe_mk, core_arithmetic_eq_lem_15176]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    rw [hden]
    push_cast at hc ⊢
    field_simp
    have norm_le_lem_26 : (τ : ℂ) * p * K + 1 ≠ 0 := by convert hc using 1; ring
    rw [div_add' _ _ _ norm_le_lem_26, div_left_inj' norm_le_lem_26]
    linear_combination τ * h_eq_hyp_6120 - h_eq_hyp_7820
  rw [← matrix_linear_exists_lem_288, SlashInvariantForm.slash_action_eqn_SL'' f hδ, ModularGroup.denom_apply]
  simp only [coreArithmeticDef_2938, coe_mk]
  rw [hden]
  norm_cast

private lemma sum_mem_of_prime_lem_20 {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (hU : IsMatrixPrimeExistsPred14) (τ : ℍ) :
    ∑ j ∈ Finset.range p, f (coreArithmeticDef_2938 p hp.pos (matrixDetDef_74 (p * K) • τ) j) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * ∑ j ∈ Finset.range p, f (coreArithmeticDef_2938 p hp.pos τ j) := by
  obtain ⟨ρ, δ, hδ⟩ :=
    hU (p * K) p 1 hp (dvd_mul_right p K) (matrixDetDef_74 (p * K)) (matrix_lt_lem_98 _)
  have h_mem_hyp_1576 : ∀ i, δ i ∈ Gamma0 (p * K) := fun i ↦ by
    simpa using mul_mem (Gamma1_in_Gamma0 _ (hδ i).1) (matrix_lt_lem_98 (p * K))
  have hr : Finset.range p = Finset.range (p ^ 1) := by rw [pow_one]
  rw [Finset.mul_sum, hr, Finset.sum_range, Finset.sum_range,
    ← Equiv.sum_comp ρ (fun i ↦ (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (coreArithmeticDef_2938 p hp.pos τ i))]
  exact Finset.sum_congr rfl fun i _ ↦ core_arithmetic_eq_of_matrix_lem_118 hp.pos f τ i (ρ i) (δ i) (h_mem_hyp_1576 i) (hδ i).2

private lemma core_arithmetic_eq_of_prime_lem_56 {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (a : ℕ → ℤ) (hf : CoreArithmeticNs2810 f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (hU : IsMatrixPrimeExistsPred14)
    (τ : ℍ) :
    f (wittTeichmullerCoeffDef p hp.pos (matrixDetDef_74 (p * K) • τ)) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (wittTeichmullerCoeffDef p hp.pos τ) := by
  have CoreArithmeticNs3744 := sum_mem_lem_1918 hp.pos f a hf e hrec (matrixDetDef_74 (p * K) • τ)
  have E2 := sum_mem_lem_1918 hp.pos f a hf e hrec τ
  have PolynomialRingsNs606 := sum_mem_of_prime_lem_20 hp f hU τ
  have CoreArithmeticNs2568 : f (matrixDetDef_74 (p * K) • τ) = (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f τ := by
    rw [SlashInvariantForm.slash_action_eqn_SL'' f (matrix_lt_lem_98 _), core_arithmetic_eq_lem_10962]
    norm_cast
  have hp2 : (p : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  apply mul_left_cancel₀ hp2
  linear_combination CoreArithmeticNs3744 - PolynomialRingsNs606 - (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * E2 + (p : ℂ) * e * CoreArithmeticNs2568

private lemma core_arithmetic_dvd_of_prime_lem_30 {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (a : ℕ → ℤ) (hf : CoreArithmeticNs2810 f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (hU : IsMatrixPrimeExistsPred14) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] matrixDetDef_74 K = f := by
  funext σ
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd := denom_ne_zero (matrixDetDef_74 K) σ
  rw [core_arithmetic_eq_lem_10962] at hd
  have h1 : wittTeichmullerCoeffDef p hp.pos (matrixDetDef_74 (p * K) • coreArithmeticDef_2938 p hp.pos σ 0) = matrixDetDef_74 K • σ := by
    ext
    simp only [wittTeichmullerCoeffDef, coreArithmeticDef_2938, coe_mk, coe_specialLinearGroup_apply]
    simp [matrixDetDef_74]
    field_simp
  have h2 : wittTeichmullerCoeffDef p hp.pos (coreArithmeticDef_2938 p hp.pos σ 0) = σ := by
    ext
    simp only [wittTeichmullerCoeffDef, coreArithmeticDef_2938, coe_mk]
    field_simp
    simp
  have h3 : ((p * K : ℕ) : ℂ) * (coreArithmeticDef_2938 p hp.pos σ 0 : ℂ) + 1 = (K : ℂ) * σ + 1 := by
    simp only [coreArithmeticDef_2938, coe_mk]
    push_cast
    field_simp
    simp
  have h := core_arithmetic_eq_of_prime_lem_56 hp f a hf e hrec hU (coreArithmeticDef_2938 p hp.pos σ 0)
  rw [h1, h2, h3] at h
  rw [ModularForm.SL_slash_apply, h, core_arithmetic_eq_lem_10962, zpow_neg, zpow_two]
  field_simp

theorem core_arithmetic_eq_lem_25380 : IsWittSubspaceEqPred138 := by
  intro h_eq_hyp_8428 h_step_hyp_16870 hU a M p e hp hL hrec h_not_hyp_164
  obtain ⟨K, rfl⟩ := h_not_hyp_164
  obtain ⟨hM1, ⟨f, hf⟩, artin_galois_exists_of_submodule_matrix_lem⟩ := hL
  have hK : 1 ≤ K := Nat.pos_of_ne_zero (by rintro rfl; simp at hM1)
  apply artin_galois_exists_of_submodule_matrix_lem p hp (dvd_mul_right p K)
  rw [Nat.mul_div_cancel_left K hp.pos]
  refine h_eq_hyp_8428 (p * K) K f a hM1 hK hf ?_
  let S : Subgroup SL(2, ℤ) :=
    { carrier := {γ | (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f}
      one_mem' := SlashAction.slash_one _ _
      mul_mem' := fun {x y} hx hy ↦ by
        rw [Set.mem_ofPred_eq, SlashAction.slash_mul, hx, hy]
      inv_mem' := fun {x} hx ↦ by
        rw [Set.mem_ofPred_eq]
        conv_lhs => rw [← hx, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have h0 : Gamma0 (p * K) ≤ S := fun γ hγ ↦ by
    show (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have core_arithmetic_eq_lem_15176 : matrixDetDef_74 K ∈ S := core_arithmetic_dvd_of_prime_lem_30 hp f a hf e hrec hU
  have hle := sup_le h0 ((Subgroup.zpowers_le (H := S)).mpr core_arithmetic_eq_lem_15176)
  rw [h_step_hyp_16870 K p hp] at hle
  exact fun γ hγ ↦ hle hγ

end Corollaries
