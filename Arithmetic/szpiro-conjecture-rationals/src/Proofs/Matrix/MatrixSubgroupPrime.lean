module

public import Proofs.Weierstrass.WeierstrassMvpolyLinIndep

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane CongruenceSubgroup Complex
open scoped MatrixGroups ModularForm

private lemma aux_sym_8604 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : AuxNs4803 f a)
    (τ : ℍ) : HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hs := ModularForm.hasSum_qExpansion (f := f) one_pos h1 τ
  convert hs using 3 with n
  exact (hf n).symm

private noncomputable def complexDef_659 (p : ℕ) (hp : 0 < p) (τ : ℍ) (j : ℕ) : ℍ :=
  UpperHalfPlane.mk ((τ + j) / p) (by
    have : (((τ : ℂ) + j) / p).im = τ.im / p := by simp [Complex.div_natCast_im]
    rw [this]; exact div_pos τ.im_pos (by exact_mod_cast hp))

private noncomputable def auxDef_2949 (p : ℕ) (hp : 0 < p) (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk (p * τ) (by
    have : ((p : ℂ) * τ).im = p * τ.im := by simp
    rw [this]; exact mul_pos (by exact_mod_cast hp) τ.im_pos)

private lemma complex_lem_239 (p : ℕ) (hp : 0 < p) (τ : ℍ) (j n : ℕ) :
    Function.Periodic.qParam 1 (complexDef_659 p hp τ j) ^ n =
      Function.Periodic.qParam p τ ^ n * (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j := by
  simp only [Function.Periodic.qParam, complexDef_659, coe_mk, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma aux_eq_lem_11678 (p : ℕ) (hp : 0 < p) (τ : ℍ) (m : ℕ) :
    Function.Periodic.qParam p τ ^ (p * m) = Function.Periodic.qParam 1 τ ^ m := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma aux_eq_lem_1709 (p : ℕ) (hp : 0 < p) (τ : ℍ) (k : ℕ) :
    Function.Periodic.qParam 1 (auxDef_2949 p hp τ) ^ k = Function.Periodic.qParam 1 τ ^ (p * k) := by
  simp only [Function.Periodic.qParam, auxDef_2949, coe_mk, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma complex_finset_mem_lem_6 (p : ℕ) (hp : 0 < p) (n : ℕ) :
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

private lemma aux_injective_lem_39 (p : ℕ) (hp : 0 < p) :
    Function.Injective (fun m : ℕ ↦ p * m) :=
  fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp h

private lemma eq_zero_of_complex_lem_154 (p : ℕ) (F : ℕ → ℂ) (x : ℕ)
    (hx : x ∉ Set.range (fun m : ℕ ↦ p * m)) :
    (if p ∣ x then F x else 0) = 0 := by
  rw [ite_eq_right_iff]
  rintro ⟨c, rfl⟩
  exact absurd ⟨c, rfl⟩ hx

private lemma complex_finset_mem_lem_5 {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : AuxNs4803 f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (p : ℂ) * a (p * m) * Function.Periodic.qParam 1 τ ^ m)
      (∑ j ∈ Finset.range p, f (complexDef_659 p hp τ j)) := by
  have hj : ∀ j ∈ Finset.range p, HasSum (fun n : ℕ ↦ (a n : ℂ) *
      (Function.Periodic.qParam p τ ^ n * (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j))
      (f (complexDef_659 p hp τ j)) := fun j _ ↦ by
    simpa [complex_lem_239] using aux_sym_8604 f a hf (complexDef_659 p hp τ j)
  have hF : HasSum (fun n : ℕ ↦ if p ∣ n then (p : ℂ) * a n * Function.Periodic.qParam p τ ^ n
      else 0) (∑ j ∈ Finset.range p, f (complexDef_659 p hp τ j)) := by
    convert hasSum_sum hj using 1
    funext n
    rw [← Finset.mul_sum, ← Finset.mul_sum, complex_finset_mem_lem_6 p hp n]
    split_ifs <;> ring
  rw [← (aux_injective_lem_39 p hp).hasSum_iff (eq_zero_of_complex_lem_154 p _)] at hF
  convert hF using 1
  funext m
  simp [aux_eq_lem_11678 p hp]

private lemma complex_lem_187 {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : AuxNs4803 f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ if p ∣ m then (a (m / p) : ℂ) * Function.Periodic.qParam 1 τ ^ m else 0)
      (f (auxDef_2949 p hp τ)) := by
  rw [← (aux_injective_lem_39 p hp).hasSum_iff (eq_zero_of_complex_lem_154 p _)]
  convert aux_sym_8604 f a hf (auxDef_2949 p hp τ) using 1
  funext k
  simp [aux_eq_lem_1709, Nat.mul_div_cancel_left k hp]

private lemma finset_sum_mem_lem_86 {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : AuxNs4803 f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (τ : ℍ) :
    ∑ j ∈ Finset.range p, f (complexDef_659 p hp τ j) =
      p * (e * f τ - p * f (auxDef_2949 p hp τ)) := by
  have h2 := (((aux_sym_8604 f a hf τ).mul_left (e : ℂ)).sub
    ((complex_lem_187 hp f a hf τ).mul_left (p : ℂ))).mul_left (p : ℂ)
  refine (complex_finset_mem_lem_5 hp f a hf τ).unique ?_
  convert h2 using 1
  funext m
  rw [hrec m]
  split_ifs <;> push_cast <;> ring

private lemma complex_eq_lem_328 (N : ℕ) (τ : ℍ) :
    denom (aux_sym_9510 N) τ = (N : ℂ) * τ + 1 := by
  rw [ModularGroup.denom_apply]
  simp [aux_sym_9510]

private lemma aux_mem_lem_1540 (N : ℕ) : aux_sym_9510 N ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [aux_sym_9510]

private lemma aux_sym_1479 {p K : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 (p * K)) 2) (τ : ℍ)
    (j r : ℕ) (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma0 (p * K))
    (h_step_47478 : !![1, (j : ℤ); 0, (p : ℤ) ^ 1] * (aux_sym_9510 (p * K) : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (r : ℤ); 0, (p : ℤ) ^ 1]) :
    f (complexDef_659 p hp (aux_sym_9510 (p * K) • τ) j) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (complexDef_659 p hp τ r) := by
  have aux_sym_6981 := congrFun (congrFun h_step_47478 0) 0
  have h_step_39727 := congrFun (congrFun h_step_47478 0) 1
  have aux_sym_10327 := congrFun (congrFun h_step_47478 1) 0
  have h_step_19138 := congrFun (congrFun h_step_47478 1) 1
  simp [aux_sym_9510, Matrix.mul_apply, Fin.sum_univ_two] at aux_sym_6981 h_step_39727 aux_sym_10327 h_step_19138
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc : (((p * K : ℕ) : ℂ) * τ + 1) ≠ 0 := by
    rw [← complex_eq_lem_328]; exact denom_ne_zero _ _
  have hden : ((δ 1 0 : ℤ) : ℂ) * ((τ + r) / p) + ((δ 1 1 : ℤ) : ℂ) =
      ((p * K : ℕ) : ℂ) * τ + 1 := by
    field_simp
    have h_step_45492 : ((δ 1 0 : ℤ) : ℂ) = p * (p * K) := by exact_mod_cast aux_sym_10327.symm
    have h_step_54080 : (p : ℂ) = (δ 1 0 : ℤ) * r + (δ 1 1 : ℤ) * p := by exact_mod_cast h_step_19138
    push_cast
    linear_combination τ * h_step_45492 - h_step_54080
  have h_step_35284 : ((δ 0 0 : ℤ) : ℂ) = 1 + j * (p * K) := by exact_mod_cast aux_sym_6981.symm
  have h_step_45037 : (j : ℂ) = (δ 0 0 : ℤ) * r + (δ 0 1 : ℤ) * p := by exact_mod_cast h_step_39727
  have aux_sym_6589 : ((aux_sym_9510 (p * K) • τ : ℍ) : ℂ) = τ / (((p * K : ℕ) : ℂ) * τ + 1) := by
    rw [coe_specialLinearGroup_apply]
    simp [aux_sym_9510]
  have aux_sym_2202 : δ • complexDef_659 p hp τ r = complexDef_659 p hp (aux_sym_9510 (p * K) • τ) j := by
    ext
    rw [coe_specialLinearGroup_apply]
    simp only [complexDef_659, coe_mk, aux_sym_6589]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    rw [hden]
    push_cast at hc ⊢
    field_simp
    have aux_sym_514 : (τ : ℂ) * p * K + 1 ≠ 0 := by convert hc using 1; ring
    rw [div_add' _ _ _ aux_sym_514, div_left_inj' aux_sym_514]
    linear_combination τ * h_step_35284 - h_step_45037
  rw [← aux_sym_2202, SlashInvariantForm.slash_action_eqn_SL'' f hδ, ModularGroup.denom_apply]
  simp only [complexDef_659, coe_mk]
  rw [hden]
  norm_cast

private lemma complex_finset_mem_of_prime_lem_2 {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (hU : matrixPrimeDef_4) (τ : ℍ) :
    ∑ j ∈ Finset.range p, f (complexDef_659 p hp.pos (aux_sym_9510 (p * K) • τ) j) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * ∑ j ∈ Finset.range p, f (complexDef_659 p hp.pos τ j) := by
  obtain ⟨ρ, δ, hδ⟩ :=
    hU (p * K) p 1 hp (dvd_mul_right p K) (aux_sym_9510 (p * K)) (aux_mem_lem_1540 _)
  have h_step_19618 : ∀ i, δ i ∈ Gamma0 (p * K) := fun i ↦ by
    simpa using mul_mem (Gamma1_in_Gamma0 _ (hδ i).1) (aux_mem_lem_1540 (p * K))
  have hr : Finset.range p = Finset.range (p ^ 1) := by rw [pow_one]
  rw [Finset.mul_sum, hr, Finset.sum_range, Finset.sum_range,
    ← Equiv.sum_comp ρ (fun i ↦ (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (complexDef_659 p hp.pos τ i))]
  exact Finset.sum_congr rfl fun i _ ↦ aux_sym_1479 hp.pos f τ i (ρ i) (δ i) (h_step_19618 i) (hδ i).2

private lemma complex_of_prime_lem_4 {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (a : ℕ → ℤ) (hf : AuxNs4803 f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (hU : matrixPrimeDef_4)
    (τ : ℍ) :
    f (auxDef_2949 p hp.pos (aux_sym_9510 (p * K) • τ)) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (auxDef_2949 p hp.pos τ) := by
  have aux_sym_10280 := finset_sum_mem_lem_86 hp.pos f a hf e hrec (aux_sym_9510 (p * K) • τ)
  have E2 := finset_sum_mem_lem_86 hp.pos f a hf e hrec τ
  have aux_sym_2639 := complex_finset_mem_of_prime_lem_2 hp f hU τ
  have aux_sym_6929 : f (aux_sym_9510 (p * K) • τ) = (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f τ := by
    rw [SlashInvariantForm.slash_action_eqn_SL'' f (aux_mem_lem_1540 _), complex_eq_lem_328]
    norm_cast
  have hp2 : (p : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  apply mul_left_cancel₀ hp2
  linear_combination aux_sym_10280 - aux_sym_2639 - (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * E2 + (p : ℂ) * e * aux_sym_6929

private lemma complex_eq_of_prime_lem_15 {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (a : ℕ → ℤ) (hf : AuxNs4803 f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (hU : matrixPrimeDef_4) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] aux_sym_9510 K = f := by
  funext σ
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd := denom_ne_zero (aux_sym_9510 K) σ
  rw [complex_eq_lem_328] at hd
  have h1 : auxDef_2949 p hp.pos (aux_sym_9510 (p * K) • complexDef_659 p hp.pos σ 0) = aux_sym_9510 K • σ := by
    ext
    simp only [auxDef_2949, complexDef_659, coe_mk, coe_specialLinearGroup_apply]
    simp [aux_sym_9510]
    field_simp
  have h2 : auxDef_2949 p hp.pos (complexDef_659 p hp.pos σ 0) = σ := by
    ext
    simp only [auxDef_2949, complexDef_659, coe_mk]
    field_simp
    simp
  have h3 : ((p * K : ℕ) : ℂ) * (complexDef_659 p hp.pos σ 0 : ℂ) + 1 = (K : ℂ) * σ + 1 := by
    simp only [complexDef_659, coe_mk]
    push_cast
    field_simp
    simp
  have h := complex_of_prime_lem_4 hp f a hf e hrec hU (complexDef_659 p hp.pos σ 0)
  rw [h1, h2, h3] at h
  rw [ModularForm.SL_slash_apply, h, complex_eq_lem_328, zpow_neg, zpow_two]
  field_simp

theorem aux_lem_32923 : auxDef_1336 := by
  intro h_step_48224 h_step_14868 hU a M p e hp hL hrec h_step_41104
  obtain ⟨K, rfl⟩ := h_step_41104
  obtain ⟨hM1, ⟨f, hf⟩, aux_sym_2099⟩ := hL
  have hK : 1 ≤ K := Nat.pos_of_ne_zero (by rintro rfl; simp at hM1)
  apply aux_sym_2099 p hp (dvd_mul_right p K)
  rw [Nat.mul_div_cancel_left K hp.pos]
  refine h_step_48224 (p * K) K f a hM1 hK hf ?_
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
  have aux_sym_6589 : aux_sym_9510 K ∈ S := complex_eq_of_prime_lem_15 hp f a hf e hrec hU
  have hle := sup_le h0 ((Subgroup.zpowers_le (H := S)).mpr aux_sym_6589)
  rw [h_step_14868 K p hp] at hle
  exact fun γ hγ ↦ hle hγ

end AuxNs3019
