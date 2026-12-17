import Proofs.WittVector.WittMvpolyRingHom16

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs2962

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem aux_mem_lem_966 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) : Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans hγ

theorem finsupp_eq_lem_37 (m : ℕ) (v : aux_sym_384 (auxDef_2553 2 (m + 1))) (k : ℕ) :
    aux_sym_377 p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, aux_sym_3308]
  congr 1
  simp only [auxDef_2553, pow_succ]
  field_simp

theorem aux_mem_lem_2644 (m : ℕ) (x : aux_sym_3628 p (Fin 2) (AuxStruct4 K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDef_45 p dep K ω (Λ * p ^ j / p ^ m)) (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ev K (auxDef_2553 2 (m + 1)) x (monomial a 1) ∈ submoduleDef_45 p dep K ω (Λ * aux_sym_377 p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, aux_sym_377, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have aux_sym_6589 : ev K (auxDef_2553 2 (m + 1)) x (X v) ∈ submoduleDef_45 p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := aux_sym_3570 (aux_mem_lem_1507 aux_sym_6589 k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [aux_lem_25787, finsupp_eq_lem_37]
    refine aux_mem_lem_966 (le_of_eq ?_) h
    ring

theorem aux_sym_911 (m : ℕ) (x : aux_sym_3628 p (Fin 2) (AuxStruct4 K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDef_45 p dep K ω (Λ * p ^ j / p ^ m)) (Q : AuxStruct4 K (auxDef_2553 2 (m + 1)))
    (hQ : Q ∈ submoduleDef_45 p _ K 1 δ) : ev K (auxDef_2553 2 (m + 1)) x Q ∈ submoduleDef_45 p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (aux_mem_lem_966 (mul_le_mul_of_nonneg_left (aux_sym_6919.1 hQ a ha) hΛ) (aux_mem_lem_2644 m x Λ hx a))

end AuxNs2962

open AuxNs2962 in
theorem aux_lem_22027 : AuxNs2962 := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := aux_sym_3570
    (aux_sym_911 m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (aux_mem_lem_2196 I hP))
    (aux_sym_911 m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (aux_sym_6919.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end aux_sym_5167.AuxNs477.aux_sym_9507
