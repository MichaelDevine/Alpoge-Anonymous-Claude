module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix35

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 ComplexConjugate
open scoped MatrixGroups

namespace AuxNs2663

private theorem eq_of_complex_lem_1034 {w : ℂ} {n : ℕ} (hn : n ≠ 0) (hw : w ^ n = 1) :
    conj w = w ^ (n - 1) := by
  have hnorm : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw hn
  have hw0 : w ≠ 0 := by
    intro h
    simp [h] at hnorm
  have h1 : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have h2 : w * w ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn), hw]
  exact mul_left_cancel₀ hw0 (h1.trans h2.symm)

private theorem aux_eq_lem_1395 (p : ℕ) [Fact p.Prime] : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]

private theorem eq_of_ring_hom_prime_lem_7 (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ) {e : ℂ}
    (he : e ∈ aux_sym_540 p) : σ (conj e) = conj (σ e) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have key : Set.EqOn ((σ : ℂ →+* ℂ).comp (starRingEnd ℂ)) ((starRingEnd ℂ).comp (σ : ℂ →+* ℂ))
      {(ZMod.stdAddChar (1 : ZMod p) : ℂ)} := by
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    have hσ : σ (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← map_pow, aux_eq_lem_1395, map_one]
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
    rw [eq_of_complex_lem_1034 hp (aux_eq_lem_1395 p), map_pow, eq_of_complex_lem_1034 hp hσ]
  exact RingHom.eqOn_set_closure key he

private theorem eq_of_ring_hom_prime_lem_6 (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ) {e : ℂ}
    (he : (p : ℂ) ^ 2 * e ∈ aux_sym_540 p) : σ (conj e) = conj (σ e) := by
  have hp : ((p : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have h := eq_of_ring_hom_prime_lem_7 p σ he
  simp only [map_mul, map_pow, map_natCast] at h
  exact mul_left_cancel₀ hp h

end AuxNs2663

open AuxNs2663 in
theorem aux_lem_4030 : AuxNs2663 := by
  intro p _ ρ hρ σ g x y
  obtain ⟨hunit, hint, -, -⟩ := hρ
  have aux_sym_10077 : ∑ z, ρ g x z * conj (ρ g x z) = 1 := by
    have h := congrFun (congrFun (hunit g) x) x
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have h_step_3322 : ∑ z, ((‖σ (ρ g x z)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have h := congrArg σ aux_sym_10077
    rw [map_sum, map_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, eq_of_ring_hom_prime_lem_6 p σ (hint g x z), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h_step_38824 : ∑ z, ‖σ (ρ g x z)‖ ^ 2 = 1 := by
    exact_mod_cast h_step_3322
  have hle : ‖σ (ρ g x y)‖ ^ 2 ≤ 1 :=
    h_step_38824 ▸ Finset.single_le_sum (fun z _ => sq_nonneg ‖σ (ρ g x z)‖) (Finset.mem_univ y)
  nlinarith [norm_nonneg (σ (ρ g x y))]

end aux_sym_5167.AuxNs105.aux_sym_66
