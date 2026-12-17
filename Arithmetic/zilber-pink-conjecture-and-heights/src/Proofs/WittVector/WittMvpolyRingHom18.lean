import Proofs.WittVector.WittMvpolyPrime8
import Proofs.WittVector.WittMvpolyRingHom49

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs273
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4345

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ} {σ : Type}

theorem eval_lem_31 (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0) {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, aux_sym_6310.aux_sym_3264 Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : aux_sym_6310.aux_sym_3264 Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun a ha => ?_
  have aux_sym_8200 : ∀ s : Finset σ, aux_sym_6310.aux_sym_3264 Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using aux_sym_6310.aux_sym_3264.aux_sym_62
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).aux_lem_439 (by push_cast; ring)
  have hc : aux_sym_6310.aux_sym_3264 Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (aux_sym_8200 a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem finsupp_eq_of_finset_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι) (a : aux_sym_87 dep) :
    Finsupp.weight (fun v => (aux_sym_6278 p n T v : ℤ)) a = (Finsupp.weight (aux_sym_6278 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end AuxNs273

open AuxNs273 AuxNs4345 in
theorem aux_lem_23096 : wittMvpolyPrimeDef_54 := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn h_step_53136 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (auxDef_1737 p (fun _ : Fin d => n) K n Finset.univ).F := aux_sym_6310.aux_mono_lem_153 _
  have h : ev K dep (wittMvpolyPrimeDef_19 p n K dep Ξ) R ∈
      (auxDef_1737 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine mem_of_alg_hom_coeff_lem_2 _ hm (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine coeff_mem_lem_24 (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : Fin d => n) K) (Ξ l)) l
        (eval_lem_31 hm (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) zero_le_one (fun i => ?_) (h_step_53136 l)) (le_refl j)
      simpa using mem_of_finset_lem_39 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sum_eq_lem_609 hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (aux_sym_6919.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine aux_sym_6919.2 fun a ha => ?_
  have h1 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h a ha
  rw [finsupp_eq_of_finset_lem_2, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, finset_finsupp_eq_lem] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269
