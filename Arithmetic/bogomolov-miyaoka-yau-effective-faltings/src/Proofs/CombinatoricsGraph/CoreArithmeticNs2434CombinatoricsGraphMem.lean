import Proofs.LinearRecurrence.CoreArithmeticNs2434LinearRecurrenceEq
import Proofs.MatrixLinear.LinearRecurrenceNs130MatrixLinearEq
import Proofs.MatrixLinear.LinearRecurrenceNs130MatrixLinearFinite

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
open LinearRecurrenceNs130 (LinearRecurrenceNs4 matrix_linear_nonempty_lem_12)

private theorem combinatorics_graph_mem_of_ideal_lem {A : Type} [CommRing A] [Algebra ℂ A] {S : Set (A →ₐ[ℂ] ℂ)}
    (t : Multiset (Ideal A)) (ht : ∀ P ∈ t, ∃ x ∈ S, RingHom.ker x = P) :
    ∃ s : Multiset (A →ₐ[ℂ] ℂ), (∀ x ∈ s, x ∈ S) ∧ (s.map fun x => RingHom.ker x) = t := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨0, by simp, rfl⟩
  | cons P t ih =>
    obtain ⟨x, hx, rfl⟩ := ht P (Multiset.mem_cons_self P t)
    obtain ⟨s, hs, rfl⟩ := ih fun Q hQ => ht Q (Multiset.mem_cons_of_mem hQ)
    exact ⟨x ::ₘ s, Multiset.forall_mem_cons.2 ⟨hx, hs⟩, Multiset.map_cons _ _ _⟩

private theorem combinatorics_graph_eq_lem_5640 {A : Type} [CommRing A] [Algebra ℂ A] {x x' : A →ₐ[ℂ] ℂ}
    (h : RingHom.ker x ≤ RingHom.ker x') : x = x' := by
  ext y
  have : y - algebraMap ℂ A (x y) ∈ RingHom.ker x' := h (by simp [RingHom.mem_ker])
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero] at this
  exact this.symm

private theorem combinatorics_graph_exists_of_card_lem {α : Type*} [DecidableEq α] {s : Multiset α}
    (h : s.toFinset.card < Multiset.card s) : ∃ x, Multiset.replicate 2 x ≤ s := by
  by_contra hc
  push Not at hc
  have hnd : s.Nodup := Multiset.nodup_iff_count_le_one.2 fun x => by
    by_contra hx
    exact hc x (Multiset.le_count_iff_replicate_le.1 (by omega))
  rw [Multiset.toFinset_card_of_nodup hnd] at h
  exact lt_irrefl _ h

theorem combinatorics_graph_eq_lem_3814 : IsNcardExistsPred38 := by
  classical
  intro A k φ b hb hA
  have := hb.matrix_linear_eq_lem_8 hA
  have coeff_ne_zero_of_val_lem : ∀ β : ℂ, φ - algebraMap ℂ A β ≠ 0 := fun β h =>
    X_sub_C_ne_zero β (hb.inj_prop_lem_200 (by simpa using h))
  have det_exists_lem_30 : ∀ x : A →ₐ[ℂ] ℂ, RingHom.ker x ≠ ⊥ := fun x h =>
    coeff_ne_zero_of_val_lem (x φ) (Ideal.mem_bot.1 (h ▸ by simp [RingHom.mem_ker]))
  refine ⟨fun l => ?_, fun β hk => ?_⟩
  · have h := LinearRecurrenceNs130.card_eq_lem_604 (l : Multiset (A →ₐ[ℂ] ℂ)) fun x _ => det_exists_lem_30 x
    rwa [Multiset.map_coe, Multiset.prod_coe, Multiset.coe_card] at h
  have hI : Ideal.span {φ - algebraMap ℂ A β} ≠ ⊥ := by simpa using coeff_ne_zero_of_val_lem β
  obtain ⟨s, hs, hst⟩ := combinatorics_graph_mem_of_ideal_lem (S := matrix_linear_nonempty_lem_12 φ β)
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {φ - algebraMap ℂ A β})) fun P hP =>
      hb.lin_indep_matrix_eq_lem_10 β P (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP))
        (Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
  have mvpoly_poly_tot_deg_le_lem_206 : (s.map fun x => RingHom.ker x).prod = Ideal.span {φ - algebraMap ℂ A β} := by
    rw [hst, Ideal.prod_normalizedFactors_eq_self hI]
  have hcard : Multiset.card s = k := by
    have h := LinearRecurrenceNs130.card_eq_lem_604 s fun x _ => det_exists_lem_30 x
    rw [mvpoly_poly_tot_deg_le_lem_206, hb.ideal_eq_lem_152] at h
    exact_mod_cast h.symm
  have h_mem_hyp_2430 : matrix_linear_nonempty_lem_12 φ β = s.toFinset := by
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx => hs x (Multiset.mem_toFinset.1 hx)⟩
    have hle : (s.map fun x => RingHom.ker x).prod ≤ RingHom.ker x := by
      rw [mvpoly_poly_tot_deg_le_lem_206, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, show x φ = β from hx]
      simp
    obtain ⟨x', hx', h⟩ := ((RingHom.ker_isPrime x).multiset_prod_map_le _).1 hle
    exact Multiset.mem_toFinset.2 (combinatorics_graph_eq_lem_5640 h ▸ hx')
  rw [h_mem_hyp_2430, Set.ncard_coe_finset, ← hcard] at hk
  obtain ⟨x, hx⟩ := combinatorics_graph_exists_of_card_lem hk
  refine ⟨x, ?_⟩
  have e2 : ((Multiset.replicate 2 x).map fun x => RingHom.ker x).prod = RingHom.ker x ^ 2 := by
    simp [pow_two]
  rw [← e2, ← Ideal.dvd_span_singleton, ← mvpoly_poly_tot_deg_le_lem_206]
  exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hx)

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
