import Proofs.MatrixLinear.LinearRecurrenceNs130MatrixLinearEq
import Proofs.MatrixLinear.LinearRecurrenceNs130MatrixLinearFinite

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

private theorem combinatorics_graph_exists_of_card_lem_4 {α : Type*} [DecidableEq α] {s : Multiset α}
    (h : s.toFinset.card + 1 < s.card) : ∃ x x', {x, x, x} ≤ s ∨ {x, x, x', x'} ≤ s := by
  have hc : 1 < (s - s.dedup).card := by
    rw [Multiset.card_sub (Multiset.dedup_le s), ← Multiset.card_toFinset]
    omega
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (zero_lt_one.trans hc)
  obtain ⟨x', hx'⟩ := Multiset.card_pos_iff_exists_mem.1
    (show 0 < ((s - s.dedup).erase x).card by rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]; omega)
  have h1 := Multiset.one_le_count_iff_mem.2 hx
  have h2 := Multiset.one_le_count_iff_mem.2 hx'
  rw [Multiset.count_sub, Multiset.count_dedup] at h1
  refine ⟨x, x', ?_⟩
  rcases eq_or_ne x' x with rfl | coeff_ne_zero_of_val_lem
  · rw [Multiset.count_erase_self, Multiset.count_sub, Multiset.count_dedup,
      ite_eq_left (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)] at h2
    exact Or.inl (Multiset.le_count_iff_replicate_le.1 (show 3 ≤ _ by omega))
  · rw [Multiset.count_erase_of_ne coeff_ne_zero_of_val_lem, Multiset.count_sub, Multiset.count_dedup,
      ite_eq_left (Multiset.mem_of_le (Multiset.sub_le_self _ _) (Multiset.mem_of_mem_erase hx'))] at h2
    rw [ite_eq_left (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)] at h1
    refine Or.inr (Multiset.le_iff_count.2 fun y => ?_)
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    split_ifs <;> subst_vars <;> first | omega | exact absurd rfl coeff_ne_zero_of_val_lem

private theorem combinatorics_graph_mem_of_ideal_lem {A : Type} [CommRing A] [Algebra ℂ A] {S : Set (A →ₐ[ℂ] ℂ)} (t : Multiset (Ideal A))
    (ht : ∀ P ∈ t, ∃ x ∈ S, RingHom.ker x = P) :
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

theorem combinatorics_graph_eq_lem_286 : CoreArithmeticNs126 := by
  classical
  intro A k φ b β hb hA
  have := hb.matrix_linear_eq_lem_8 hA
  have coeff_ne_zero_of_val_lem : ∀ β : ℂ, φ - algebraMap ℂ A β ≠ 0 := fun β h =>
    X_sub_C_ne_zero β (hb.inj_prop_lem_200 (by simpa using h))
  have det_exists_lem_30 : ∀ x : A →ₐ[ℂ] ℂ, RingHom.ker x ≠ ⊥ := fun x h =>
    coeff_ne_zero_of_val_lem (x φ) (Ideal.mem_bot.1 (h ▸ by simp [RingHom.mem_ker]))
  have matrix_linear_eq_lem_9940 : ∀ x : A →ₐ[ℂ] ℂ, (({x, x, x} : Multiset _).map fun x => RingHom.ker x).prod = RingHom.ker x ^ 3 :=
    fun x => by simp [pow_succ, mul_assoc]
  have matrix_linear_eq_lem_662 : ∀ x x' : A →ₐ[ℂ] ℂ, (({x, x, x', x'} : Multiset _).map fun x => RingHom.ker x).prod =
      RingHom.ker x ^ 2 * RingHom.ker x' ^ 2 := fun x x' => by simp [pow_succ, mul_assoc]
  refine ⟨fun x x' => ⟨?_, ?_⟩, fun hk => ?_⟩
  · rw [← matrix_linear_eq_lem_9940, card_eq_lem_604 _ fun x _ => det_exists_lem_30 x]
    simp
  · rw [← matrix_linear_eq_lem_662, card_eq_lem_604 _ fun x _ => det_exists_lem_30 x]
    simp
  have hI : Ideal.span {φ - algebraMap ℂ A β} ≠ ⊥ := by simpa using coeff_ne_zero_of_val_lem β
  obtain ⟨s, hs, hst⟩ := combinatorics_graph_mem_of_ideal_lem (S := matrix_linear_nonempty_lem_12 φ β)
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {φ - algebraMap ℂ A β})) fun P hP =>
      hb.lin_indep_matrix_eq_lem_10 β P (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP))
        (Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
  have mvpoly_poly_tot_deg_le_lem_206 : (s.map fun x => RingHom.ker x).prod = Ideal.span {φ - algebraMap ℂ A β} := by
    rw [hst, Ideal.prod_normalizedFactors_eq_self hI]
  have hcard : s.card = k := by
    have h := card_eq_lem_604 s fun x _ => det_exists_lem_30 x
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
  obtain ⟨x, x', h⟩ := combinatorics_graph_exists_of_card_lem_4 hk
  refine ⟨x, x', h.imp (fun h => ?_) fun h => ?_⟩
  · rw [← matrix_linear_eq_lem_9940, ← Ideal.dvd_span_singleton, ← mvpoly_poly_tot_deg_le_lem_206]
    exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map h)
  · rw [← matrix_linear_eq_lem_662, ← Ideal.dvd_span_singleton, ← mvpoly_poly_tot_deg_le_lem_206]
    exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map h)

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
