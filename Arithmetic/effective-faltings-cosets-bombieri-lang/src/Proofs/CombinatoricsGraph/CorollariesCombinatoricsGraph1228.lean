module
public import Proofs.LinearRecurrence.CorollariesLinearRecurrence134

@[expose] public section

namespace Corollaries

open Polynomial ArtinGaloisNs2296

private lemma combinatorics_graph_prop_lem_1228 {a : ℤ} (ha : IsMvpolyPolyPrimeNeZeroPred 2 a) :
    Squarefree a.natAbs := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  apply ha.2 x hx
  have : ((x * x : ℕ) : ℤ) ∣ a := Int.ofNat_dvd_left.mpr hdvd
  simpa [pow_two] using this

private lemma combinatorics_graph_eq_lem_3724 {a b : ℤ} (ha : IsMvpolyPolyPrimeNeZeroPred 2 a)
    (hb : IsMvpolyPolyPrimeNeZeroPred 2 b) (hab : IsSquare (a * b)) : a = b := by
  obtain ⟨r, hr⟩ := hab
  have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha.1
  have polynomial_rings_eq_lem_496 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb.1
  have hr0 : r.natAbs ≠ 0 := by
    intro h
    rw [Int.natAbs_eq_zero.mp h, mul_zero] at hr
    exact mul_ne_zero ha.1 hb.1 hr
  have log_height_abs_le_lem : a.natAbs * b.natAbs = r.natAbs * r.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, hr]
  have hsa := combinatorics_graph_prop_lem_1228 ha
  have finrank_le_lem_260 := combinatorics_graph_prop_lem_1228 hb
  have habs : a.natAbs = b.natAbs := by
    apply Nat.eq_of_factorization_eq ha0 polynomial_rings_eq_lem_496
    intro p
    have h := congrArg (fun n : ℕ => n.factorization p) log_height_abs_le_lem
    simp only [Nat.factorization_mul ha0 polynomial_rings_eq_lem_496, Nat.factorization_mul hr0 hr0,
      Finsupp.add_apply] at h
    have h1 := hsa.natFactorization_le_one p
    have h2 := finrank_le_lem_260.natFactorization_le_one p
    omega
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
  · exact h
  · exfalso
    have sum_le_lem_332 : 0 ≤ a * b := hr ▸ mul_self_nonneg r
    have hpos : 0 < b * b := mul_self_pos.mpr hb.1
    rw [h] at sum_le_lem_332
    linarith [neg_mul b b]

private lemma card_nat_deg_le_lem_4 {f : ℤ[X]} (IsPolyCoeffNatDegLePred6 : 1 ≤ f.natDegree)
    (A : Finset ℕ) (v : ℤ) :
    (A.filter fun m : ℕ => f.eval (m : ℤ) = v).card ≤ f.natDegree := by
  classical
  have coeff_ne_zero_of_val_lem : f - C v ≠ 0 := by
    intro h
    have : (f - C v).natDegree = f.natDegree := natDegree_sub_C
    rw [h, natDegree_zero] at this
    omega
  calc (A.filter fun m : ℕ => f.eval (m : ℤ) = v).card
      = ((A.filter fun m : ℕ => f.eval (m : ℤ) = v).image (fun m : ℕ => (m : ℤ))).card :=
        (Finset.card_image_of_injective _ Nat.cast_injective).symm
    _ ≤ (f - C v).roots.toFinset.card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
        have h_cont_hyp_126 := (Finset.mem_filter.mp hm).2
        rw [Multiset.mem_toFinset, mem_roots coeff_ne_zero_of_val_lem, IsRoot.def, eval_sub, eval_C, h_cont_hyp_126, sub_self]
    _ ≤ (f - C v).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f - C v).natDegree := card_roots' _
    _ = f.natDegree := natDegree_sub_C

private lemma card_le_lem_238 {T : Finset ℕ} {g : ℕ → ℤ} {D : ℕ}
    (h_step_hyp_26934 : ∀ v : ℤ, (T.filter fun m => g m = v).card ≤ D) :
    T.card ≤ D * (T.filter fun n => ∀ m ∈ T, g m = g n → n ≤ m).card := by
  classical
  set s := T.filter fun n => ∀ m ∈ T, g m = g n → n ≤ m
  have hsub : T ⊆ s.biUnion fun n => T.filter fun m => g m = g n := by
    intro m hm
    set F := T.filter fun k => g k = g m
    have hF : F.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
    have hk := Finset.min'_mem F hF
    have h_mem_hyp_2636 := (Finset.mem_filter.mp hk).1
    have h_lt_hyp_224 := (Finset.mem_filter.mp hk).2
    refine Finset.mem_biUnion.mpr ⟨F.min' hF, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨h_mem_hyp_2636, fun m' hm' hg => ?_⟩
      exact Finset.min'_le F m' (Finset.mem_filter.mpr ⟨hm', hg.trans h_lt_hyp_224⟩)
    · exact Finset.mem_filter.mpr ⟨hm, h_lt_hyp_224.symm⟩
  calc T.card ≤ (s.biUnion fun n => T.filter fun m => g m = g n).card :=
        Finset.card_le_card hsub
    _ ≤ s.card * D := Finset.card_biUnion_le_card_mul _ _ _ fun n _ => h_step_hyp_26934 (g n)
    _ = D * s.card := Nat.mul_comm _ _

open scoped Classical in
theorem combinatorics_graph_eq_lem_5434 : IsLinearRecurrenceEqPred90 := by
  intro N₀ D hL f hsep IsPolyCoeffNatDegLePred6 H hH hfix N hN₀
  set T := (Finset.Icc 1 N).filter fun n : ℕ => IsMvpolyPolyPrimeNeZeroPred 2 (f.eval (n : ℤ))
  set s : Finset ℕ :=
    T.filter fun n : ℕ => ∀ m : ℕ, m ∈ T → f.eval (m : ℤ) = f.eval (n : ℤ) → n ≤ m
  have h_sum_hyp_338 : s ⊆ T := Finset.filter_subset _ _
  have h_step_hyp_51326 : T ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have h_supp_mem_hyp_54 : ∀ n : ℕ, n ∈ s → IsMvpolyPolyPrimeNeZeroPred 2 (f.eval (n : ℤ)) := fun n hn =>
    (Finset.mem_filter.mp (h_sum_hyp_338 hn)).2
  have hcard : T.card ≤ f.natDegree * s.card :=
    card_le_lem_238 fun v => card_nat_deg_le_lem_4 IsPolyCoeffNatDegLePred6 T v
  refine ⟨s, h_sum_hyp_338.trans h_step_hyp_51326, ?_, fun n hn => (h_supp_mem_hyp_54 n hn).1, ?_⟩
  · have hd : (0 : ℝ) < f.natDegree := by exact_mod_cast IsPolyCoeffNatDegLePred6
    have h1 : (N : ℝ) / D f.natDegree H ≤ T.card := hL f hsep H hH hfix N hN₀
    have h2 : (T.card : ℝ) ≤ f.natDegree * s.card := by exact_mod_cast hcard
    change ((N : ℝ) / ((f.natDegree * D f.natDegree H : ℕ) : ℝ)) ≤ s.card
    rw [Nat.cast_mul, mul_comm, ← div_div, div_le_iff₀ hd]
    linarith
  · intro m hm n hn hmn hsq
    have heq := combinatorics_graph_eq_lem_3724 (h_supp_mem_hyp_54 m hm) (h_supp_mem_hyp_54 n hn) hsq
    have artin_galois_exists_of_submodule_matrix_lem := (Finset.mem_filter.mp hm).2
    have h_eq_hyp_4816 := (Finset.mem_filter.mp hn).2
    exact hmn (le_antisymm (artin_galois_exists_of_submodule_matrix_lem n (h_sum_hyp_338 hn) heq.symm) (h_eq_hyp_4816 m (h_sum_hyp_338 hm) heq))

end Corollaries
