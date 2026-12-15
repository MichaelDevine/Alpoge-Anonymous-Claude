import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical IntermediateField IntermediateField.algebraAdjoinAdjoin
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (P : Place k F)

private theorem artin_galois_exists_lem_662 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    {a : F} (ha : P.suppSumProdDef 0 a) (s : Multiset k)
    (h : P.suppSumProdDef 1 (s.map fun r => a - algebraMap k F r).prod) :
    ∃ r ∈ s, P.suppSumProdDef 1 (a - algebraMap k F r) := by
  induction s using Multiset.induction_on with
  | empty =>
    exfalso
    simp only [Multiset.map_zero, Multiset.prod_zero] at h
    rcases h with h | h
    · exact one_ne_zero h
    · rw [P.artin_galois_eq_zero_lem_10 hM] at h
      omega
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    by_cases hr : P.suppSumProdDef 1 (a - algebraMap k F r)
    · exact ⟨r, Multiset.mem_cons_self r s, hr⟩
    obtain ⟨r', h_step_hyp_52554, hr'⟩ := ih (by
      set Q := (s.map fun r => a - algebraMap k F r).prod
      have h0 : a - algebraMap k F r ≠ 0 := fun h0 => hr (Or.inl h0)
      have h_step_hyp_30152 : P.nat_deg_exists_lem (a - algebraMap k F r) = 0 := by
        have h1 : P.suppSumProdDef 0 (a - algebraMap k F r) := P.matrix_linear_eq_lem_4472 hM hA ha (P.artin_galois_eq_lem_1500 hC r)
        rw [P.matrix_linear_iff_lem_570 h0] at h1
        have h2 : ¬ (1 ≤ P.nat_deg_exists_lem (a - algebraMap k F r)) := fun h2 => hr (Or.inr h2)
        omega
      by_cases hQ : Q = 0
      · exact Or.inl hQ
      rcases h with h | h
      · exact absurd h (mul_ne_zero h0 hQ)
      · rw [hM k F P _ _ h0 hQ, h_step_hyp_30152, zero_add] at h
        exact Or.inr h)
    exact ⟨r', Multiset.mem_cons_of_mem h_step_hyp_52554, hr'⟩

private theorem artin_galois_prop_lem_1332 (hN : ArtinGaloisStruct326) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (hR : ArtinGaloisStruct296) {a : F} (ha : P.suppSumProdDef 0 a) : ∃ c : k, P.suppSumProdDef 1 (a - algebraMap k F c) := by
  by_cases hconst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hconst
    exact ⟨c, Or.inl (sub_self _)⟩
  push Not at hconst
  have hk : IsAlgClosed k := (inferInstance : MatrixLinearNs232 k F).val_fld_182
  have : FiniteDimensional k⟮a⟯ F := (hN k F a hconst).2
  obtain ⟨b, hb⟩ : ∃ b : F, b ∉ P.R := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    exact P.ne_top (eq_top_iff.mpr fun x _ => core_arithmetic_eq_lem_7230 x)
  have polynomial_rings_eq_lem_496 : b ≠ 0 := fun h => hb (h ▸ P.R.zero_mem)
  have h_step_hyp_30400 : P.nat_deg_exists_lem b < 0 := by
    have h1 : ¬ P.suppSumProdDef 0 b := fun h1 => hb ((hR k F P b).mpr h1)
    rw [P.matrix_linear_iff_lem_570 polynomial_rings_eq_lem_496] at h1
    omega
  set t := b⁻¹ with ht
  have matrix_linear_exists_lem_1318 : t ≠ 0 := inv_ne_zero polynomial_rings_eq_lem_496
  have h_le_hyp_11652 : 1 ≤ P.nat_deg_exists_lem t := by
    rw [P.artin_galois_eq_lem_9850 hM polynomial_rings_eq_lem_496]
    omega
  have val_prod_le_lem_4 : t * b = 1 := inv_mul_cancel₀ polynomial_rings_eq_lem_496
  let S := Algebra.adjoin k ({a} : Set F)
  let IsMatrixLinearExistsPred598 : Subalgebra k F := { P.R.toSubring.toSubsemiring with algebraMap_mem' := P.prop_fld_770 }
  have hSR : S ≤ IsMatrixLinearExistsPred598 := Algebra.adjoin_le (Set.singleton_subset_iff.mpr ((hR k F P a).mpr ha))
  have h_sum_le_hyp_30 : ∀ s : S, P.suppSumProdDef 0 (s : F) := fun s => (hR k F P s).mp (hSR s.2)
  have h_step_hyp_59274 : IsAlgebraic S b :=
    (IsFractionRing.isAlgebraic_iff S k⟮a⟯ F).mpr (Algebra.IsAlgebraic.isAlgebraic b)
  obtain ⟨p, hp0, hpb⟩ := h_step_hyp_59274
  set n := p.natDegree
  have hsum : aeval b p = ∑ i ∈ Finset.range (n + 1), (p.coeff i : F) * b ^ i := by
    rw [aeval_eq_sum_range]
    rfl
  have h_eq_hyp_322 : (p.leadingCoeff : F) =
      -∑ i ∈ Finset.range n, (p.coeff i : F) * t ^ (n - i) := by
    have h0 : t ^ n * aeval b p = 0 := by rw [hpb, mul_zero]
    rw [hsum, Finset.mul_sum, Finset.sum_range_succ] at h0
    have h_abs_hyp_36 : ∀ i ∈ Finset.range n,
        t ^ n * ((p.coeff i : F) * b ^ i) = (p.coeff i : F) * t ^ (n - i) := by
      intro i hi
      have core_arithmetic_prop_lem_2620 : i ≤ n := (Finset.mem_range.mp hi).le
      have : t ^ n = t ^ (n - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel core_arithmetic_prop_lem_2620]
      rw [this]
      calc t ^ (n - i) * t ^ i * ((p.coeff i : F) * b ^ i)
          = (p.coeff i : F) * t ^ (n - i) * (t * b) ^ i := by ring
        _ = (p.coeff i : F) * t ^ (n - i) := by rw [val_prod_le_lem_4, one_pow, mul_one]
    rw [Finset.sum_congr rfl h_abs_hyp_36] at h0
    have hlast : t ^ n * ((p.coeff n : F) * b ^ n) = (p.leadingCoeff : F) := by
      calc t ^ n * ((p.coeff n : F) * b ^ n) = (p.coeff n : F) * (t * b) ^ n := by ring
        _ = (p.leadingCoeff : F) := by rw [val_prod_le_lem_4, one_pow, mul_one]; rfl
    rw [hlast] at h0
    linear_combination h0
  have hlc : P.suppSumProdDef 1 (p.leadingCoeff : F) := by
    rw [h_eq_hyp_322]
    refine P.matrix_linear_eq_lem_9004 hM (P.sum_mem_lem_1008 hA _ 1 _ fun i hi => ?_)
    have core_arithmetic_prop_lem_2620 : 1 ≤ n - i := by have := Finset.mem_range.mp hi; omega
    have htp : P.suppSumProdDef 1 (t ^ (n - i)) := by
      refine Or.inr ?_
      rw [P.artin_galois_eq_lem_18 hM matrix_linear_exists_lem_1318]
      have : (1 : ℤ) ≤ (n - i : ℕ) := by exact_mod_cast core_arithmetic_prop_lem_2620
      nlinarith
    simpa using P.matrix_linear_le_lem_176 hM (h_sum_le_hyp_30 (p.coeff i)) htp
  have h_mem_hyp_968 : (p.leadingCoeff : F) ∈ (aeval (R := k) a).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact p.leadingCoeff.2
  obtain ⟨g, hg⟩ := h_mem_hyp_968
  have h_ne_zero_hyp_500 : (p.leadingCoeff : F) ≠ 0 := by
    intro h
    exact hp0 (leadingCoeff_eq_zero.mp (Subtype.ext h))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h_ne_zero_hyp_500 (by rw [← hg]; simp)
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  have hga : aeval a g = algebraMap k F g.leadingCoeff *
      (g.roots.map fun r => a - algebraMap k F r).prod := by
    conv_lhs => rw [← hfac]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  have mvpoly_poly_tot_deg_le_lem_206 : P.suppSumProdDef 1 (g.roots.map fun r => a - algebraMap k F r).prod := by
    have h1 : P.suppSumProdDef 1 (aeval a g) := by
      rw [show (aeval a g : F) = (p.leadingCoeff : F) from hg]
      exact hlc
    rw [hga] at h1
    set Q := (g.roots.map fun r => a - algebraMap k F r).prod
    by_cases hQ : Q = 0
    · exact Or.inl hQ
    rcases h1 with h1 | h1
    · exact absurd h1 (mul_ne_zero ((_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hg0)) hQ)
    · rw [P.matrix_linear_eq_lem_1704 hM hC (leadingCoeff_ne_zero.mpr hg0)] at h1
      exact Or.inr h1
  obtain ⟨r, -, hr⟩ := artin_galois_exists_lem_662 P hM hA hC ha _ mvpoly_poly_tot_deg_le_lem_206
  exact ⟨r, hr⟩

theorem artin_galois_exists_lem_454 : IsArtinGaloisEqPred1216 := by
  intro _ hN hM hA hC hR k F _ _ _ _ P a ha
  have h : ∃ c : k, P.suppSumProdDef 1 (a - algebraMap k F c) := artin_galois_prop_lem_1332 P hN hM hA hC hR ha
  simp only [Place.val, h, dite_true]
  exact Classical.choose_spec h

end Arithmetic2.CoreArithmeticNs3662
