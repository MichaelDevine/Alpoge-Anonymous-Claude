import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHom

namespace aux_sym_5167.AuxNs6291

open scoped Classical IntermediateField IntermediateField.algebraAdjoinAdjoin
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (P : aux_sym_9762 k F)

private theorem alg_hom_mem_of_multiset_prod_lem (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    {a : F} (ha : P.aux_decl_218 0 a) (s : Multiset k)
    (h : P.aux_decl_218 1 (s.map fun r => a - algebraMap k F r).prod) :
    ∃ r ∈ s, P.aux_decl_218 1 (a - algebraMap k F r) := by
  induction s using Multiset.induction_on with
  | empty =>
    exfalso
    simp only [Multiset.map_zero, Multiset.prod_zero] at h
    rcases h with h | h
    · exact one_ne_zero h
    · rw [P.aux_lem_603 hM] at h
      omega
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    by_cases hr : P.aux_decl_218 1 (a - algebraMap k F r)
    · exact ⟨r, Multiset.mem_cons_self r s, hr⟩
    obtain ⟨r', h_step_46518, hr'⟩ := ih (by
      set Q := (s.map fun r => a - algebraMap k F r).prod
      have h0 : a - algebraMap k F r ≠ 0 := fun h0 => hr (Or.inl h0)
      have h_step_26621 : P.aux_sym_61 (a - algebraMap k F r) = 0 := by
        have h1 : P.aux_decl_218 0 (a - algebraMap k F r) := P.aux_sym_3675 hM hA ha (P.aux_sym_1816 hC r)
        rw [P.aux_iff_lem_967 h0] at h1
        have h2 : ¬ (1 ≤ P.aux_sym_61 (a - algebraMap k F r)) := fun h2 => hr (Or.inr h2)
        omega
      by_cases hQ : Q = 0
      · exact Or.inl hQ
      rcases h with h | h
      · exact absurd h (mul_ne_zero h0 hQ)
      · rw [hM k F P _ _ h0 hQ, h_step_26621, zero_add] at h
        exact Or.inr h)
    exact ⟨r', Multiset.mem_cons_of_mem h_step_46518, hr'⟩

private theorem alg_hom_exists_lem_9 (hN : intermediateFieldAlgHomDef_10) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hR : auxDef_6227) {a : F} (ha : P.aux_decl_218 0 a) : ∃ c : k, P.aux_decl_218 1 (a - algebraMap k F c) := by
  by_cases hconst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hconst
    exact ⟨c, Or.inl (sub_self _)⟩
  push Not at hconst
  have hk : IsAlgClosed k := (inferInstance : AuxNs699 k F).fld_78
  have : FiniteDimensional k⟮a⟯ F := (hN k F a hconst).2
  obtain ⟨b, hb⟩ : ∃ b : F, b ∉ P.R := by
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    exact P.ne_top (eq_top_iff.mpr fun x _ => aux_sym_3246 x)
  have aux_sym_989 : b ≠ 0 := fun h => hb (h ▸ P.R.zero_mem)
  have h_step_26828 : P.aux_sym_61 b < 0 := by
    have h1 : ¬ P.aux_decl_218 0 b := fun h1 => hb ((hR k F P b).mpr h1)
    rw [P.aux_iff_lem_967 aux_sym_989] at h1
    omega
  set t := b⁻¹ with ht
  have aux_sym_9449 : t ≠ 0 := inv_ne_zero aux_sym_989
  have h_step_41912 : 1 ≤ P.aux_sym_61 t := by
    rw [P.aux_eq_lem_15486 hM aux_sym_989]
    omega
  have aux_sym_8993 : t * b = 1 := inv_mul_cancel₀ aux_sym_989
  let S := Algebra.adjoin k ({a} : Set F)
  let aux_sym_10158 : Subalgebra k F := { P.R.toSubring.toSubsemiring with algebraMap_mem' := P.alg_hom_fld_13 }
  have hSR : S ≤ aux_sym_10158 := Algebra.adjoin_le (Set.singleton_subset_iff.mpr ((hR k F P a).mpr ha))
  have h_step_12788 : ∀ s : S, P.aux_decl_218 0 (s : F) := fun s => (hR k F P s).mp (hSR s.2)
  have h_step_52444 : IsAlgebraic S b :=
    (IsFractionRing.isAlgebraic_iff S k⟮a⟯ F).mpr (Algebra.IsAlgebraic.isAlgebraic b)
  obtain ⟨p, hp0, hpb⟩ := h_step_52444
  set n := p.natDegree
  have hsum : aeval b p = ∑ i ∈ Finset.range (n + 1), (p.coeff i : F) * b ^ i := by
    rw [aeval_eq_sum_range]
    rfl
  have h_step_2030 : (p.leadingCoeff : F) =
      -∑ i ∈ Finset.range n, (p.coeff i : F) * t ^ (n - i) := by
    have h0 : t ^ n * aeval b p = 0 := by rw [hpb, mul_zero]
    rw [hsum, Finset.mul_sum, Finset.sum_range_succ] at h0
    have h_step_12338 : ∀ i ∈ Finset.range n,
        t ^ n * ((p.coeff i : F) * b ^ i) = (p.coeff i : F) * t ^ (n - i) := by
      intro i hi
      have aux_sym_7472 : i ≤ n := (Finset.mem_range.mp hi).le
      have : t ^ n = t ^ (n - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel aux_sym_7472]
      rw [this]
      calc t ^ (n - i) * t ^ i * ((p.coeff i : F) * b ^ i)
          = (p.coeff i : F) * t ^ (n - i) * (t * b) ^ i := by ring
        _ = (p.coeff i : F) * t ^ (n - i) := by rw [aux_sym_8993, one_pow, mul_one]
    rw [Finset.sum_congr rfl h_step_12338] at h0
    have hlast : t ^ n * ((p.coeff n : F) * b ^ n) = (p.leadingCoeff : F) := by
      calc t ^ n * ((p.coeff n : F) * b ^ n) = (p.coeff n : F) * (t * b) ^ n := by ring
        _ = (p.leadingCoeff : F) := by rw [aux_sym_8993, one_pow, mul_one]; rfl
    rw [hlast] at h0
    linear_combination h0
  have hlc : P.aux_decl_218 1 (p.leadingCoeff : F) := by
    rw [h_step_2030]
    refine P.aux_sym_7075 hM (P.sum_mem_of_finset_lem_38 hA _ 1 _ fun i hi => ?_)
    have aux_sym_7472 : 1 ≤ n - i := by have := Finset.mem_range.mp hi; omega
    have htp : P.aux_decl_218 1 (t ^ (n - i)) := by
      refine Or.inr ?_
      rw [P.aux_lem_108 hM aux_sym_9449]
      have : (1 : ℤ) ≤ (n - i : ℕ) := by exact_mod_cast aux_sym_7472
      nlinarith
    simpa using P.aux_sym_1014 hM (h_step_12788 (p.coeff i)) htp
  have h_step_12019 : (p.leadingCoeff : F) ∈ (aeval (R := k) a).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact p.leadingCoeff.2
  obtain ⟨g, hg⟩ := h_step_12019
  have h_step_14708 : (p.leadingCoeff : F) ≠ 0 := by
    intro h
    exact hp0 (leadingCoeff_eq_zero.mp (Subtype.ext h))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h_step_14708 (by rw [← hg]; simp)
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  have hga : aeval a g = algebraMap k F g.leadingCoeff *
      (g.roots.map fun r => a - algebraMap k F r).prod := by
    conv_lhs => rw [← hfac]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  have aux_sym_8200 : P.aux_decl_218 1 (g.roots.map fun r => a - algebraMap k F r).prod := by
    have h1 : P.aux_decl_218 1 (aeval a g) := by
      rw [show (aeval a g : F) = (p.leadingCoeff : F) from hg]
      exact hlc
    rw [hga] at h1
    set Q := (g.roots.map fun r => a - algebraMap k F r).prod
    by_cases hQ : Q = 0
    · exact Or.inl hQ
    rcases h1 with h1 | h1
    · exact absurd h1 (mul_ne_zero ((_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hg0)) hQ)
    · rw [P.alg_hom_eq_lem_51 hM hC (leadingCoeff_ne_zero.mpr hg0)] at h1
      exact Or.inr h1
  obtain ⟨r, -, hr⟩ := alg_hom_mem_of_multiset_prod_lem P hM hA hC ha _ aux_sym_8200
  exact ⟨r, hr⟩

theorem aux_lem_15595 : auxDef_7958 := by
  intro _ hN hM hA hC hR k F _ _ _ _ P a ha
  have h : ∃ c : k, P.aux_decl_218 1 (a - algebraMap k F c) := alg_hom_exists_lem_9 P hN hM hA hC hR ha
  simp only [aux_sym_9762.val, h, dite_true]
  exact Classical.choose_spec h

end aux_sym_5167.AuxNs6291
