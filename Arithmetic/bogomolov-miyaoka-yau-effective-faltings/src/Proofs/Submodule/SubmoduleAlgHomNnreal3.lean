import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_21838 : auxDef_1463 := by
  intro hC h_step_17689 hN hL hK aux_sym_10652 k F _ _ _ _ X hg Q E i hE s hs hs0 P' P hP
  obtain ⟨hs1, aux_sym_4074⟩ := Submodule.mem_inf.1 hs
  obtain ⟨r, u, q, hu, hq, h_step_15817, h_step_49614, rfl⟩ := hN k F F (aux_sym_2217 k E) (aux_sym_2217 k E) _ hs1
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp at hs0
    · exact h
  have aux_sym_2439 : ∀ l, q l ≠ 0 := fun l => hq.ne_zero l
  obtain ⟨l₀, -, hl₀⟩ :=
    Finset.exists_min_image Finset.univ (fun l => P.aux_sym_61 (q l)) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  set e := P.aux_sym_61 (q l₀) with he
  have aux_sym_2099 : ∀ l, e ≤ P.aux_sym_61 (q l) := fun l => hl₀ l (Finset.mem_univ _)
  obtain ⟨-, -, h_step_7604⟩ := (hK k F X hg Q).1 P' P hP
  have hM := hC.aux_sym_7194
  have h_step_32628 : ∀ f, P.aux_decl_218 0 f → P'.aux_decl_218 0 (Q.j f) := by
    intro f hf
    by_cases h0 : f = 0
    · left; rw [h0, map_zero]
    · right; rw [hP f]; exact (P.aux_iff_lem_967 h0).1 hf
  have h_step_40439 : ∀ f, f ≠ 0 → Q.j f ≠ 0 := fun f h0 h => h0 (Q.j.toRingHom.injective (by simpa using h))
  set t := P.aux_sym_350 with h_step_40009
  have ht : P.aux_sym_61 t = 1 := P.aux_eq_lem_12895 hC.fld_1474
  have aux_sym_9449 : t ≠ 0 := P.aux_ne_zero_lem_266 hC.fld_1474
  set q' : Fin r → F := fun l => q l * t ^ (-e) with h_step_3753
  have h_step_53183 : ∀ l, q' l ≠ 0 := fun l => mul_ne_zero (aux_sym_2439 l) (zpow_ne_zero _ aux_sym_9449)
  have h_step_25887 : ∀ l, P.aux_sym_61 (q' l) = P.aux_sym_61 (q l) - e := fun l => by
    show P.aux_sym_61 (q l * t ^ (-e)) = _
    rw [hM k F P _ _ (aux_sym_2439 l) (zpow_ne_zero _ aux_sym_9449), P.aux_eq_lem_11419 hM aux_sym_9449, ht]; ring
  have h_step_30051 : ∀ l, P.aux_decl_218 0 (q' l) := fun l => (P.aux_iff_lem_967 (h_step_53183 l)).2 (by rw [h_step_25887]; linarith [aux_sym_2099 l])
  have h_step_55426 : ∀ l, q l = q' l * t ^ e := fun l => by
    rw [h_step_3753, mul_assoc, ← zpow_add₀ aux_sym_9449, neg_add_cancel, zpow_zero, mul_one]
  set c : Fin r → k := fun l => P.val (q' l) with h_step_47321
  have hc0 : c l₀ ≠ 0 := by
    intro h
    have := P.aux_sym_1310 hC.aux_sym_7926 (h_step_30051 l₀)
    rw [show P.val (q' l₀) = 0 from h, map_zero, sub_zero, P.aux_iff_lem_967 (h_step_53183 l₀), h_step_25887] at this
    omega
  set w : Q.G := ∑ l, algebraMap Q.Φ Q.G (Q.i (u l)) * Q.j (q' l) with h_step_21501
  have h_step_48926 : Q.ι (∑ l, u l ⊗ₜ[k] q l) = Q.j t ^ e * w := by
    rw [h_step_21501, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [AuxNs161.alg_hom_eq_lem_187, h_step_55426 l, map_mul, map_zpow₀]
    ring
  have h_step_23441 : P'.aux_decl_218 0 w := P'.sum_mem_of_finset_lem_38 hC.aux_sym_3120 _ 0 _ fun l _ => by
    simpa using P'.aux_sym_1014 hM (P'.aux_sym_1816 hC.fld_124 _) (h_step_32628 _ (h_step_30051 l))
  have h_step_31578 : P'.val w = Q.i (∑ l, c l • u l) := by
    rw [map_sum]
    apply P'.aux_lem_611 hM hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
    have e1 : w - algebraMap Q.Φ Q.G (∑ l, Q.i (c l • u l)) = ∑ l, algebraMap Q.Φ Q.G (Q.i (u l)) *
        (Q.j (q' l) - algebraMap Q.Φ Q.G (P'.val (Q.j (q' l)))) := by
      rw [h_step_21501, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_step_7604 _ (h_step_30051 l), map_smul, Algebra.smul_def, h_step_47321]
      simp only [map_mul, mul_sub]
      ring
    rw [e1]
    refine P'.sum_mem_of_finset_lem_38 hC.aux_sym_3120 _ 1 _ fun l _ => ?_
    simpa using P'.aux_sym_1014 hM (P'.aux_sym_1816 hC.fld_124 _) (P'.aux_sym_1310 hC.aux_sym_7926 (h_step_32628 _ (h_step_30051 l)))
  have aux_sym_10642 : P'.val w ≠ 0 := by
    rw [h_step_31578]
    intro h
    have h2 : ∑ l, c l • u l = 0 := Q.i.toRingHom.injective (by simpa using h)
    exact hc0 (Fintype.linearIndependent_iff.1 hu c h2 l₀)
  have hw0 : w ≠ 0 := fun h => aux_sym_10642 (by
    rw [h]; exact P'.aux_lem_611 hM hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (c := 0) (Or.inl (by simp)))
  have h_step_33896 : P'.aux_sym_61 w = 0 := by
    have h0 := (P'.aux_iff_lem_967 hw0).1 h_step_23441
    by_contra aux_sym_8036
    apply aux_sym_10642
    exact P'.aux_lem_611 hM hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (c := 0) (Or.inr (by rw [map_zero, sub_zero]; omega))
  have h_step_17591 : Q.j t ^ e ≠ 0 := zpow_ne_zero _ (h_step_40439 t aux_sym_9449)
  have h_step_34292 : P'.aux_sym_61 (Q.ι (∑ l, u l ⊗ₜ[k] q l)) = e := by
    rw [h_step_48926, hM Q.Φ Q.G P' _ _ h_step_17591 hw0, P'.aux_eq_lem_11419 hM (h_step_40439 t aux_sym_9449), hP t, ht, h_step_33896]
    ring
  have h_step_49950 : Q.ι (∑ l, u l ⊗ₜ[k] q l) ≠ 0 := by rw [h_step_48926]; exact mul_ne_zero h_step_17591 hw0
  have h_step_11403 : -E P ≤ e := (P.aux_iff_lem_967 (aux_sym_2439 l₀)).1 ((hC.aux_sym_3971 k F _ _).1 (h_step_49614 l₀) P)
  set E₁ : AuxNs84 k F := E + Finsupp.single P (-e - E P) with h_step_20940
  have h_step_7532 : ∀ l, q l ∈ aux_sym_2217 k E₁ := by
    intro l
    refine (hC.aux_sym_3971 k F _ _).2 fun P'' => ?_
    by_cases h_step_40482 : P'' = P
    · rw [h_step_40482, h_step_20940, Finsupp.add_apply, Finsupp.single_eq_same]
      exact (P.aux_iff_lem_967 (aux_sym_2439 l)).2 (by have := aux_sym_2099 l; omega)
    · rw [h_step_20940, Finsupp.add_apply, Finsupp.single_eq_of_ne h_step_40482, add_zero]
      exact (hC.aux_sym_3971 k F _ _).1 (h_step_49614 l) P''
  set D₀ : AuxNs84 k F := (12 : ℤ) • X.K - E with h_step_19176
  set D₁ : AuxNs84 k F := (12 : ℤ) • X.K - E₁ with h_step_41229
  have h_step_5611 : (2 : ℤ) ≤ aux_sym_2928 k F := by exact_mod_cast hg
  have h_step_2288 := hC.fld_1093 k F X
  have h_step_47511 : D₀.aux_sym_377 = 12 * (2 * aux_sym_2928 k F - 2) - E.aux_sym_377 := by rw [h_step_19176, aux_lem_22815, aux_eq_lem_11932, h_step_2288]
  have h_step_40436 : D₁.aux_sym_377 = 12 * (2 * aux_sym_2928 k F - 2) - (E.aux_sym_377 - e - E P) := by
    rw [h_step_41229, h_step_20940, aux_lem_22815, aux_eq_lem_11932, h_step_2288, aux_lem_25787, finsupp_eq_lem_38]; ring
  obtain ⟨-, -, -, h_step_41881, -, -, -⟩ := (h_step_17689 k F X).2 D₀
  obtain ⟨η, hη, h_step_25833⟩ := h_step_41881 (by rw [h_step_47511]; linarith)
  obtain ⟨-, -, -, -, h_step_13406, -, -⟩ := (h_step_17689 k F X).2 D₁
  obtain ⟨η', aux_sym_600, h_step_41216, h_step_7990⟩ := h_step_13406 (by rw [h_step_40436]; linarith) P
  have h_step_35317 : D₁ P = 12 * X.K P + e := by
    rw [h_step_41229, h_step_20940]
    simp [Finsupp.single_eq_same]
  refine ⟨η ⊗ₜ[k] η' * ∑ l, u l ⊗ₜ[k] q l, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine mem_of_submodule_lem_48 ?_ ?_
    · have := ((h_step_17689 k F X).2 D₀).2.1 E η hη (u l) (h_step_15817 l)
      rwa [h_step_19176, sub_add_cancel, ← add_zero ((12 : ℤ) • X.K)] at this
    · have := ((h_step_17689 k F X).2 D₁).2.1 E₁ η' aux_sym_600 (q l) (h_step_7532 l)
      rwa [h_step_41229, sub_add_cancel, ← add_zero ((12 : ℤ) • X.K)] at this
  · have := (hL k F X.D 1 η η' i _ aux_sym_4074).1
    rwa [one_smul] at this
  · have h_step_27126 : algebraMap Q.Φ Q.G (Q.i η) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Q.Φ Q.G).injective]
      exact fun h => h_step_25833 (Q.i.toRingHom.injective (by simpa using h))
    intro h
    have := congrArg Q.ι h
    rw [map_mul, AuxNs161.alg_hom_eq_lem_187, map_zero] at this
    exact mul_ne_zero (mul_ne_zero h_step_27126 (h_step_40439 η' h_step_41216)) h_step_49950 this
  · have h_step_27126 : Q.i η ≠ 0 := fun h => h_step_25833 (Q.i.toRingHom.injective (by simpa using h))
    have hc : algebraMap Q.Φ Q.G (Q.i η) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Q.Φ Q.G).injective]; exact h_step_27126
    rw [map_mul, AuxNs161.alg_hom_eq_lem_187, hM Q.Φ Q.G P' _ _ (mul_ne_zero hc (h_step_40439 η' h_step_41216)) h_step_49950,
      hM Q.Φ Q.G P' _ _ hc (h_step_40439 η' h_step_41216), hC.fld_124 Q.Φ Q.G P' _ h_step_27126, hP η', h_step_34292]
    rw [h_step_35317] at h_step_7990
    linarith

end aux_sym_5167.AuxNs6291.AuxNs417
