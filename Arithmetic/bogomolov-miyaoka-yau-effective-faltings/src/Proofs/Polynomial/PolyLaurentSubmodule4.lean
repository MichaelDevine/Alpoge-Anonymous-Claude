import Proofs.Polynomial.PolyLaurentSubalgebraEq

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {g k : ℕ} {C : AuxStruct209 ℂ g}

private def complexDef_292 (C : AuxStruct209 ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem aux_eq_zero_lem_1322 (hC : C.AuxNs91) {j : ℕ} (hj : j ∈ C.aux_sym_7455) : complexDef_292 C j = 0 :=
  Subtype.ext (hC.zero j hj)

theorem aux_lem_44 (cl : AuxNs2638) (hC : C.AuxNs91) :
    ∃ e : Module.Basis {j : ℕ // j ∉ C.aux_sym_7455} ℂ C.ring, ∀ j, (e j).1 = C.f j := by
  have hli : LinearIndependent ℂ fun j : {j : ℕ // j ∉ C.aux_sym_7455} => complexDef_292 C j := by
    refine linearIndependent_iff'.2 fun s c h i hi => ?_
    have h' := congrArg (fun y : C.ring => y.1.coeff (-(i.1 : ℤ))) h
    simp only [AddSubmonoidClass.coe_finsetSum, laurent_eq_of_subalgebra_lem, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      complexDef_292, ZeroMemClass.coe_zero, HahnSeries.coeff_zero] at h'
    rw [Finset.sum_eq_single_of_mem i hi] at h'
    · simpa [hC.aux_sym_8234 _ i.2 _ i.2] using h'
    · intro j _ hj
      rw [hC.aux_sym_8234 _ j.2 _ i.2, ite_eq_right fun e => hj (Subtype.ext e).symm, smul_zero]
  refine ⟨Module.Basis.mk hli fun y _ => ?_, fun j => by rw [Module.Basis.mk_apply]; rfl⟩
  obtain ⟨m, hm⟩ := exists_of_laurent_lem_2 y.1
  have hy : y = ∑ j ∈ Finset.range (m + 1), y.1.coeff (-(j : ℤ)) • complexDef_292 C j := Subtype.ext (by
    simpa only [AddSubmonoidClass.coe_finsetSum, laurent_eq_of_subalgebra_lem, complexDef_292] using (cl g ℂ C hC).2.1 y.1 y.2 m hm)
  rw [hy]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  by_cases hj : j ∈ C.aux_sym_7455
  · rw [aux_eq_zero_lem_1322 hC hj]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

theorem submodule_subalgebra_eq_lem (cl : AuxNs2638) (aux_sym_8265 : laurentSubalgebraComplexDef_3) (hC : C.AuxNs91)
    (e : Module.Basis {j : ℕ // j ∉ C.aux_sym_7455} ℂ C.ring) (he : ∀ j, (e j).1 = C.f j) (A' : Subalgebra ℂ C.ring) {δ : ℕ}
    (hδ : Module.rank ℂ (C.ring ⧸ Subalgebra.toSubmodule A') = δ) (hk : 0 < k) (h_step_23905 : 2 * (g + δ) ≤ k) :
    Subalgebra.toSubmodule A' ⊔ Submodule.span ℂ (e '' ((Finset.range k).subtype (· ∉ C.aux_sym_7455))) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨y', hy', a, h⟩ := sum_eq_lem_676 cl aux_sym_8265 hC A' hδ hk h_step_23905 y
  have hy : y = y' + ∑ j, a j • complexDef_292 C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, laurent_eq_of_subalgebra_lem, complexDef_292] using h)
  rw [hy]
  refine Submodule.add_mem_sup hy' (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
  by_cases hj : j.1 ∈ C.aux_sym_7455
  · rw [aux_eq_zero_lem_1322 hC hj]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨j, hj⟩, by simp, Subtype.ext (he _)⟩

theorem sum_of_finset_lem_9 (cl : AuxNs2638) (hC : C.AuxNs91) (e : Module.Basis {j : ℕ // j ∉ C.aux_sym_7455} ℂ C.ring)
    (he : ∀ j, (e j).1 = C.f j) (hk : 2 * g ≤ k) (hk' : k ∉ C.aux_sym_7455)
    (a : ((Finset.range k).subtype (· ∉ C.aux_sym_7455)) → ℂ) :
    AuxNs2916 k (e ⟨k, hk'⟩ + ∑ i : ((Finset.range k).subtype (· ∉ C.aux_sym_7455)), a i • e i : C.ring).1 := by
  have hf : AuxNs2916 k (C.f k) := (((cl g ℂ C hC).2.2.2.1 k hk _).2 ⟨0, by simp [shift]⟩).2
  simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, laurent_eq_of_subalgebra_lem, he]
  refine hf.aux_lem_985 (AuxNs3860.aux_sym_39 fun i _ => AuxNs3860.smul _ fun n hn => ?_)
  have hi : i.1.1 < k := Finset.mem_range.1 (Finset.mem_subtype.1 i.2)
  exact (cl g ℂ C hC).2.2.1 _ n (by omega) (by omega)

end aux_sym_5167.aux_sym_7962.AuxNs5282
