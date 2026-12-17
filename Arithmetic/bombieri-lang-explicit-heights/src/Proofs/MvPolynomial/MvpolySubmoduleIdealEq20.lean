module
public import Proofs.MvPolynomial.MvpolyPolyMatrix120

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs3220

open MvPolynomial

namespace AuxNs2767

theorem coeff_eq_of_mvpoly_lem_31 {σ K : Type} [Field K] {f : MvPolynomial σ K} (hf : f.IsHomogeneous 0) :
    f = C (f.coeff 0) :=
  (totalDegree_eq_zero_iff_eq_C).mp (Nat.le_zero.mp (hf.totalDegree_le))

end AuxNs2767

theorem aux_lem_19231 : AuxNs2767 := by
  intro q N ι K _ _ _ f hf hz g _
  have hc : ∀ a, f a = C ((f a).coeff 0) := fun a => AuxNs2767.coeff_eq_of_mvpoly_lem_31 (hf a)
  obtain ⟨a, ha⟩ : ∃ a, (f a).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := hz (fun _ => 1) (fun a => by rw [hc a, h a]; simp)
    exact one_ne_zero (congrFun h1 0)
  have hu : IsUnit (f a) := by
    rw [hc a]
    exact ha.isUnit.map C
  have hmem : f a ∈ Ideal.span (Set.range f) := Ideal.subset_span (Set.mem_range_self a)
  rw [Ideal.eq_top_of_isUnit_mem _ hmem hu]
  exact Submodule.mem_top

end aux_sym_5167.AuxNs409.AuxNs3220
