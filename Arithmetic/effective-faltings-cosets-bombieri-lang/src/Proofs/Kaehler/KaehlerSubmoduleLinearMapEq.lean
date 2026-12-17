module
public import Proofs.NumberField.NumberFieldDerivationKaehler

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

private theorem submodule_eq_lem_11 (n : ℕ) :
    Submodule.span K (Set.range (wedgeD_2 k (K := K) n)) = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← exteriorPower.ιMulti_span_of_span (R := K) (n := n) (M := Ω[K⁄k])
    (KaehlerDifferential.span_range_derivation k K)]
  refine Submodule.span_mono ?_
  rintro _ ⟨a, ha, rfl⟩
  choose z hz using fun i => ha (Set.mem_range_self i)
  exact ⟨z, by simp only [wedgeD_2, hz]⟩

private theorem submodule_eq_lem_18 (n m : ℕ) :
    Submodule.span K (Set.range fun z : Fin m → Fin n → K =>
      (PiTensorProduct.tprod K fun e => wedgeD_2 k n (z e) : PluriFormInternal k K n m)) = ⊤ := by
  have h : (Submodule.span K (Set.range fun z : Fin m → Fin n → K =>
      (PiTensorProduct.tprod K fun e => wedgeD_2 k n (z e) : PluriFormInternal k K n m))).mkQ = 0 :=
    PiTensorProduct.ext_of_span_eq_top (g := fun (_ : Fin m) (z : Fin n → K) => wedgeD_2 k n z)
      (fun _ => submodule_eq_lem_11 k n) fun z => by
        rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span ⟨z, rfl⟩
  rw [← Submodule.ker_mkQ (Submodule.span K _), h, LinearMap.ker_zero]

theorem aux_lem_5614 : auxDef_9994 := by
  intro k K _ _ _ n m ω
  have hω : ω ∈ Submodule.span K (Set.range fun z : Fin m → Fin n → K =>
      (PiTensorProduct.tprod K fun e => wedgeD_2 k n (z e) : PluriFormInternal k K n m)) := by
    rw [submodule_eq_lem_18]
    trivial
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hω
  let e := c.support.equivFin
  refine ⟨c.support.card, fun a => c (e.symm a), fun a => (e.symm a : Fin m → Fin n → K),
    fun _ => trivial, fun _ _ _ => trivial, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_coe_sort, ← Equiv.sum_comp e.symm]

end aux_sym_5167.V.aux_sym_956
