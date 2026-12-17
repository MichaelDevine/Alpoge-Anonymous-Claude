module
public import Proofs.Measure.MeasureIntegrableIntegralEqZero2
public import Proofs.IntermediateField.IntermediateFieldMatrixRingHomMem

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

theorem aux_lem_17225 {M : ℕ} (hM : 0 < M) : intermediateFieldLinIndepComplexDef g M := by
  intro ι F hF hK
  set K := IntermediateField.adjoin ℚ {auxDef_11426 M}
  have aux_sym_4595 : ∀ (k : K) (x : aux_sym_765 g), k • x = (k : ℂ) • x := fun _ _ => rfl
  have h_step_46198 : ∀ i, AuxNs3064 (aux_sym_6098 M) M (F i) := fun i =>
    aux_lem_32849 hM (aux_le_lem_7236 g M (hF i))
  have hcoeff : ∀ i d m, measureIntegralLinearMapDef M d m (F i) ∈ K := fun i d m => (h_step_46198 i).mem_of_subfield_complex_lem_7 hM d m
  rw [linearIndependent_iff'] at hK ⊢
  intro s c hc
  let b := Module.Free.chooseBasis K ℂ
  have key : ∀ j, ∀ i ∈ s, b.repr (c i) j = 0 := by
    intro j
    apply hK s (fun i => b.repr (c i) j)
    simp only [aux_sym_4595]
    have h_step_7003 : AuxNs3064 ⊤ M (∑ i ∈ s, ((b.repr (c i) j : K) : ℂ) • F i) := by
      refine Finset.sum_induction _ (AuxNs3064 ⊤ M) (fun _ _ => AuxNs3064.add) ?_ ?_
      · simpa using alg_hom_complex_of_subfield_lem (g := g) (L := ⊤) M (Subfield.zero_mem _)
      · intro i _
        exact ((h_step_46198 i).mono le_top).smul (Subfield.mem_top _)
    refine h_step_7003.aux_eq_zero_lem_725 hM fun d m => ?_
    have h0 := congrArg (measureIntegralLinearMapDef M d m) hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h0
    let a : ι → K := fun i => ⟨measureIntegralLinearMapDef M d m (F i), hcoeff i d m⟩
    have h1 : ∑ i ∈ s, a i • c i = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_comm]
      rfl
    have h2 := congrArg (fun z => b.repr z j) h1
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    have h3 : ∑ i ∈ s, (a i : ℂ) * ((b.repr (c i) j : K) : ℂ) = 0 := by
      have := congrArg (fun z : K => (z : ℂ)) h2
      push_cast at this
      exact this
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  intro i hi
  exact (b.repr.map_eq_zero_iff).1 (Finsupp.ext fun j => key j i hi)

end aux_sym_5167.aux_sym_6953
