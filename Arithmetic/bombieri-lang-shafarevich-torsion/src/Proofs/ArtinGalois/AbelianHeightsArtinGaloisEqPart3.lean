module
public import Proofs.ConvexMeasure.AbelianHeightsIntegralEqZero
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisMemPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

theorem artin_galois_eq_lem_5378 {M : ℕ} (hM : 0 < M) : LinIndepStruct8 g M := by
  intro ι F hF hK
  set K := IntermediateField.adjoin ℚ {matrixLinearDef_1310 M}
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (k : K) (x : combinatoricsGraphDef_64 g), k • x = (k : ℂ) • x := fun _ _ => rfl
  have h_step_hyp_52186 : ∀ i, ConvexMeasureNs942 (artinGaloisDef_914 M) M (F i) := fun i =>
    artin_galois_prop_lem_3078 hM (combinatorics_graph_le_lem_2118 g M (hF i))
  have hcoeff : ∀ i d m, matrixLinearDef_1414 M d m (F i) ∈ K := fun i d m => (h_step_hyp_52186 i).convex_measure_mem_lem_160 hM d m
  rw [linearIndependent_iff'] at hK ⊢
  intro s c hc
  let b := Module.Free.chooseBasis K ℂ
  have key : ∀ j, ∀ i ∈ s, b.repr (c i) j = 0 := by
    intro j
    apply hK s (fun i => b.repr (c i) j)
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_560]
    have h_step_hyp_7972 : ConvexMeasureNs942 ⊤ M (∑ i ∈ s, ((b.repr (c i) j : K) : ℂ) • F i) := by
      refine Finset.sum_induction _ (ConvexMeasureNs942 ⊤ M) (fun _ _ => ConvexMeasureNs942.add) ?_ ?_
      · simpa using artin_galois_prop_lem_3114 (g := g) (L := ⊤) M (Subfield.zero_mem _)
      · intro i _
        exact ((h_step_hyp_52186 i).mono le_top).smul (Subfield.mem_top _)
    refine h_step_hyp_7972.convex_measure_eq_zero_lem_394 hM fun d m => ?_
    have h0 := congrArg (matrixLinearDef_1414 M d m) hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h0
    let a : ι → K := fun i => ⟨matrixLinearDef_1414 M d m (F i), hcoeff i d m⟩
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

end Arithmetic2.AbelianHeights
