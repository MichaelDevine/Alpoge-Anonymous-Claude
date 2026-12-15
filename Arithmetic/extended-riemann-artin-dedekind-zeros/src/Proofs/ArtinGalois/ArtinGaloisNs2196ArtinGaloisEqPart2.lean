module

public import Proofs.ArtinGalois.ArtinGaloisNs2196ZmodEq1040
public import Proofs.ArtinGalois.ArtinGaloisNs2196ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.QuantitativeTensorLiouvilleEq
public import Proofs.ArtinGalois.ArtinGaloisNs1192ArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs1680ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs2196
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150 ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : SchemesCurvesNs564 L)

theorem artin_galois_eq_of_card_lem_4 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ)
    [∀ i, NeZero (q i)] (Y : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (hcard : (Fintype.card ν : ℝ) ≤ E.sc.T)
    (h_eq_hyp_5914 : ∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) (hY : ∀ i, MatrixLinearNs1134 (Y i)) :
    E.w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth E.sc m) (fun p => a p.1 p.2) (fun i => E.w.artinGaloisDef_1058 1 (Y i)) (E.artinGaloisDef_332 a q Y) := by
  have hT : ∀ i, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a i) := fun i =>
    ⟨(h_eq_hyp_5914 i).1, (h_eq_hyp_5914 i).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (h_eq_hyp_5914 i).2.2.2.1⟩
  have h := E.ℛ.prop_fld_2346 m a q Y (fun _ => 1) hcard hT (fun i => (h_eq_hyp_5914 i).2.2.2.2) hY (fun _ => le_rfl)
  simp only [one_smul] at h
  exact h

theorem artin_galois_eq_lem_9896 {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ E.sc.n)
    {x y : ι} (hxy : x ≠ y) (a : ι → ConvexMeasureNs884 L) (h_mem_hyp_1824 : ∀ z, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (a z)) {V : ι → towerBound → 𝓞 L}
    {z : E.w.W.M.F} (h : E.w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth E.sc m) (fun p => a p.1 p.2) V z) :
    E.w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth E.sc m) (fun i => a (IsCoreArithmeticExistsPred320 x y hxy i.1) i.2)
      (fun β => V (IsCoreArithmeticExistsPred320 x y hxy β)) z := by
  have hω : E.w.ArtinGaloisNs846 (CoreArithmeticNs3364.depth E.sc m).ω := E.exp_eventually_lem_18.2.2.1.artin_galois_le_lem_506
  have hs : ∀ i : ι × (L ≃ₐ[ℚ] L), ConvexMeasureNs1910 (CoreArithmeticNs3364.depth E.sc m).n (a i.1 i.2) := by
    intro i
    rw [CoreArithmeticNs3364.artin_galois_eq_lem_5298 hm hmn]
    exact ((h_mem_hyp_1824 i.1) i.2).1
  have h2 := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs2986.tensor_liouville_eq_of_matrix_lem E.w hω (IsCoreArithmeticExistsPred320 x y hxy).symm hs h
  simpa only [Equiv.symm_symm] using h2

theorem convex_measure_eq_lem_4406 {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)]
    {X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)} (hX : E.IsArtinGaloisPropPred54 X) {x y : ι} (hxy : x ≠ y) (u : 𝓞 L) :
    ∀ z, MatrixLinearNs1134 (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => u * E.w.artinGaloisDef_1058 1 (X y) o) z) := by
  obtain ⟨g, hg1, -⟩ := ArtinGaloisNs172.ArtinGaloisNs1192.artin_galois_ne_lem_122 E.w X hX hxy u
  intro z
  by_cases hz : z = x
  · subst hz
    rw [Function.update_self, ← hg1]
    exact MatrixLinearNs1134.convex_measure_eq_lem_1760 (ArtinGaloisNs172.ArtinGaloisNs1192.artin_galois_prop_lem_1966 E.w X hX z) g
  · rw [Function.update_of_ne hz]
    exact ArtinGaloisNs172.ArtinGaloisNs1192.artin_galois_prop_lem_1966 E.w X hX z

end ArtinDedekindLSeries.ArtinGaloisNs2196

end
