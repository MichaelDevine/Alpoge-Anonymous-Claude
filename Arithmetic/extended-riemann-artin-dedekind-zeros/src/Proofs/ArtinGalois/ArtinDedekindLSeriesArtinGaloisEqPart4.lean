module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}

namespace ArtinGaloisNs1672

variable (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) (v : R.supp → Fin ArtinGaloisNs846.I → SchemesCurvesNs564.ConvexMeasureNs1294 L)
  (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q')

open Classical in
def IsArtinGaloisEqZeroPred10 (p : CoreArithmeticNs226 L) : (R.prop_fld_288 p).X :=
  if hp : p ∈ R.supp then
    if K₀ < (p.1.P : ℕ) then (R.prop_fld_288 p).nu_2 (R.convexMeasureDef_140 p hp (v ⟨p, hp⟩) X artinGaloisDef_1172) else (R.prop_fld_288 p).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)
  else Chain2.o

theorem artin_galois_eq_zero_lem_672 (p : CoreArithmeticNs226 L) : (R.prop_fld_288 p).convex_measure_eq_lem_7024 (R.IsArtinGaloisEqZeroPred10 v X artinGaloisDef_1172 p) = 0 := by
  unfold IsArtinGaloisEqZeroPred10
  split_ifs
  · exact ((R.prop_fld_288 p).norm_iff_lem.abs_eq_zero_lem_218 _ (R.artinGaloisDef_656 X artinGaloisDef_1172)).2.1
  · exact ((R.prop_fld_288 p).norm_iff_lem.abs_eq_zero_lem_218 _ (R.artinGaloisDef_656 X artinGaloisDef_1172)).2.1
  · exact (R.prop_fld_288 p).norm_iff_lem.convex_measure_eq_zero_lem_570

def artinGaloisDef_1088 : ArtinGaloisNs296 R.prop_fld_288 where
  supp := R.supp
  n := R.IsArtinGaloisEqZeroPred10 v X artinGaloisDef_1172
  convex_measure_eq_lem_7024 := R.artin_galois_eq_zero_lem_672 v X artinGaloisDef_1172

open Classical in
def artinGaloisDef_390 : ArtinGaloisNs296 R.prop_fld_288 where
  supp := R.supp
  n := fun p => if K₀ < (p.1.P : ℕ) then Chain2.o else R.IsArtinGaloisEqZeroPred10 v X artinGaloisDef_1172 p
  convex_measure_eq_lem_7024 := fun p => by
    split_ifs
    · exact (R.prop_fld_288 p).norm_iff_lem.convex_measure_eq_zero_lem_570
    · exact R.artin_galois_eq_zero_lem_672 v X artinGaloisDef_1172 p

theorem artin_galois_eq_lem_5884 (p : R.supp) (hp : K₀ < (p.1.1.P : ℕ)) :
    R.IsArtinGaloisEqZeroPred10 v X artinGaloisDef_1172 p.1 = (R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) := by
  unfold IsArtinGaloisEqZeroPred10
  rw [dif_pos p.2, if_pos hp]

theorem artin_galois_eq_lem_3294 (p : R.supp) (hp : (p.1.1.P : ℕ) = Q) :
    R.IsArtinGaloisEqZeroPred10 v X artinGaloisDef_1172 p.1 = (R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172) := by
  have hQ := R.prop_fld_1034
  unfold IsArtinGaloisEqZeroPred10
  rw [dif_pos p.2, if_neg (by omega)]

theorem artin_galois_eq_lem_4330 {p : CoreArithmeticNs226 L} (hp : p ∈ R.combinatorics_graph_prop_lem_72) : (R.artinGaloisDef_390 v X artinGaloisDef_1172).n p = Chain2.o := by
  have h := (Finset.mem_filter.1 hp).2
  simp only [artinGaloisDef_390, if_pos h]

theorem artin_galois_eq_lem_9446 {p : CoreArithmeticNs226 L} (hp : p ∈ R.artinGaloisDef_1540) : (R.artinGaloisDef_390 v X artinGaloisDef_1172).n p = (R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p := by
  have h := (Finset.mem_filter.1 hp).2
  have hQ := R.prop_fld_1034
  simp only [artinGaloisDef_390, artinGaloisDef_1088, if_neg (show ¬ K₀ < (p.1.P : ℕ) by omega)]

open Classical in
theorem disjoint_abs_lt_lem : R.combinatorics_graph_prop_lem_72 ∪ R.artinGaloisDef_1540 = R.supp := by
  ext p
  simp only [combinatorics_graph_prop_lem_72, artinGaloisDef_1540, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro hp
    by_cases h : K₀ < (p.1.P : ℕ)
    · exact Or.inl ⟨hp, h⟩
    · right
      refine ⟨hp, ?_⟩
      rcases (R.mem_supp p).1 hp with h' | h'
      · exact absurd h'.1 h
      · exact h'

theorem disjoint_eq_lem_16 : Disjoint R.combinatorics_graph_prop_lem_72 R.artinGaloisDef_1540 := by
  have hQ := R.prop_fld_1034
  refine Finset.disjoint_filter.2 fun p _ h1 h2 => ?_
  omega

theorem sum_eq_lem_1050 (f : CoreArithmeticNs226 L → ℝ) : ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, f p.1 = ∑ p ∈ R.combinatorics_graph_prop_lem_72, f p := by
  unfold card_le_of_mvpoly_poly_lem_20 combinatorics_graph_prop_lem_72
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach R.supp (fun p => if K₀ < (p.1.P : ℕ) then f p else 0)

theorem sum_lt_lem_152 (f : CoreArithmeticNs226 L → ℝ) : ∑ p ∈ R.artinGaloisDef_78, f p.1 = ∑ p ∈ R.artinGaloisDef_1540, f p := by
  unfold artinGaloisDef_78 artinGaloisDef_1540
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach R.supp (fun p => if (p.1.P : ℕ) = Q then f p else 0)

theorem artin_galois_lt_lem_646 {p : R.supp} (hp : p ∈ R.card_le_of_mvpoly_poly_lem_20) : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.1 hp).2

theorem artin_galois_eq_lem_4388 {p : R.supp} (hp : p ∈ R.artinGaloisDef_78) : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2

end ArtinGaloisNs1672

end ArtinDedekindLSeries
