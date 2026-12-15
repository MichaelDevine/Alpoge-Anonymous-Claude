module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs708

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs2204
open MvPolynomial

structure ComplexAnalyticNs64 (S : MatrixLinearNs708) (O : ValuationSubring S.E) : Type where
  o : Fin (S.r + 1)
  e : Fin (S.r + 1) → S.E
  mvpolyPolyCardDef_18 : S.ω.IsAbelianHeightsEqZeroPred8 o e
  val_fld_4182 : (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e
  integral : ∀ l, e l ∈ O
  add : ∀ (p q : S.G.CoreArithmeticNs62 S.E) x y (γ γ' : O.ValueGroup), p.ConvexMeasureNs74 x → q.ConvexMeasureNs74 y → x o = 1 → y o = 1 → γ < 1 →
    γ' < 1 → (∀ l, O.valuation (x l - e l) ≤ γ) → (∀ l, O.valuation (y l - e l) ≤ γ') →
    ∃ z, (p + q).ConvexMeasureNs74 z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ'

namespace ComplexAnalyticNs64
variable {S : MatrixLinearNs708} {O : ValuationSubring S.E} (C : ComplexAnalyticNs64 S O)

def combinatorics_graph_eq_of_finrank_lem (Y : S.G.CoreArithmeticNs62 S.E) : Fin (S.r + 1) → S.E :=
  open Classical in if h : ∃ y, Y.ConvexMeasureNs74 y ∧ y C.o = 1 then h.choose else C.e

def size (Y : S.G.CoreArithmeticNs62 S.E) : O.ValueGroup :=
  Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (C.combinatorics_graph_eq_of_finrank_lem Y l - C.e l)

def ConvexMeasurePermNs (Y : S.G.CoreArithmeticNs62 S.E) : Prop :=
  ∃ y, Y.ConvexMeasureNs74 y ∧ y C.o = 1 ∧ ∀ l, O.valuation (y l - C.e l) < 1

theorem polynomial_rings_exists_lem_54 {Y : S.G.CoreArithmeticNs62 S.E} {y} (hY : Y.ConvexMeasureNs74 y) (hy : y C.o = 1) : C.combinatorics_graph_eq_of_finrank_lem Y = y := by
  have h : ∃ y, Y.ConvexMeasureNs74 y ∧ y C.o = 1 := ⟨y, hY, hy⟩
  unfold combinatorics_graph_eq_of_finrank_lem
  rw [dif_pos h]
  obtain ⟨hz, h_coeff_ne_hyp⟩ := h.choose_spec
  obtain ⟨u, -, hu⟩ := hz.artin_galois_ne_zero_lem_280 hY
  have hu1 : u = 1 := by simpa [hu, h_coeff_ne_hyp] using hy
  rw [hu1, one_smul] at hu
  exact hu.symm

theorem ConvexMeasurePermNs.convex_measure_prop_lem_1812 {Y : S.G.CoreArithmeticNs62 S.E} (h : C.ConvexMeasurePermNs Y) : Y.ConvexMeasureNs74 (C.combinatorics_graph_eq_of_finrank_lem Y) ∧ C.combinatorics_graph_eq_of_finrank_lem Y C.o = 1 := by
  obtain ⟨y, hY, hy, -⟩ := h
  rw [C.polynomial_rings_exists_lem_54 hY hy]
  exact ⟨hY, hy⟩

theorem val_iff_lem_58 (Y : S.G.CoreArithmeticNs62 S.E) (γ : O.ValueGroup) :
    C.size Y ≤ γ ↔ ∀ l, O.valuation (C.combinatorics_graph_eq_of_finrank_lem Y l - C.e l) ≤ γ := by
  simp [size, Finset.sup'_le_iff]

theorem val_exists_lem_82 (Y : S.G.CoreArithmeticNs62 S.E) : ∃ l, C.size Y = O.valuation (C.combinatorics_graph_eq_of_finrank_lem Y l - C.e l) := by
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun l => O.valuation (C.combinatorics_graph_eq_of_finrank_lem Y l - C.e l)
  exact ⟨l, hl⟩

theorem ConvexMeasurePermNs.polynomial_rings_lt_lem_192 {Y : S.G.CoreArithmeticNs62 S.E} (h : C.ConvexMeasurePermNs Y) : C.size Y < 1 := by
  obtain ⟨y, hY, hy, hl⟩ := h
  rw [size, Finset.sup'_lt_iff]
  intro l _
  rw [C.polynomial_rings_exists_lem_54 hY hy]
  exact hl l

theorem polynomial_rings_prop_lem_1034 {Y : S.G.CoreArithmeticNs62 S.E} {y} (hY : Y.ConvexMeasureNs74 y) (hy : y C.o = 1) (h : C.size Y < 1) :
    C.ConvexMeasurePermNs Y := by
  refine ⟨y, hY, hy, fun l => lt_of_le_of_lt ?_ h⟩
  rw [← C.polynomial_rings_exists_lem_54 hY hy]
  exact (C.val_iff_lem_58 Y _).1 le_rfl l

theorem polynomial_rings_eq_zero_lem_320 : C.combinatorics_graph_eq_of_finrank_lem 0 = C.e := C.polynomial_rings_exists_lem_54 C.val_fld_4182 C.mvpolyPolyCardDef_18.2.1

theorem polynomial_rings_eq_zero_lem_6 : C.size 0 = 0 := by
  refine le_antisymm ?_ zero_le'
  rw [val_iff_lem_58, polynomial_rings_eq_zero_lem_320]
  intro l
  simp

theorem ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_234 {Y : S.G.CoreArithmeticNs62 S.E} (h : C.ConvexMeasurePermNs Y) (h0 : C.size Y = 0) : Y = 0 := by
  obtain ⟨hY, -⟩ := h.convex_measure_prop_lem_1812
  have he : C.combinatorics_graph_eq_of_finrank_lem Y = C.e := by
    funext l
    have hl := (C.val_iff_lem_58 Y 0).1 h0.le l
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm hl zero_le'))
  rw [he] at hY
  exact hY.ext C.val_fld_4182

theorem polynomial_rings_eq_lem_6956 {u : S.G.CoreArithmeticNs62 S.E} (h : S.CoreArithmeticNs22 O u 0) : C.ConvexMeasurePermNs u := by
  obtain ⟨x, y, hx, hy, ⟨h_eq_hyp_5250, o', -, h_step_hyp_9638⟩, hxy⟩ := h
  obtain ⟨c, -, rfl⟩ := C.val_fld_4182.artin_galois_ne_zero_lem_280 hy
  have he : ∀ l, O.valuation (C.e l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (C.integral l)
  have hxl : ∀ l, O.valuation (x l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (h_eq_hyp_5250 l)
  have h_ne_hyp_284 : C.e C.o = 1 := C.mvpolyPolyCardDef_18.2.1
  have hdiff : ∀ l, O.valuation (x l - c * C.e l) < 1 := fun l => by simpa using hxy l
  have hc : 1 ≤ O.valuation c := by
    by_contra hc
    push_neg at hc
    have h1 : O.valuation (c * C.e o') < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (he o')) hc
    have h2 : O.valuation (x o') < 1 :=
      calc O.valuation (x o') = O.valuation ((x o' - c * C.e o') + c * C.e o') := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (hdiff o') h1
    exact h2.ne h_step_hyp_9638
  have matrix_linear_eq_lem_10524 : O.valuation (x C.o - c) < 1 := by simpa [h_ne_hyp_284] using hdiff C.o
  have hxo : O.valuation (x C.o) = 1 := by
    have hxc : O.valuation (x C.o) = O.valuation c :=
      calc O.valuation (x C.o) = O.valuation ((x C.o - c) + c) := by congr 1; ring
        _ = O.valuation c := Valuation.map_add_eq_of_lt_right _ (lt_of_lt_of_le matrix_linear_eq_lem_10524 hc)
    exact le_antisymm (hxl _) (hxc ▸ hc)
  have hx0 : x C.o ≠ 0 := fun h0 => by simp [h0] at hxo
  refine ⟨(x C.o)⁻¹ • x, hx.smul (inv_ne_zero hx0), by simp [hx0], fun l => ?_⟩
  have coreArithmeticDef_2274 : ((x C.o)⁻¹ • x) l - C.e l = (x C.o)⁻¹ * ((x l - c * C.e l) - (x C.o - c) * C.e l) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [coreArithmeticDef_2274, map_mul, map_inv₀, hxo, inv_one, one_mul]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hdiff l) ?_)
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (he l)) matrix_linear_eq_lem_10524

theorem ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_4 {Q : S.G.CoreArithmeticNs62 S.E} (h : C.ConvexMeasurePermNs Q) (m : ℕ) : C.ConvexMeasurePermNs (m • Q) ∧
    ∀ l, O.valuation (C.combinatorics_graph_eq_of_finrank_lem (m • Q) l - C.e l - m * (C.combinatorics_graph_eq_of_finrank_lem Q l - C.e l)) ≤ C.size Q * C.size Q := by
  obtain ⟨hQ, h_le_hyp_1082⟩ := h.convex_measure_prop_lem_1812
  have hs := h.polynomial_rings_lt_lem_192
  have artin_galois_eq_lem_3756 : ∀ l, O.valuation (C.combinatorics_graph_eq_of_finrank_lem Q l - C.e l) ≤ C.size Q := (C.val_iff_lem_58 Q _).1 le_rfl
  have hss : C.size Q * C.size Q ≤ C.size Q := mul_le_of_le_one_left' hs.le
  induction m with
  | zero =>
    rw [zero_nsmul, C.polynomial_rings_eq_zero_lem_320]
    refine ⟨⟨C.e, C.val_fld_4182, C.mvpolyPolyCardDef_18.2.1, fun l => by simp⟩, fun l => by simp⟩
  | succ m ih =>
    obtain ⟨hm, hml⟩ := ih
    obtain ⟨hM, h_step_hyp_568⟩ := hm.convex_measure_prop_lem_1812
    have core_arithmetic_eq_lem_15176 : O.valuation (m : S.E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O m)
    have hx : ∀ l, O.valuation (C.combinatorics_graph_eq_of_finrank_lem (m • Q) l - C.e l) ≤ C.size Q := fun l =>
      calc O.valuation (C.combinatorics_graph_eq_of_finrank_lem (m • Q) l - C.e l)
          = O.valuation ((C.combinatorics_graph_eq_of_finrank_lem (m • Q) l - C.e l - m * (C.combinatorics_graph_eq_of_finrank_lem Q l - C.e l)) +
              m * (C.combinatorics_graph_eq_of_finrank_lem Q l - C.e l)) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ C.size Q := max_le ((hml l).trans hss)
            (by rw [map_mul]; exact (mul_le_of_le_one_left' core_arithmetic_eq_lem_15176).trans (artin_galois_eq_lem_3756 l))
    obtain ⟨z, hz, h_coeff_ne_hyp, h_log_height_finrank_le_hyp⟩ := C.add (m • Q) Q _ _ (C.size Q) (C.size Q) hM hQ h_step_hyp_568 h_le_hyp_1082 hs hs hx artin_galois_eq_lem_3756
    rw [succ_nsmul, C.polynomial_rings_exists_lem_54 hz h_coeff_ne_hyp]
    refine ⟨⟨z, hz, h_coeff_ne_hyp, fun l => ?_⟩, fun l => ?_⟩
    · refine lt_of_le_of_lt ?_ hs
      calc O.valuation (z l - C.e l)
          = O.valuation ((z l - C.combinatorics_graph_eq_of_finrank_lem (m • Q) l - C.combinatorics_graph_eq_of_finrank_lem Q l + C.e l) +
              ((C.combinatorics_graph_eq_of_finrank_lem (m • Q) l - C.e l) + (C.combinatorics_graph_eq_of_finrank_lem Q l - C.e l))) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ C.size Q := max_le ((h_log_height_finrank_le_hyp l).trans hss)
            ((Valuation.map_add _ _ _).trans (max_le (hx l) (artin_galois_eq_lem_3756 l)))
    · push_cast
      calc O.valuation (z l - C.e l - (m + 1) * (C.combinatorics_graph_eq_of_finrank_lem Q l - C.e l))
          = O.valuation ((z l - C.combinatorics_graph_eq_of_finrank_lem (m • Q) l - C.combinatorics_graph_eq_of_finrank_lem Q l + C.e l) +
              (C.combinatorics_graph_eq_of_finrank_lem (m • Q) l - C.e l - m * (C.combinatorics_graph_eq_of_finrank_lem Q l - C.e l))) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le (h_log_height_finrank_le_hyp l) (hml l)

theorem ConvexMeasurePermNs.val_le_lem_212 {Q : S.G.CoreArithmeticNs62 S.E} (h : C.ConvexMeasurePermNs Q) (m : ℕ) :
    C.size (m • Q) ≤ max (O.valuation (m : S.E)) (C.size Q) * C.size Q := by
  obtain ⟨-, hml⟩ := ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_4 C h m
  rw [val_iff_lem_58]
  intro l
  have artin_galois_eq_lem_3756 := (C.val_iff_lem_58 Q _).1 le_rfl l
  calc O.valuation (C.combinatorics_graph_eq_of_finrank_lem (m • Q) l - C.e l)
      = O.valuation ((C.combinatorics_graph_eq_of_finrank_lem (m • Q) l - C.e l - m * (C.combinatorics_graph_eq_of_finrank_lem Q l - C.e l)) +
          m * (C.combinatorics_graph_eq_of_finrank_lem Q l - C.e l)) := by congr 1; ring
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ ≤ _ := max_le ((hml l).trans (mul_le_mul' (le_max_right _ _) le_rfl))
        (by rw [map_mul]; exact mul_le_mul' (le_max_left _ _) artin_galois_eq_lem_3756)

end ComplexAnalyticNs64
end Corollaries.LogCotangent.PolynomialRingsNs2204
