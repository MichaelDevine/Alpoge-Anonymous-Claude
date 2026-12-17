module

public import Proofs.General.AuxLemmas1476
public import Proofs.Measure.MeasureIntegrableIntegralLe42
public import Proofs.Measure.MeasurableMeasureIntegrableEq50

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.AuxNs3464
open aux_sym_4249 Filter Topology

def AuxNs1693 (A : aux_sym_279) (y : A.M.F) : Prop := ∀ c, y.step c ∈ A.aux_decl_72

theorem aux_lem_13243 {A : aux_sym_279} {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) : AuxNs1693 A (A.F x) :=
  fun c => ⟨x, c, hx, rfl⟩

theorem AuxNs1693.aux_sym_366 {A : aux_sym_279} {y : A.M.F} (h : AuxNs1693 A y) (c : ℝ) :
    AuxNs1693 A (y.aux_sym_366 c) :=
  fun a => h (a - c)

theorem AuxNs1693.aux_decl_82 {A : aux_sym_279} {y : A.M.F} (h : AuxNs1693 A y) (δ θ : ℝ) (hδ : 0 < δ) :
    AuxNs1693 A (y.aux_decl_82 δ θ hδ) :=
  fun a => h _

theorem AuxNs1693.aux_decl_133 {A : aux_sym_279} {y : A.M.F} (h : AuxNs1693 A y) (R : ℝ≥0) : AuxNs1693 A (y.aux_decl_133 R) := by
  intro a
  show (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then y.step a else ⊥) ∈ A.aux_decl_72
  split_ifs
  · exact A.aux_mem_lem_1565
  · exact h a
  · exact A.aux_mem_lem_1256

theorem dist_lt_lem {A : aux_sym_279} (hm : aux_sym_127 (A.M.Sub Unit) = 1) {y : A.M.F} (h : AuxNs1693 A y) {ε : ℝ}
    (hε : 0 < ε) : ∃ y' : A.M.F, (Set.range y'.step).Finite ∧ AuxNs1693 A y' ∧ dist y y' < ε := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (aux_sym_6440.tendsto_nhds_lem_263 (y.aux_decl_82 (ε / 2) 0 hδ))).2 (ε / 2) hδ).exists
  refine ⟨(y.aux_decl_82 (ε / 2) 0 hδ).aux_decl_133 n, aux_sym_6440.of_nnreal_lem_439 y 0 hδ n, (h.aux_decl_82 _ _ _).aux_decl_133 _, ?_⟩
  have h1 : dist y (y.aux_decl_82 (ε / 2) 0 hδ) ≤ ε / 2 := by
    simpa [hm] using aux_sym_6440.dist_le_lem_299 (θ := 0) hδ y
  calc dist y ((y.aux_decl_82 (ε / 2) 0 hδ).aux_decl_133 n)
      ≤ dist y (y.aux_decl_82 (ε / 2) 0 hδ) + dist (y.aux_decl_82 (ε / 2) 0 hδ) ((y.aux_decl_82 (ε / 2) 0 hδ).aux_decl_133 n) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end aux_sym_9833.AuxNs3464
