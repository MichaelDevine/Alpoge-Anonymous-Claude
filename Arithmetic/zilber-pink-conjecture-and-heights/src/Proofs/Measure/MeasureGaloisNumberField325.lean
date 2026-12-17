module
public import Proofs.Measure.MeasureGaloisNumberField363
import Proofs.Galois.GaloisNumberFieldMatrix42
import Proofs.Measure.MeasurableMeasureIntegrableEq42
import Proofs.Measure.MeasurableMeasureIntegrableLe44
import Proofs.Measure.MeasureIntegrableIntegralLe42
import Proofs.Finset.FinsetMod34
import Proofs.Measure.MeasureIntegrableIntegralLe39
import Proofs.Ideal.IdealRingHomDistEq
import Proofs.Ideal.IdealRingHomNnrealEq
import Proofs.Measure.MeasureDistNnreal9
import Proofs.Topology.FilterDistNnreal5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.MeasureGaloisNs222
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

namespace MeasureGaloisNs138

def AuxNs2276 {K : Type} [Field K] (W : AuxStruct53 K) (y : W.M.F) : Prop := ∀ c, y.step c ∈ W.aux_decl_72

theorem aux_lem_3200 {K : Type} [Field K] {W : AuxStruct53 K} {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) : AuxNs2276 W (W.F x) :=
  fun c => ⟨x, c, hx, rfl⟩

theorem AuxNs2276.aux_decl_82 {K : Type} [Field K] {W : AuxStruct53 K} {y : W.M.F} (h : AuxNs2276 W y) (δ θ : ℝ)
    (hδ : 0 < δ) : AuxNs2276 W (y.aux_decl_82 δ θ hδ) :=
  fun a => h _

theorem AuxNs2276.aux_decl_133 {K : Type} [Field K] {W : AuxStruct53 K} {y : W.M.F} (h : AuxNs2276 W y) (R : ℝ≥0) :
    AuxNs2276 W (y.aux_decl_133 R) := by
  intro a
  show (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then y.step a else ⊥) ∈ W.aux_decl_72
  split_ifs
  · exact W.aux_mem_lem_1565
  · exact h a
  · exact W.aux_mem_lem_1256

theorem dist_lt_lem {K : Type} [Field K] {W : AuxStruct53 K} (hm : aux_sym_127 (W.M.Sub Unit) = 1) {y : W.M.F}
    (h : AuxNs2276 W y) {ε : ℝ} (hε : 0 < ε) :
    ∃ y' : W.M.F, (Set.range y'.step).Finite ∧ AuxNs2276 W y' ∧ dist y y' < ε := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (aux_sym_6440.tendsto_nhds_lem_263 (y.aux_decl_82 (ε / 2) 0 hδ))).2 (ε / 2) hδ).exists
  refine ⟨(y.aux_decl_82 (ε / 2) 0 hδ).aux_decl_133 n, aux_sym_6440.of_nnreal_lem_439 y 0 hδ n, (h.aux_decl_82 _ _ _).aux_decl_133 _, ?_⟩
  have h1 : dist y (y.aux_decl_82 (ε / 2) 0 hδ) ≤ ε / 2 := by
    simpa [hm] using aux_sym_6440.dist_le_lem_299 (θ := 0) hδ y
  calc dist y ((y.aux_decl_82 (ε / 2) 0 hδ).aux_decl_133 n)
      ≤ dist y (y.aux_decl_82 (ε / 2) 0 hδ) + dist (y.aux_decl_82 (ε / 2) 0 hδ) ((y.aux_decl_82 (ε / 2) 0 hδ).aux_decl_133 n) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end MeasureGaloisNs138

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L) (p : aux_sym_360 L) {y z : h.W.M.F}

theorem aux_eq_lem_5341 (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F) (hy : (Set.range y.step).Finite) :
    (h.aux_sym_195 p).fld_2693 (h.W.aux_sym_192 g y) = (h.aux_sym_2198 p).aux_decl_812 g ((h.aux_sym_195 p).fld_2693 y) := by
  have h_step_27897 : (Set.range (h.W.aux_sym_192 g y).step).Finite := by
    have e : Set.range (h.W.aux_sym_192 g y).step = (fun S => (h.W.act.hom g).app Unit S) '' Set.range y.step := by
      ext U; simp [h.W.aux_sym_4406]
    rw [e]; exact hy.image _
  have hu := (h.aux_sym_195 p).fld_791 y hy
  have hw := (h.aux_sym_195 p).fld_791 _ h_step_27897
  have h_step_23694 : ∀ (S : h.W.M.Sub Unit) (β : ℝ), (h.aux_sym_7739 p).T.aux_sym_9569 β ((h.aux_sym_7739 p).aux_sym_2528 S) ∈ (h.aux_sym_7739 p).T.C Unit :=
    fun S β => (h.aux_sym_7739 p).T.aux_sym_7336 β _ ((h.aux_sym_7739 p).fld_288 S).1.1
  have key : ∀ β : ℝ, (h.aux_sym_7739 p).T.aux_sym_9569 (-β) ((h.aux_sym_7739 p).aux_sym_2528 ((h.W.aux_sym_192 g y).step β)) =
      (h.aux_sym_2198 p).app g ((h.aux_sym_7739 p).T.aux_sym_9569 (-β) ((h.aux_sym_7739 p).aux_sym_2528 (y.step β))) := by
    intro β
    rw [h.W.aux_sym_4406, ← h.aux_sym_8677 p g]
    exact ((h.aux_sym_2198 p).aux_sym_9569 g (-β) _ ((h.aux_sym_7739 p).fld_288 _).1.1).symm
  set u := ((h.aux_sym_195 p).fld_2693 y).pt.1 with h_step_24134
  set w := ((h.aux_sym_195 p).fld_2693 (h.W.aux_sym_192 g y)).pt.1 with h_step_1823
  have aux_sym_3191 : u ∈ (h.aux_sym_7739 p).T.C Unit := (h.aux_sym_7739 p).T.fld_1412 Unit ((h.aux_sym_195 p).fld_2693 y).pt.2
  have aux_sym_10000 : w ∈ (h.aux_sym_7739 p).T.C Unit := (h.aux_sym_7739 p).T.fld_1412 Unit ((h.aux_sym_195 p).fld_2693 (h.W.aux_sym_192 g y)).pt.2
  have h_step_22516 : w ≤ (h.aux_sym_2198 p).app g u := by
    refine hw.2 ?_
    rintro _ ⟨β, rfl⟩
    show (h.aux_sym_7739 p).T.aux_sym_9569 (-β) ((h.aux_sym_7739 p).aux_sym_2528 ((h.W.aux_sym_192 g y).step β)) ≤ _
    rw [key, (h.aux_sym_2198 p).aux_sym_85 g (h_step_23694 _ _) aux_sym_3191]
    exact hu.1 ⟨β, rfl⟩
  have h_step_49570 : (h.aux_sym_2198 p).app g⁻¹ w ∈ (h.aux_sym_7739 p).T.C Unit := (h.aux_sym_2198 p).mem g⁻¹ _ aux_sym_10000
  have h_step_22545 : (h.aux_sym_2198 p).app g u ≤ w := by
    have e := (h.aux_sym_2198 p).aux_eq_lem_249 g aux_sym_10000
    have : u ≤ (h.aux_sym_2198 p).app g⁻¹ w := by
      refine hu.2 ?_
      rintro _ ⟨β, rfl⟩
      show (h.aux_sym_7739 p).T.aux_sym_9569 (-β) ((h.aux_sym_7739 p).aux_sym_2528 (y.step β)) ≤ _
      rw [← (h.aux_sym_2198 p).aux_sym_85 g (h_step_23694 _ _) h_step_49570, e, ← key]
      exact hw.1 ⟨β, rfl⟩
    rw [← e]
    exact ((h.aux_sym_2198 p).aux_sym_85 g aux_sym_3191 h_step_49570).2 this
  have heq : w = (h.aux_sym_2198 p).app g u := le_antisymm h_step_22516 h_step_22545
  exact AuxNs423.ext (Subtype.ext heq)

theorem aux_eq_lem_5725 (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F) (n : (h.aux_sym_195 p).T.toAuxStruct262.X) :
    (h.aux_sym_195 p).aux_sym_344 (h.W.aux_sym_192 g y) = (h.aux_sym_2198 p).aux_decl_812 g ((h.aux_sym_195 p).aux_sym_344 y) ∧
      (h.aux_sym_195 p).b (h.W.aux_sym_192 g y) ((h.aux_sym_2198 p).aux_decl_812 g n) = (h.aux_sym_195 p).b y n := by
  refine (h.aux_sym_195 p).aux_sym_7223 ((h.aux_sym_2198 p).aux_decl_812 g) ((h.aux_sym_2198 p).aux_lem_24831 g) (h.W.aux_sym_192 g)
    (h.W.aux_lem_11934 g).continuous (fun ξ y => h.W.eq_of_nnreal_lem_290 g ξ y) (fun y => ?_)
    (fun y hy => aux_eq_lem_5341 h p g y hy) y n
  show h.W.aux_sym_192 g (y.aux_sym_366 (-y.aux_sym_181)) = (h.W.aux_sym_192 g y).aux_sym_366 (-(h.W.aux_sym_192 g y).aux_sym_181)
  rw [h.W.aux_eq_lem_2644, h.W.aux_eq_lem_14757]

theorem aux_sym_3378 (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F) :
    (h.aux_sym_195 p).aux_sym_344 (h.W.aux_sym_192 g y) = (h.aux_sym_2198 p).aux_decl_812 g ((h.aux_sym_195 p).aux_sym_344 y) :=
  (aux_eq_lem_5725 h p g y AuxNs423.o).1

theorem aux_sym_1591 (g : aux_sym_4202 aux_sym_247) (z : h.W.M.F) (n : (h.aux_sym_195 p).T.toAuxStruct262.X) :
    (h.aux_sym_195 p).b (h.W.aux_sym_192 g z) ((h.aux_sym_2198 p).aux_decl_812 g n) = (h.aux_sym_195 p).b z n :=
  (aux_eq_lem_5725 h p g z n).2

theorem dist_eq_lem_26 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) :
    dist ((h.aux_sym_195 p).aux_sym_344 (h.W.F x)) ((h.aux_sym_195 p).aux_sym_344 (h.W.F x')) = dist (h.W.F x).aux_sym_2728 (h.W.F x').aux_sym_2728 := by
  set v := h.aux_sym_195 p with aux_sym_6589
  have hex : ∀ {a b : h.W.M.F}, MeasureGaloisNs138.AuxNs2276 h.W a → MeasureGaloisNs138.AuxNs2276 h.W b → ∀ c c',
      v.aux_sym_2528 (a.step c ⊔ b.step c') = v.aux_sym_2528 (a.step c) ⊔ v.aux_sym_2528 (b.step c') := by
    intro a b ha hb c c'
    exact h.fld_2476 p _ (ha c) _ (hb c')
  have ha : MeasureGaloisNs138.AuxNs2276 h.W (h.W.F x).aux_sym_2728 := fun c => MeasureGaloisNs138.aux_lem_3200 hx _
  have hb : MeasureGaloisNs138.AuxNs2276 h.W (h.W.F x').aux_sym_2728 := fun c => MeasureGaloisNs138.aux_lem_3200 hx' _
  show dist (v.fld_2693 (h.W.F x).aux_sym_2728) (v.fld_2693 (h.W.F x').aux_sym_2728) = _
  have aux_sym_10973 : ∀ y z : h.W.M.F, dist (v.fld_2693 y) (v.fld_2693 z) ≤ dist y z := fun y z => by
    simpa using v.aux_lem_30343.dist_le_mul y z
  refine le_antisymm (aux_sym_10973 _ _) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨a', fa, pa, aux_sym_572⟩ := MeasureGaloisNs138.dist_lt_lem v.aux_sym_1852 ha (ε := ε / 4) (by positivity)
  obtain ⟨b', fb, pb, aux_sym_3338⟩ := MeasureGaloisNs138.dist_lt_lem v.aux_sym_1852 hb (ε := ε / 4) (by positivity)
  have e := AuxNs3464.dist_eq_lem_157 v fa fb (hex pa pb)
  have l1 := aux_sym_10973 (h.W.F x).aux_sym_2728 a'
  have aux_sym_1247 := aux_sym_10973 (h.W.F x').aux_sym_2728 b'
  have t1 := dist_triangle4 (h.W.F x).aux_sym_2728 a' b' (h.W.F x').aux_sym_2728
  have t2 := dist_triangle4 (v.fld_2693 a') (v.fld_2693 (h.W.F x).aux_sym_2728) (v.fld_2693 (h.W.F x').aux_sym_2728) (v.fld_2693 b')
  have c1 := dist_comm (v.fld_2693 a') (v.fld_2693 (h.W.F x).aux_sym_2728)
  have c2 := dist_comm b' (h.W.F x').aux_sym_2728
  linarith

theorem aux_le_lem_1175 (y z : h.W.M.F) : aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728 ≤ (h.aux_sym_195 p).b y ((h.aux_sym_195 p).aux_sym_344 z) :=
  ((h.aux_sym_195 p).dist_eq_zero_lem_4 y z).1

theorem aux_le_lem_10045 (y z : h.W.M.F) : aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728 ≤ aux_sym_6129 (h.auxDef_6224 p y).aux_sym_2728 (h.auxDef_6224 p z).aux_sym_2728 := by
  have e := aux_sym_5890.aux_le_lem_2150 (h.res p) y.aux_sym_2728 z.aux_sym_2728
  rw [aux_sym_5890.aux_eq_lem_12875, aux_sym_5890.aux_eq_lem_12875] at e
  exact e

end aux_sym_9833.Field.MeasureGaloisNs222
