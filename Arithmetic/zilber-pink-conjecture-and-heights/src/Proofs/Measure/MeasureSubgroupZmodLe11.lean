module
public import Proofs.Measure.MeasureSubgroupZmod7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense]
variable {I₀ : Finset aux_sym_247} {G : Subgroup auxDef_4947} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : aux_sym_3096 p W.M}

theorem le_of_nnreal_lem_156 (hG : ∀ g ∈ G, aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) {η : ℝ} {u u' : W.M.F} (hu : AuxNs3398 I₀ η u)
    (hu' : AuxNs3398 I₀ η u') (θ : ℝ≥0) :
    (subgroupZmodNnrealDef_3 I₀ G s t w θ u + subgroupZmodNnrealDef_3 I₀ G s t w θ u') / 2 ≤
      subgroupZmodNnrealDef_3 I₀ G s t w θ (mid u u') + 2 * η * (t * aux_sym_2804 w) := by
  have hfix : ∀ x : W.M.F, aux_sym_34 (aux_sym_9859 I₀) (aux_decl_921 (aux_sym_9859 I₀) x) := fun x =>
    (dist_le_lem_121 (aux_lem_5172 (aux_sym_9859 I₀)).1 (aux_lem_5172 (aux_sym_9859 I₀)).2 x).1
  set v := aux_decl_921 (aux_sym_9859 I₀) u with h_step_46596
  set v' := aux_decl_921 (aux_sym_9859 I₀) u' with h_step_28695
  have aux_sym_6589 : aux_sym_34 (aux_sym_9859 I₀) v := hfix u
  have hv' : aux_sym_34 (aux_sym_9859 I₀) v' := hfix u'
  have hm : aux_sym_34 (aux_sym_9859 I₀) (mid v v') :=
    (AuxNs5943.aux_sym_571 (aux_lem_5172 (aux_sym_9859 I₀)).1 (aux_lem_5172 (aux_sym_9859 I₀)).2).convex v aux_sym_6589 v' hv' (1 / 2)
      ⟨by norm_num, by norm_num⟩
  have hmid : mid v v' ⊞₂ θ • finsetDef_215 W I₀ = mid (v ⊞₂ θ • finsetDef_215 W I₀) (v' ⊞₂ θ • finsetDef_215 W I₀) := by
    have := eq_of_nnreal_lem_462 (W := W) (hG 1 G.one_mem) aux_sym_6589 hv' θ
    simpa only [one_smul] using this
  have hc := aux_lem_19694 (G := G) (s := s) (t := t) (w := w) (v ⊞₂ θ • finsetDef_215 W I₀)
    (v' ⊞₂ θ • finsetDef_215 W I₀) (1 / 2) ⟨by norm_num, by norm_num⟩
  have h3 : (subgroupZmodNnrealDef_3 I₀ G s t w θ v + subgroupZmodNnrealDef_3 I₀ G s t w θ v') / 2 ≤
      subgroupZmodNnrealDef_3 I₀ G s t w θ (mid v v') := by
    rw [eq_of_nnreal_lem_363 hG aux_sym_6589 θ, eq_of_nnreal_lem_363 hG hv' θ, eq_of_nnreal_lem_363 hG hm θ, hmid]
    have e : mid (v ⊞₂ θ • finsetDef_215 W I₀) (v' ⊞₂ θ • finsetDef_215 W I₀) =
        aux_sym_3431 (v ⊞₂ θ • finsetDef_215 W I₀) (v' ⊞₂ θ • finsetDef_215 W I₀) (1 / 2) := rfl
    rw [e]
    linarith
  have h1 := dist_le_of_nnreal_lem_35 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ u v
  have h2 := dist_le_of_nnreal_lem_35 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ u' v'
  have h4 := dist_le_of_nnreal_lem_35 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ (mid v v') (mid u u')
  have h5 : dist (mid v v') (mid u u') ≤ (dist u v + dist u' v') / 2 := by
    rw [aux_sym_10020.nnreal_eq_lem_27, aux_sym_10020.nnreal_eq_lem_27, aux_sym_10020.dist_eq_of_nnreal_lem]
    have hb := aux_sym_10020.dist_lem_19 v v' u u'
    rw [dist_comm v u, dist_comm v' u'] at hb
    have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [this]
    linarith
  have hL : 0 ≤ (t : ℝ) * aux_sym_2804 w := mul_nonneg t.2 (aux_sym_6881 w)
  have hη : 0 ≤ η := le_trans dist_nonneg hu
  have aux_sym_5336 := mul_le_mul_of_nonneg_left (show dist u v ≤ η from hu) hL
  have aux_sym_5555 := mul_le_mul_of_nonneg_left (show dist u' v' ≤ η from hu') hL
  have hu0 : dist u v ≤ η := hu
  have h_step_42436 : dist u' v' ≤ η := hu'
  have aux_sym_3657 : (t : ℝ) * aux_sym_2804 w * dist (mid v v') (mid u u') ≤ (t : ℝ) * aux_sym_2804 w * η := by
    apply mul_le_mul_of_nonneg_left _ hL
    linarith
  nlinarith

theorem nnreal_le_lem_81 (hG : ∀ g ∈ G, aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) {η : ℝ} {u : W.M.F} (hu : AuxNs3398 I₀ η u)
    (e : ℝ≥0) :
    subgroupZmodNnrealDef_3 I₀ G s t w (1 / 2 + e) (u ⊞₂ (1 / 2 : ℝ≥0) • aux_sym_9505 W (aux_sym_9859 I₀)) ≤
      subgroupZmodNnrealDef_3 I₀ G s t w e u + 2 * η * (t * aux_sym_2804 w) := by
  have hfix : ∀ x : W.M.F, aux_sym_34 (aux_sym_9859 I₀) (aux_decl_921 (aux_sym_9859 I₀) x) := fun x =>
    (dist_le_lem_121 (aux_lem_5172 (aux_sym_9859 I₀)).1 (aux_lem_5172 (aux_sym_9859 I₀)).2 x).1
  set v := aux_decl_921 (aux_sym_9859 I₀) u with h_step_46596
  have aux_sym_6589 : aux_sym_34 (aux_sym_9859 I₀) v := hfix u
  have e1 : subgroupZmodNnrealDef_3 I₀ G s t w (1 / 2 + e) (v ⊞₂ (1 / 2 : ℝ≥0) • aux_sym_9505 W (aux_sym_9859 I₀)) =
      subgroupZmodNnrealDef_3 I₀ G s t w e v := by
    unfold subgroupZmodNnrealDef_3
    refine Finset.expect_congr rfl fun g _ => ?_
    rw [nnreal_eq_lem_58 (hG g g.2) aux_sym_6589 e]
  have h1 := dist_le_of_nnreal_lem_35 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) (1 / 2 + e)
    (u ⊞₂ (1 / 2 : ℝ≥0) • aux_sym_9505 W (aux_sym_9859 I₀)) (v ⊞₂ (1 / 2 : ℝ≥0) • aux_sym_9505 W (aux_sym_9859 I₀))
  have h2 := dist_le_of_nnreal_lem_35 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e v u
  have hd : dist (u ⊞₂ (1 / 2 : ℝ≥0) • aux_sym_9505 W (aux_sym_9859 I₀)) (v ⊞₂ (1 / 2 : ℝ≥0) • aux_sym_9505 W (aux_sym_9859 I₀)) ≤ dist u v := by
    have := aux_sym_10020.dist_lem_19 u ((1 / 2 : ℝ≥0) • aux_sym_9505 W (aux_sym_9859 I₀)) v ((1 / 2 : ℝ≥0) • aux_sym_9505 W (aux_sym_9859 I₀))
    simpa using this
  have hL : 0 ≤ (t : ℝ) * aux_sym_2804 w := mul_nonneg t.2 (aux_sym_6881 w)
  have aux_sym_5336 := mul_le_mul_of_nonneg_left (le_trans hd hu) hL
  have aux_sym_5555 := mul_le_mul_of_nonneg_left (show dist v u ≤ η by rw [dist_comm]; exact hu) hL
  rw [e1] at h1
  nlinarith

theorem le_of_dist_nnreal_lem_4 (hG : ∀ g ∈ G, aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) {η : ℝ} {u : W.M.F} (hu : AuxNs3134 u)
    (hη : AuxNs3398 I₀ η u) (e : ℝ≥0) (hx : AuxNs3398 I₀ η (aux_sym_4249.aux_sym_1256.aux_sym_23 W e u))
    (hpr : dist (Lift.subgroupDef_10 G (aux_decl_921 (aux_sym_9859 I₀) u ⊞₂ e • finsetDef_215 W I₀)) (aux_decl_921 (aux_sym_9859 I₀) (aux_decl_921 (aux_sym_9859 I₀) u ⊞₂ e • finsetDef_215 W I₀)) ≤ η) :
    subgroupZmodNnrealDef_3 I₀ G s t w e u ≤ AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p s) (t • aux_sym_4249.aux_sym_1256.aux_sym_23 W e u) w + 5 * η * (t * aux_sym_2804 w) := by
  have hfix : ∀ x : W.M.F, aux_sym_34 (aux_sym_9859 I₀) (aux_decl_921 (aux_sym_9859 I₀) x) := fun x =>
    (dist_le_lem_121 (aux_lem_5172 (aux_sym_9859 I₀)).1 (aux_lem_5172 (aux_sym_9859 I₀)).2 x).1
  set v := aux_decl_921 (aux_sym_9859 I₀) u with h_step_46596
  have aux_sym_6589 : aux_sym_34 (aux_sym_9859 I₀) v := hfix u
  have hB : (aux_sym_788.aux_decl_51 I₀).Is (aux_sym_9859 I₀) := aux_sym_1069.iff_of_finset_lem_31.2 (eq_of_finset_lem_348 I₀)
  have h_step_26491 : aux_sym_4249.aux_sym_1256.aux_sym_23 W e v = aux_decl_921 (aux_sym_9859 I₀) (v ⊞₂ e • finsetDef_215 W I₀) := by
    rw [aux_eq_lem_11924 hB aux_sym_6589 e]
    simp [aux_sym_788.aux_sym_191, aux_sym_788.aux_decl_51]
  have hcf : aux_sym_34 (aux_sym_9859 I₀) (aux_sym_4249.aux_sym_1256.aux_sym_23 W e v) := of_nnreal_lem_120 (aux_sym_1069.of_finset_lem_390 I₀) aux_sym_6589 e
  have h5 : subgroupZmodNnrealDef G s t w (aux_decl_921 (aux_sym_9859 I₀) (v ⊞₂ e • finsetDef_215 W I₀)) =
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p s) (t • aux_sym_4249.aux_sym_1256.aux_sym_23 W e v) w := by
    rw [← h_step_26491]
    unfold subgroupZmodNnrealDef
    have hg : ∀ g : G, (g : auxDef_4947) • aux_sym_4249.aux_sym_1256.aux_sym_23 W e v = aux_sym_4249.aux_sym_1256.aux_sym_23 W e v :=
      fun g => hcf g (hG g g.2)
    simp only [hg]
    exact Finset.expect_const ⟨⟨1, G.one_mem⟩, Finset.mem_univ _⟩ _
  have h1 := dist_le_of_nnreal_lem_35 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e u v
  have h2 := eq_of_nnreal_lem_363 (s := s) (t := t) (w := w) hG aux_sym_6589 e
  have h3 := aux_le_lem_753 (G := G) (s := s) (t := t) (w := w) (v ⊞₂ e • finsetDef_215 W I₀)
  have h4 := dist_le_lem_244 (G := G) (s := s) (t := t) (w := w) (Lift.subgroupDef_10 G (v ⊞₂ e • finsetDef_215 W I₀))
    (aux_decl_921 (aux_sym_9859 I₀) (v ⊞₂ e • finsetDef_215 W I₀))
  have aux_sym_10106 := AuxNs4528.dist_le_lem_345 (ξ := w) (s := aux_sym_138 (K := aux_sym_7932 p) p s) (z := t • aux_sym_4249.aux_sym_1256.aux_sym_23 W e v)
    (z' := t • aux_sym_4249.aux_sym_1256.aux_sym_23 W e u)
  rw [aux_sym_10020.dist_eq_of_nnreal_lem] at aux_sym_10106
  have h_step_21241 : dist (aux_sym_4249.aux_sym_1256.aux_sym_23 W e v) (aux_sym_4249.aux_sym_1256.aux_sym_23 W e u) ≤ dist v u :=
    dist_le_of_nnreal_lem_42 (aux_sym_34.aux_lem_32935 aux_sym_6589 (aux_sym_1069.of_finset_lem_390 I₀)) hu e
  have hL : 0 ≤ (t : ℝ) * aux_sym_2804 w := mul_nonneg t.2 (aux_sym_6881 w)
  have huv : dist u v ≤ η := hη
  have h_step_25833 : 0 ≤ η := le_trans dist_nonneg huv
  have hvu : dist v u ≤ η := by rw [dist_comm]; exact huv
  have aux_sym_5336 := mul_le_mul_of_nonneg_left huv hL
  have aux_sym_5555 := mul_le_mul_of_nonneg_left hpr hL
  have aux_sym_3657 : (t : ℝ) * dist (aux_sym_4249.aux_sym_1256.aux_sym_23 W e v) (aux_sym_4249.aux_sym_1256.aux_sym_23 W e u) * aux_sym_2804 w ≤
      (t : ℝ) * aux_sym_2804 w * η := by
    have := mul_le_mul_of_nonneg_left (le_trans h_step_21241 hvu) hL
    nlinarith [aux_sym_6881 w, t.2, dist_nonneg (x := aux_sym_4249.aux_sym_1256.aux_sym_23 W e v) (y := aux_sym_4249.aux_sym_1256.aux_sym_23 W e u)]
  nlinarith

end aux_sym_9833
