module
public import Proofs.Measure.MeasureDistNnreal22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {I₀ : Finset aux_sym_247} {g : auxDef_4947}

private theorem aux_lem_24826 : AuxNs2133 {y : W.M.F | aux_sym_34 (aux_sym_9859 I₀) y} :=
  AuxNs5943.aux_sym_571 (aux_lem_5172 (X := W.M.F) (aux_sym_9859 I₀)).1 (aux_lem_5172 (X := W.M.F) (aux_sym_9859 I₀)).2

private theorem eq_zero_of_nnreal_lem_39 (hg : aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) (θ : ℝ≥0) :
    θ • (g • finsetDef_215 W I₀) ⊞₂ θ • aux_sym_9505 W (aux_sym_9859 I₀) = 0 := by
  have h : aux_sym_9505 W (aux_sym_9859 I₀) ⊞₂ g • finsetDef_215 W I₀ = 0 := aux_lem_9691 hg
  rw [← aux_sym_7451, aux_sym_7494, h, aux_sym_10020.eq_zero_of_nnreal_lem]

private theorem of_nnreal_lem_373 (hg : aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) {u : W.M.F} (hu : aux_sym_34 (aux_sym_9859 I₀) u) (θ : ℝ≥0) :
    aux_sym_5591 (θ • (g • finsetDef_215 W I₀)) (θ • aux_sym_9505 W (aux_sym_9859 I₀)) u := by
  have h : aux_sym_6129 u (aux_sym_9505 W (aux_sym_9859 I₀)) + aux_sym_6129 u (g • finsetDef_215 W I₀) = 0 := aux_lem_7381 hg hu
  show aux_sym_6129 u (θ • (g • finsetDef_215 W I₀)) + aux_sym_6129 u (θ • aux_sym_9505 W (aux_sym_9859 I₀)) = 0
  rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359]
  calc (θ : ℝ) * aux_sym_6129 u (g • finsetDef_215 W I₀) + θ * aux_sym_6129 u (aux_sym_9505 W (aux_sym_9859 I₀))
      = θ * (aux_sym_6129 u (aux_sym_9505 W (aux_sym_9859 I₀)) + aux_sym_6129 u (g • finsetDef_215 W I₀)) := by ring
    _ = 0 := by rw [h, mul_zero]

theorem AuxNs3398.of_dist_lem_15 {η r : ℝ} {u u' : W.M.F} (hu : AuxNs3398 I₀ η u) (h : dist u u' ≤ r) : AuxNs3398 I₀ (η + r) u' := by
  unfold AuxNs3398 at hu ⊢
  calc dist u' (aux_decl_921 (aux_sym_9859 I₀) u') ≤ dist u' (aux_decl_921 (aux_sym_9859 I₀) u) := dist_le_lem_261 aux_lem_24826 u' (aux_sym_5184 aux_lem_24826 u)
    _ ≤ dist u' u + dist u (aux_decl_921 (aux_sym_9859 I₀) u) := dist_triangle _ _ _
    _ ≤ η + r := by rw [dist_comm] at h; linarith

theorem AuxNs3398.dist_le_lem_2 {η : ℝ} {u : W.M.F} (hu : AuxNs3398 I₀ η u) (hg : aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) :
    dist (g • u) u ≤ 2 * η := by
  have hp : aux_sym_34 (aux_sym_9859 I₀) (aux_decl_921 (aux_sym_9859 I₀) u) := aux_sym_5184 aux_lem_24826 u
  have hgp : g • aux_decl_921 (aux_sym_9859 I₀) u = aux_decl_921 (aux_sym_9859 I₀) u := hp g hg
  unfold AuxNs3398 at hu
  calc dist (g • u) u ≤ dist (g • u) (g • aux_decl_921 (aux_sym_9859 I₀) u) + dist (g • aux_decl_921 (aux_sym_9859 I₀) u) u := dist_triangle _ _ _
    _ = dist u (aux_decl_921 (aux_sym_9859 I₀) u) + dist (aux_decl_921 (aux_sym_9859 I₀) u) u := by rw [_root_.dist_smul, hgp]
    _ ≤ 2 * η := by rw [dist_comm (aux_decl_921 (aux_sym_9859 I₀) u) u]; linarith

theorem dist_eq_of_nnreal_lem_7 (hg : aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) {u u' : W.M.F} (hu : aux_sym_34 (aux_sym_9859 I₀) u)
    (hu' : aux_sym_34 (aux_sym_9859 I₀) u') (θ : ℝ≥0) :
    dist (u ⊞₂ θ • (g • finsetDef_215 W I₀)) (u' ⊞₂ θ • (g • finsetDef_215 W I₀)) = dist u u' := by
  exact aux_sym_5591.dist_lem_19 (eq_zero_of_nnreal_lem_39 hg θ) (of_nnreal_lem_373 hg hu θ) (of_nnreal_lem_373 hg hu' θ)

theorem eq_of_nnreal_lem_462 (hg : aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) {u u' : W.M.F} (hu : aux_sym_34 (aux_sym_9859 I₀) u)
    (hu' : aux_sym_34 (aux_sym_9859 I₀) u') (θ : ℝ≥0) :
    mid u u' ⊞₂ θ • (g • finsetDef_215 W I₀) = mid (u ⊞₂ θ • (g • finsetDef_215 W I₀)) (u' ⊞₂ θ • (g • finsetDef_215 W I₀)) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm : aux_sym_34 (aux_sym_9859 I₀) (aux_sym_3431 u u' (1 / 2)) := aux_lem_24826.convex u hu u' hu' _ ht
  unfold AuxNs355.mid
  apply eq_of_dist_lem_12 ht
  · rw [dist_eq_of_nnreal_lem_7 hg hu hm, dist_eq_of_nnreal_lem_7 hg hu hu', dist_eq_lem_81 u u' ht]
  · rw [dist_eq_of_nnreal_lem_7 hg hm hu', dist_eq_of_nnreal_lem_7 hg hu hu', dist_eq_lem_7 u u' ht]

theorem le_of_nnreal_lem_35 (hg : aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) {η : ℝ} {z y : W.M.F} (hz : AuxNs3398 I₀ η z)
    (θ : ℝ≥0) :
    aux_sym_6129 (z ⊞₂ θ • (g • finsetDef_215 W I₀)) y ≤ aux_sym_6129 z y - θ * aux_sym_6129 (aux_sym_9505 W (aux_sym_9859 I₀)) y + 2 * η * aux_sym_2804 y := by
  have h_step_18726 : aux_sym_34 (aux_sym_9859 I₀) (aux_decl_921 (aux_sym_9859 I₀) z) := aux_sym_5184 aux_lem_24826 z
  have h_step_45611 : dist z (aux_decl_921 (aux_sym_9859 I₀) z) ≤ η := hz
  have h1 := dist_le_lem_5 y (z ⊞₂ θ • (g • finsetDef_215 W I₀)) (aux_decl_921 (aux_sym_9859 I₀) z ⊞₂ θ • (g • finsetDef_215 W I₀))
  have h2 : dist (z ⊞₂ θ • (g • finsetDef_215 W I₀)) (aux_decl_921 (aux_sym_9859 I₀) z ⊞₂ θ • (g • finsetDef_215 W I₀)) ≤ η := by
    have := dist_lem_19 z (θ • (g • finsetDef_215 W I₀)) (aux_decl_921 (aux_sym_9859 I₀) z) (θ • (g • finsetDef_215 W I₀))
    rw [dist_self, add_zero] at this
    linarith
  have h3 := aux_lem_27896 y (aux_decl_921 (aux_sym_9859 I₀) z ⊞₂ θ • (g • finsetDef_215 W I₀)) (θ • aux_sym_9505 W (aux_sym_9859 I₀))
  rw [aux_sym_5591.aux_lem_114 (eq_zero_of_nnreal_lem_39 hg θ) (of_nnreal_lem_373 hg h_step_18726 θ), eq_of_nnreal_lem_359] at h3
  have h4 := dist_le_lem_5 y (aux_decl_921 (aux_sym_9859 I₀) z) z
  rw [dist_comm] at h4
  have hy0 := aux_sym_6881 y
  have h5 := mul_le_mul_of_nonneg_left h2 hy0
  have aux_sym_10106 := mul_le_mul_of_nonneg_left h_step_45611 hy0
  rw [aux_sym_876 (z ⊞₂ θ • (g • finsetDef_215 W I₀)) y, aux_sym_876 z y, aux_sym_876 (aux_sym_9505 W (aux_sym_9859 I₀)) y]
  linarith

theorem aux_eq_lem_10470 {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) :
    ∃ (B : aux_sym_788) (u : W.M.F), B.auxDef_12924 Z ∧ AuxNs3134 u ∧ g • finsetDef_215 W I₀ = u ⊞₂ B.aux_sym_191 W := by
  obtain ⟨I, hI⟩ := aux_sym_5944.aux_decl_574 g⁻¹
  have hd : Disjoint I₀ (I \ I₀) := Finset.disjoint_sdiff
  have hU : I₀ ∪ (I \ I₀) = I₀ ∪ I := Finset.union_sdiff_self_eq_union
  have hF : auxDef_10189 (aux_decl_574 g⁻¹ Z) (aux_sym_9859 (I₀ ∪ (I \ I₀))) := fun ω ω' h =>
    hI (fun i hi => congrFun h ⟨i, by rw [hU]; exact Finset.mem_union_right _ hi⟩)
  have hIs : (aux_sym_788.aux_decl_51 (I₀ ∪ (I \ I₀))).Is (aux_sym_9859 (I₀ ∪ (I \ I₀))) := aux_sym_1069.iff_of_finset_lem_31.2 rfl
  have hB : (aux_sym_788.aux_decl_51 (I₀ ∪ (I \ I₀))).auxDef_12924 (aux_decl_574 g⁻¹ Z) := by
    show (aux_sym_788.aux_decl_51 (I₀ ∪ (I \ I₀))).aux_sym_353 ≤ Setoid.ker (aux_decl_574 g⁻¹ Z)
    rw [← hIs]
    intro a b hab
    exact hF a b hab
  have hB' := aux_sym_1069.aux_lem_12206 hB g
  rw [aux_sym_1069.aux_eq_lem_2021] at hB'
  obtain ⟨I', hI'⟩ := (aux_sym_1069.of_finset_lem_390 (I \ I₀)).aux_decl_574 g
  refine ⟨(aux_sym_788.aux_decl_51 (I₀ ∪ (I \ I₀))).move g, g • aux_sym_9505 W (aux_sym_9859 (I \ I₀)), hB', ⟨I', ?_⟩, ?_⟩
  · exact ((aux_sym_9660 (aux_sym_1069.of_finset_lem_390 (I \ I₀))).smul g).mono
      (fun ω ω' h => hI' (fun i hi => congrFun h ⟨i, hi⟩))
  · rw [aux_eq_lem_14088 hd, aux_sym_5795]
    simp only [aux_sym_788.aux_sym_191, aux_sym_788.move, aux_sym_788.aux_decl_51, mul_one]

end aux_sym_9833
