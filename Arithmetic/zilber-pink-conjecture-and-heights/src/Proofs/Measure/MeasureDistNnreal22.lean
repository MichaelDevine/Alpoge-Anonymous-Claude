module
public import Proofs.General.Nnreal47
public import Proofs.Finset.NnrealFinset22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] (I₀ : Finset aux_sym_247)

def AuxNs3398 (η : ℝ) (u : W.M.F) : Prop := dist u (aux_decl_921 (aux_sym_9859 I₀) u) ≤ η

variable {I₀}

theorem aux_lem_12541 {u : W.M.F} (hu : aux_sym_34 (aux_sym_9859 I₀) u) : AuxNs3398 I₀ 0 u := by
  have hc := aux_lem_5172 (X := W.M.F) (aux_sym_9859 I₀)
  unfold AuxNs3398 aux_decl_921
  rw [aux_eq_lem_16652 (hc.1.aux_sym_571 hc.2) hu, dist_self]

theorem AuxNs3398.box {η η' : ℝ} {u u' : W.M.F} (hu : AuxNs3398 I₀ η u) (hu' : AuxNs3398 I₀ η' u') :
    AuxNs3398 I₀ (η + η') (u ⊞₂ u') := by
  have hc := aux_lem_5172 (X := W.M.F) (aux_sym_9859 I₀)
  have hC := hc.1.aux_sym_571 hc.2
  unfold AuxNs3398 at *
  calc dist (u ⊞₂ u') (aux_decl_921 (aux_sym_9859 I₀) (u ⊞₂ u'))
      ≤ dist (u ⊞₂ u') (aux_decl_921 (aux_sym_9859 I₀) u ⊞₂ aux_decl_921 (aux_sym_9859 I₀) u') :=
        dist_le_lem_261 hC _ (hc.1.box _ (aux_sym_5184 hC u) _ (aux_sym_5184 hC u'))
    _ ≤ dist u (aux_decl_921 (aux_sym_9859 I₀) u) + dist u' (aux_decl_921 (aux_sym_9859 I₀) u') := aux_sym_10020.dist_lem_19 _ _ _ _
    _ ≤ η + η' := add_le_add hu hu'

theorem AuxNs3398.smul {η : ℝ} {u : W.M.F} (hu : AuxNs3398 I₀ η u) (c : ℝ≥0) : AuxNs3398 I₀ (c * η) (c • u) := by
  have hc := aux_lem_5172 (X := W.M.F) (aux_sym_9859 I₀)
  have hC := hc.1.aux_sym_571 hc.2
  unfold AuxNs3398 at *
  calc dist (c • u) (aux_decl_921 (aux_sym_9859 I₀) (c • u)) ≤ dist (c • u) (c • aux_decl_921 (aux_sym_9859 I₀) u) :=
        dist_le_lem_261 hC _ (hc.1.smul c _ (aux_sym_5184 hC u))
    _ = c * dist u (aux_decl_921 (aux_sym_9859 I₀) u) := aux_sym_10020.dist_eq_of_nnreal_lem c _ _
    _ ≤ c * η := mul_le_mul_of_nonneg_left hu c.coe_nonneg

theorem AuxNs3398.mono {η η' : ℝ} {u : W.M.F} (hu : AuxNs3398 I₀ η u) (h : η ≤ η') : AuxNs3398 I₀ η' u :=
  le_trans hu h

variable {g : auxDef_4947}

theorem aux_lem_9691 (hg : aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) : aux_sym_6440.aux_sym_9799 (aux_sym_9505 W (aux_sym_9859 I₀)) (g • finsetDef_215 W I₀) := by
  have h := of_finset_lem_244 (W := W) I₀
  have e : g • aux_sym_9505 W (aux_sym_9859 I₀) = aux_sym_9505 W (aux_sym_9859 I₀) := by rw [aux_sym_7913 g (aux_sym_1069.of_finset_lem_390 I₀), hg]
  unfold aux_sym_6440.aux_sym_9799 at *
  rw [← e, ← aux_sym_5795, h, aux_sym_9332]

theorem aux_lem_7381 (hg : aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) {u : W.M.F} (hu : aux_sym_34 (aux_sym_9859 I₀) u) :
    aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 I₀)) (g • finsetDef_215 W I₀) u := by
  have hl : AuxNs6681 I₀ u := hu.aux_sym_7447 (aux_sym_1069.of_finset_lem_354 I₀)
  have hp : aux_sym_10020.aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 I₀)) (finsetDef_215 W I₀) u := of_finset_lem_225 hl
  have hu' : g • u = u := hu g hg
  have h2 : aux_sym_6129 u (finsetDef_215 W I₀) = aux_sym_6129 (g • u) (g • finsetDef_215 W I₀) := (aux_sym_5245 g _ _).symm
  rw [hu'] at h2
  unfold aux_sym_10020.aux_sym_5591 at hp ⊢
  rw [← h2]
  exact hp

theorem eq_of_nnreal_lem_458 (hg : aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) {u : W.M.F} (hu : aux_sym_34 (aux_sym_9859 I₀) u) (θ : ℝ≥0) :
    u ⊞₂ θ • (g • finsetDef_215 W I₀) = g • (u ⊞₂ θ • finsetDef_215 W I₀) := by
  rw [aux_sym_5795, hu g hg, smul_comm g θ (finsetDef_215 W I₀)]

theorem nnreal_eq_lem_58 (hg : aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) {u : W.M.F} (hu : aux_sym_34 (aux_sym_9859 I₀) u) (e : ℝ≥0) :
    (u ⊞₂ (1 / 2 : ℝ≥0) • aux_sym_9505 W (aux_sym_9859 I₀)) ⊞₂ (1 / 2 + e) • (g • finsetDef_215 W I₀) = u ⊞₂ e • (g • finsetDef_215 W I₀) := by
  have h : aux_sym_9505 W (aux_sym_9859 I₀) ⊞₂ g • finsetDef_215 W I₀ = 0 := aux_lem_9691 hg
  have hpu := aux_lem_7381 hg hu
  have hF : aux_sym_10020.aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 I₀)) (g • finsetDef_215 W I₀) (aux_sym_9505 W (aux_sym_9859 I₀)) := aux_lem_7381 hg (aux_sym_9660 (aux_sym_1069.of_finset_lem_390 I₀))
  have hx : aux_sym_10020.aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 I₀)) (g • finsetDef_215 W I₀) (u ⊞₂ (1 / 2 : ℝ≥0) • aux_sym_9505 W (aux_sym_9859 I₀)) :=
    aux_sym_5591.box h hpu (hF.smul _)
  have h1 := (aux_sym_5591.eq_of_nnreal_lem_505 h hpu 0 (1 / 2)).2
  rw [zero_add, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_4274] at h1
  have h' : g • finsetDef_215 W I₀ ⊞₂ aux_sym_9505 W (aux_sym_9859 I₀) = 0 := by rw [aux_sym_10020.aux_sym_7494]; exact h
  have h2 := (aux_sym_5591.eq_of_nnreal_lem_505 h' hx.symm (1 / 2) e).1
  rw [← h2, h1]

end aux_sym_9833
