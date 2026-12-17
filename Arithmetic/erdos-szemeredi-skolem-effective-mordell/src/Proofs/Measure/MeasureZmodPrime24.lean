module

public import Proofs.Measure.MeasurableMeasureIntegrable32
public import Proofs.Measure.MeasureFilterDist10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime]

abbrev zmodPrimeDef_17 (p : ℕ) [Fact p.Prime] := AuxStruct53 (AlgebraicClosure (ZMod p))

namespace aux_sym_2444
variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

private theorem eq_of_zmod_lem_284 (v : OnePoint (ZMod p)) : Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 p v) = v :=
  Function.leftInverse_invFun (aux_sym_138 p).injective v

theorem dist_sum_le_of_zmod_lem_7 (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (aux_sym_312 p N z s) (aux_sym_312 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  simpa only [aux_sym_312, Finset.sum_map, eq_of_zmod_lem_284] using dist_sum_le_lem_6 p (N.map (aux_sym_138 p))
    (fun v => z (Function.invFun (aux_sym_138 p) v)) (fun v => z' (Function.invFun (aux_sym_138 p) v)) (aux_sym_138 p s)

theorem aux_eq_lem_16612 (h : ∀ v ∈ N, z v = z' v) (s) : aux_sym_312 p N z s = aux_sym_312 p N z' s :=
  dist_le_zero.1 ((dist_sum_le_of_zmod_lem_7 N z z' s).trans_eq (Finset.sum_eq_zero fun v aux_sym_6589 => by rw [h v aux_sym_6589, dist_self]))

theorem aux_eq_lem_7484 {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (c : ℝ≥0) (s) :
    aux_sym_312 p N (fun v => z v ⊞₂ c • n) s = aux_sym_312 p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have aux_sym_10934 : ∀ v ∈ N.map (aux_sym_138 (K := aux_sym_7932 p) p), aux_sym_6440.AuxNs5301 n n' (z (Function.invFun (aux_sym_138 p) v)) := fun v aux_sym_6589 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    rw [eq_of_zmod_lem_284]
    exact hk u hu
  simpa only [aux_sym_312, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    sum_eq_of_nnreal_lem_13 p _ _ (aux_sym_138 p s) hn aux_sym_10934 fun _ => c
end aux_sym_2444
open aux_sym_2444

variable {W : zmodPrimeDef_17 p}
theorem eq_of_zmod_lem_330 (g : auxDef_4947) (N) (z : OnePoint (ZMod p) → W.M.F) (s) : g • aux_sym_312 p N z s = aux_sym_312 p N (fun v => g • z v) s :=
  (aux_eq_lem_12801 p _ _ _ (W.act.hom g) (W.fld_1840 g Unit)).symm
theorem aux_eq_lem_12582 (S : Set auxDef_4947) : AuxNs1495 {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(aux_eq_lem_13789 S).1, (aux_eq_lem_13789 S).2, fun N z s hz g hg => by
    rw [eq_of_zmod_lem_330]
    exact aux_eq_lem_16612 N (fun v aux_sym_6589 => hz v aux_sym_6589 g hg) s⟩
theorem aux_lem_10354 {Γ : Type} (Z : aux_sym_1797 → Γ) : AuxNs1495 {y : W.M.F | aux_sym_34 Z y} := aux_eq_lem_12582 {g | aux_decl_574 g Z = Z}
theorem nnreal_card_eq_of_zmod_lem_5 [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hT : AuxNs2909 T) (h : Indep T Z) (N)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, aux_sym_34 Z (y v)) (c : ℝ≥0) (s) :
    aux_sym_312 p N (fun v => y v ⊞₂ c • aux_sym_9505 W T) s = aux_sym_312 p N y s ⊞₂ ((N.card : ℝ≥0) * c) • aux_sym_9505 W T := by
  obtain ⟨B, hB, aux_sym_5944⟩ := hT.aux_lem_17258 h
  rw [← hB.top]
  exact aux_eq_lem_7484 N B.aux_sym_2786 (fun v aux_sym_6589 => aux_sym_788.aux_lem_1993 ((hy v aux_sym_6589).aux_sym_90 aux_sym_5944)) c s

theorem aux_sym_2444.tendsto_nhds_lem_145 (g : ℕ → auxDef_4947) :
    AuxNs1320 {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} where
  zero := by simpa only [Set.mem_ofPred_eq, aux_sym_9332] using tendsto_const_nhds
  smul c x x' h := by
    simpa only [Set.mem_ofPred_eq, smul_comm _ c, Function.comp_def] using
      (aux_sym_10020.continuous_lem_7.tendsto (c, x')).comp (tendsto_const_nhds.prodMk_nhds h)
  box x x' y y' h h' := by
    simpa only [Set.mem_ofPred_eq, aux_sym_5795, Function.comp_def] using
      (continuous_lem_69.tendsto (x', y')).comp (h.prodMk_nhds h')
  closed := isClosed_of_closure_subset fun q hq => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨r, hr, aux_sym_3679⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 hr (ε / 3) (by positivity)] with n hn
    have h₁ : dist q.1 r.1 ≤ dist q r := le_max_left _ _
    have h₂ : dist q.2 r.2 ≤ dist q r := le_max_right _ _
    have := dist_triangle4 (g n • q.1) (g n • r.1) r.2 q.2
    rw [_root_.dist_smul, dist_comm r.2] at this
    linarith
  fib N z z' s h := by
    have sum : Tendsto (fun n => ∑ v ∈ N, dist (g n • z v) (z' v)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum N fun v aux_sym_6589 => tendsto_iff_dist_tendsto_zero.1 (h v aux_sym_6589)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) sum)
    rw [eq_of_zmod_lem_330]
    exact dist_sum_le_of_zmod_lem_7 N _ _ s

namespace AuxNs857
variable (B : AuxNs857 p W.M) (g : auxDef_4947)
theorem aux_eq_lem_7664 (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    aux_sym_3844.aux_sym_6360 (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = aux_sym_3844.aux_sym_6360 S := (W.fld_1840 g ι _).trans (B.aux_sym_6360 ι S)
def move : AuxNs857 p W.M := { B with φ := (W.act.hom g).comp B.φ, aux_sym_6360 := B.aux_eq_lem_7664 g }
theorem aux_eq_lem_14042 (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold F
  split_ifs
  exacts [rfl, (aux_sym_9332 g).symm]
theorem aux_eq_lem_5096 (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold H
  split_ifs
  exacts [rfl, (aux_sym_9332 g).symm]
end AuxNs857

end aux_sym_4249.aux_sym_1256
