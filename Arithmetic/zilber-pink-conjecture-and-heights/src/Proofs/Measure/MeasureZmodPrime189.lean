module

public import Proofs.Measure.MeasurableMeasureIntegrable176
public import Proofs.Measure.MeasureFilterDist28

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857
export _root_.aux_sym_4249.aux_sym_1256.AuxNs857 (F H aux_sym_6360 φ)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_788 aux_sym_9505 AuxNs1495 AuxNs1320 aux_sym_34 Indep)
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_1797 auxDef_4947 AuxNs2909 aux_eq_lem_13789 aux_sym_5795 aux_sym_9332)
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_12947 aux_eq_lem_12801 sum_eq_of_nnreal_lem_13 dist_sum_le_lem_6 aux_sym_138 aux_decl_574)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (aux_lem_1993 aux_sym_2786)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime]

abbrev zmodPrimeDef_17 (p : ℕ) [Fact p.Prime] := AuxStruct53 (AlgebraicClosure (ZMod p))

namespace aux_sym_2444

variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

theorem dist_sum_le_of_zmod_lem_7 (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (aux_sym_312 p N z s) (aux_sym_312 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  refine (dist_sum_le_lem_6 p _ _ _ _).trans (le_of_eq ?_)
  rw [Finset.sum_map]
  simp only [Function.leftInverse_invFun (aux_sym_138 p).injective _]

theorem aux_eq_lem_16612 (h : ∀ v ∈ N, z v = z' v) (s) : aux_sym_312 p N z s = aux_sym_312 p N z' s := by
  refine aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  simp only [Function.leftInverse_invFun (aux_sym_138 p).injective w, h w hw]

theorem aux_eq_lem_7484 {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v))
    (c : ℝ≥0) (s) :
    aux_sym_312 p N (fun v => z v ⊞₂ c • n) s = aux_sym_312 p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have hk' : ∀ v ∈ N.map (aux_sym_138 (K := aux_sym_7932 p) p),
      aux_sym_6440.AuxNs5301 n n' (z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) := by
    rintro _ aux_sym_6589; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    simpa [Function.leftInverse_invFun (aux_sym_138 p).injective w] using hk w hw
  unfold aux_sym_312
  rw [sum_eq_of_nnreal_lem_13 p _ _ _ hn hk' fun _ => c]
  simp [Finset.sum_const, Finset.card_map, nsmul_eq_mul]

end aux_sym_2444

open aux_sym_2444

variable {W : zmodPrimeDef_17 p}

theorem eq_of_zmod_lem_330 (g : auxDef_4947) (N) (z : OnePoint (ZMod p) → W.M.F) (s) :
    g • aux_sym_312 p N z s = aux_sym_312 p N (fun v => g • z v) s :=
  (aux_eq_lem_12801 _ _ _ _ (W.act.hom g) (W.fld_1840 g Unit)).symm

theorem aux_eq_lem_12582 (S : Set auxDef_4947) : AuxNs1495 {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(aux_eq_lem_13789 S).1, (aux_eq_lem_13789 S).2, fun N z s hz g hg => by
    rw [eq_of_zmod_lem_330]; exact aux_sym_2444.aux_eq_lem_16612 N (fun v aux_sym_6589 => hz v aux_sym_6589 g hg) s⟩

theorem aux_lem_10354 {Γ : Type} (Z : aux_sym_1797 → Γ) : AuxNs1495 {y : W.M.F | aux_sym_34 Z y} :=
  aux_eq_lem_12582 {g | aux_decl_574 g Z = Z}

theorem nnreal_card_eq_of_zmod_lem_5 [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hT : AuxNs2909 T)
    (h : Indep T Z) (N) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, aux_sym_34 Z (y v)) (c : ℝ≥0) (s) :
    aux_sym_312 p N (fun v => y v ⊞₂ c • aux_sym_9505 W T) s = aux_sym_312 p N y s ⊞₂ ((N.card : ℝ≥0) * c) • aux_sym_9505 W T := by
  obtain ⟨B, hB, hoff⟩ := hT.aux_lem_17258 h
  rw [← hB.top (W := W)]
  exact aux_sym_2444.aux_eq_lem_7484 N (aux_sym_788.aux_sym_2786 B) (fun v aux_sym_6589 => aux_sym_788.aux_lem_1993 ((hy v aux_sym_6589).aux_sym_90 hoff)) c s

theorem aux_sym_2444.tendsto_nhds_lem_145 (g : ℕ → auxDef_4947) :
    AuxNs1320 {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} := by
  refine ⟨?_, fun c x x' h => ?_, fun x x' y y' hx hy => ?_, ?_, fun N z z' s h => ?_⟩
  · simpa only [Set.mem_ofPred_eq, aux_sym_9332] using tendsto_const_nhds
  · simp only [Set.mem_ofPred_eq, smul_comm _ c x] at h ⊢
    exact ((aux_sym_10020.continuous_lem_7.comp (continuous_const.prodMk continuous_id)).tendsto x').comp h
  · rw [Set.mem_ofPred_eq, tendsto_iff_dist_tendsto_zero] at hx hy ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hx.add hy)
    rw [aux_sym_5795]; exact aux_sym_10020.dist_lem_19 _ _ _ _
  · refine isClosed_of_closure_subset fun q hq => Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨q', hq', hd⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hq' (ε / 3) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hd
    have := dist_triangle4 (g n • q.1) (g n • q'.1) q'.2 q.2
    rw [_root_.dist_smul, dist_comm q'.2] at this
    linarith [hd.1, hd.2, hK n hn]
  · simp only [Set.mem_ofPred_eq] at h ⊢
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_finsetSum N fun v aux_sym_6589 => tendsto_iff_dist_tendsto_zero.1 (h v aux_sym_6589))
    rw [eq_of_zmod_lem_330]; exact aux_sym_2444.dist_sum_le_of_zmod_lem_7 N _ _ s

namespace AuxNs857
open _root_.aux_sym_4249.aux_sym_1256.AuxNs857

variable (B : AuxNs857 p W.M) (g : auxDef_4947)

theorem aux_eq_lem_7664 (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    aux_sym_3844.aux_sym_6360 (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = aux_sym_3844.aux_sym_6360 S :=
  (W.fld_1840 g ι _).trans (B.aux_sym_6360 ι S)

def move : AuxNs857 p W.M := { B with φ := (W.act.hom g).comp B.φ, aux_sym_6360 := B.aux_eq_lem_7664 g }

theorem aux_eq_lem_14042 (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold AuxNs857.F; split_ifs; exacts [rfl, (aux_sym_9332 g).symm]

theorem aux_eq_lem_5096 (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold AuxNs857.H; split_ifs; exacts [rfl, (aux_sym_9332 g).symm]

end AuxNs857

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
