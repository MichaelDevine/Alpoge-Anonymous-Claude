module
public import Proofs.Measure.MeasureZmodPrime167
public import Proofs.Measure.MeasurePolyPrime4
public import Proofs.Metric.DistNnrealFinsetEq11
import Proofs.Topology.ZmodPrimeEventuallyIff3
import all Proofs.Measure.MeasureSubmoduleZmod8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs396
open _root_.aux_sym_4249
open aux_sym_10020 AuxNs355 aux_sym_1256 AuxNs1767
variable {p : ℕ} [Fact p.Prime]

section AuxNs6255
variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} {N : Finset (OnePoint (aux_sym_7932 p))} {z z' : OnePoint (aux_sym_7932 p) → M.F}

theorem aux_lem_13946 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, aux_sym_10020.aux_sym_5591 n n' (z v)) (s) :
    aux_sym_10020.aux_sym_5591 n n' (aux_sym_10283 p N z s) :=
  (aux_sym_6440.aux_sym_9799.aux_sym_6701 hn _).1 <|
    aux_lem_9654 p N z s hn fun v aux_sym_6589 => (aux_sym_6440.aux_sym_9799.aux_sym_6701 hn _).2 (hk v aux_sym_6589)

theorem eq_of_nnreal_lem_266 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, aux_sym_10020.aux_sym_5591 n n' (z v))
    (a : OnePoint (aux_sym_7932 p) → ℝ≥0) (s) :
    aux_sym_10283 p N (fun v => z v ⊞₂ a v • n) s = aux_sym_10283 p N z s ⊞₂ (∑ v ∈ N, a v) • n :=
  sum_eq_of_nnreal_lem_13 p N z s hn (fun v aux_sym_6589 => (aux_sym_6440.aux_sym_9799.aux_sym_6701 hn _).2 (hk v aux_sym_6589)) a

theorem eq_of_sum_lem_3 {P : Set M.F} (hP : AuxNs5943 P) {x : OnePoint (aux_sym_7932 p) → M.F}
    {φ : OnePoint (aux_sym_7932 p) → M.F → ℝ} (hz : ∀ v ∈ N, z v ∈ P) (hx : ∀ v, AuxNs2493 P (x v) (φ v))
    {y : M.F} (hy : AuxNs2493 P y fun u => ∑ v ∈ N, φ v u) (s) :
    aux_sym_10283 p N (fun v => z v ⊞₂ x v) s = aux_sym_10283 p N z s ⊞₂ y := by
  classical
  have step : ∀ D ⊆ N, ∃ y', AuxNs2493 P y' (fun u => ∑ v ∈ D, φ v u) ∧
      aux_sym_10283 p N (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = aux_sym_10283 p N z s ⊞₂ y' := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, AuxNs2493.aux_sym_256 hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y', hy', e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', hn, par⟩ := (hx a).aux_lem_18324
      have one := eq_of_nnreal_lem_266 (z := fun v => if v ∈ D then z v ⊞₂ x v else z v) hn
        (fun v aux_sym_6589 => par _ (by split_ifs; exacts [hP.box _ (hz v aux_sym_6589) _ (hx v).mem, hz v aux_sym_6589]))
        (fun v => if v = a then 1 else 0) s
      simp only [Finset.sum_ite_eq', hD (Finset.mem_insert_self a D), ite_true, one_smul] at one
      refine ⟨y' ⊞₂ x a, (hy'.box hP (hx a)).congr fun u _ => by
        rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← aux_sym_10020.aux_sym_5591.aux_lem_58 hn (aux_lem_13946 hn (fun v aux_sym_6589 => par _ (hz v aux_sym_6589)) s) (par y' hy'.mem),
        ← e, ← one]
      exact aux_eq_lem_12947 p _ _ _ _ fun v _ => by by_cases aux_sym_6589 : v = a <;> simp [aux_sym_6589, ha]
  obtain ⟨y', hy', e⟩ := step N subset_rfl
  rw [hy.aux_lem_392 hy' fun _ _ => rfl, ← e]
  exact aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => by simp only [aux_sym_6589, ite_true]

theorem aux_eq_lem_10166 (h : ∀ s ∉ N, aux_sym_10283 p N z s = aux_sym_10283 p N z' s) : aux_sym_48 p N z = aux_sym_48 p N z' := by
  have : Infinite (OnePoint (aux_sym_7932 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have aux_sym_4277 : ∀ {y y' : OnePoint (aux_sym_7932 p) → M.F}, (∀ s ∉ N, aux_sym_10283 p N y s = aux_sym_10283 p N y' s) →
      aux_sym_6129 (aux_sym_48 p N y) (aux_sym_48 p N y') = aux_sym_2804 (aux_sym_48 p N y) ^ 2 := fun {y y'} e => by
    refine tendsto_nhds_unique (aux_sym_10033.AuxNs4528.tendsto_nhds_lem_252 _ _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [N.finite_toSet.compl_mem_cofinite] with s hs
    rw [aux_eq_lem_14502, aux_eq_lem_14502, ← e s hs, aux_sym_2604, ← aux_eq_lem_14502, aux_sym_10033.AuxNs4528.aux_eq_lem_8989]
  have e₁ := aux_sym_4277 h
  have e₂ := aux_sym_4277 fun s hs => (h s hs).symm
  rw [aux_sym_876] at e₂
  refine dist_le_zero.1 (le_of_eq ((pow_eq_zero_iff two_ne_zero).1 ?_))
  rw [dist_lem]
  linarith

theorem eq_of_zmod_finset_lem_2 (C : Finset (OnePoint (ZMod p))) (z : OnePoint (aux_sym_7932 p) → M.F) (s) :
    aux_sym_10283 p (C.map (aux_sym_138 p)) z (aux_sym_138 p s) = aux_sym_312 p C (fun v => z (aux_sym_138 p v)) s := by
  refine aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  simp only [Function.leftInverse_invFun (aux_sym_138 p).injective u]

end AuxNs6255

variable {W : zmodPrimeDef_17 p} {j : ℕ}

theorem aux_eq_lem_15075 (σ : auxDef_4947) (N) (z : OnePoint (aux_sym_7932 p) → W.M.F) (s) :
    σ • aux_sym_10283 p N z s = aux_sym_10283 p N (fun v => σ • z v) s :=
  (aux_eq_lem_12801 p N z s (W.act.hom σ) (W.fld_1840 σ Unit)).symm

variable [W.IsDense] {g : aux_sym_2902 p j} {β : OnePoint (aux_sym_7932 p) → ℕ →₀ ℝ} {z : OnePoint (aux_sym_7932 p) → W.M.F}

theorem sum_mem_of_finset_lem_40 {d : ℕ} {N : Finset (OnePoint (aux_sym_7932 p))} (hz : ∀ v ∈ N, auxDef_25 d g (β v) (z v))
    (s) : auxDef_25 d g (∑ v ∈ N, β v) (aux_sym_10283 p N z s) := by
  obtain ⟨I, on, hI⟩ := mem_of_finset_lem_45 fun v aux_sym_6589 => (hz v aux_sym_6589).1
  have hz' := fun v aux_sym_6589 => finset_iff_lem_11.1 (hz v aux_sym_6589)
  refine finset_iff_lem_11.2 ⟨⟨I, fun σ I' hσ aux_sym_8253 => ?_, hI⟩,
    aux_lem_13946 (of_finset_lem_244 _) (fun v aux_sym_6589 => (hz' v aux_sym_6589).2.1) s, fun σ hσ => ?_⟩
  · rw [aux_eq_lem_15075]
    exact aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => on v aux_sym_6589 σ I' hσ aux_sym_8253
  ·
    have out := eq_of_sum_lem_3 (s := s) aux_lem_12716 (fun v aux_sym_6589 => mem_of_finset_lem_8 (on v aux_sym_6589) hI g)
      (fun v => sum_lem_153 auxDef_6369 g (β v)) (sum_mem_of_finset_lem_34 auxDef_6369 g N β)
    rw [← out, aux_eq_lem_15075]
    exact aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => (hz' v aux_sym_6589).2.2 σ hσ

variable {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_1256.aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
include h hG

theorem sum_mem_of_finset_lem_26 {N : Finset (OnePoint (aux_sym_7932 p))} (hz : ∀ v ∈ N, AuxNs1563 G g (β v) (z v)) (s) :
    AuxNs1563 G g (∑ v ∈ N, β v) (aux_sym_10283 p N z s) := by
  filter_upwards [(eventually_all_finset N).2 hz, eventually_filter_subset_lem g (∑ v ∈ N, β v)] with d a b
  have prec := sum_mem_of_finset_lem_40 (fun v aux_sym_6589 => (a v aux_sym_6589).1) s
  refine ⟨prec, le_antisymm (le_of_finset_lem_29 h hG b.1 b.2 prec) ?_⟩
  rw [sum_eq_of_finset_lem_78 h hG b.1, ← Finset.sum_congr rfl fun v aux_sym_6589 => (a v aux_sym_6589).2]
  simpa only [aux_sym_876 (aux_sym_1152 G d)] using sum_le_lem_121 p N z s (aux_sym_1152 G d)

theorem of_zmod_finset_lem_25 (O : AuxNs5555 D η l G) {C : Finset (OnePoint (ZMod p))}
    (hz : ∀ v ∈ C.map (aux_sym_138 p), AuxNs1563 G g (β v) (z v)) (s : OnePoint (ZMod p)) :
    O.aux_sym_8744 (aux_sym_10283 p (C.map (aux_sym_138 p)) z (aux_sym_138 p s)) =
      aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => O.aux_sym_8744 (z v)) (aux_sym_138 p s) := by
  rw [eq_of_zmod_finset_lem_2, eq_of_zmod_finset_lem_2]
  exact of_zmod_finset_lem_17 h hG O.T C (β := fun v => β (aux_sym_138 p v))
    (fun v aux_sym_6589 => hz _ (Finset.mem_map_of_mem _ aux_sym_6589)) s

theorem eq_of_zmod_finset_lem_15 (O : AuxNs5555 D η l G) {C : Finset (OnePoint (ZMod p))} (h3 : 3 ≤ C.card)
    (hz : ∀ v ∈ C.map (aux_sym_138 p), AuxNs1563 G g (β v) (z v)) {s} (hs : s ∉ C.map (aux_sym_138 p)) :
    O.aux_sym_8744 (aux_sym_10283 p (C.map (aux_sym_138 p)) z s) = aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => O.aux_sym_8744 (z v)) s := by
  refine eq_of_card_lem_13 p _ z O.T.aux_sym_8744 (by rwa [Finset.card_map]) hs (le_of_eq ?_)
  have aux_sym_6150 := of_zmod_finset_lem_25 h hG O hz OnePoint.infty
  rw [aux_eq_lem_14450 p _ _ s (aux_sym_138 p OnePoint.infty), ← aux_sym_6150, O.T.aux_sym_8744.aux_eq_lem_13179,
    aux_eq_lem_14450 p _ _ (aux_sym_138 p OnePoint.infty) s]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs396
