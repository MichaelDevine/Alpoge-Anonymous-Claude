module

public import Proofs.Measure.MeasureSubmoduleZmodEq10
public import Proofs.Measure.MeasureSubmoduleLinIndepLe6
import Proofs.Measure.MeasureSubmoduleZmodEq9

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (distNnrealIInfDef eq_of_nnreal_lem_303 sum_le_lem_121)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}
variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

namespace AuxNs1518
omit [W.IsDense] in
theorem sum_le_lem_237 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (C : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) : ∑ v ∈ C, aux_sym_6129 (z v) u ≤ aux_sym_6129 (aux_sym_312 p C z s) u := by
  simpa only [aux_sym_312, Finset.sum_map, Function.leftInverse_invFun (aux_sym_138 (K := aux_sym_7932 p) p).injective _] using
    sum_le_lem_121 p (C.map (aux_sym_138 p)) (fun v => z (Function.invFun (aux_sym_138 p) v)) (aux_sym_138 p s) u
omit [W.IsDense] in
theorem ne_zero_of_zmod_lem_10 (v : OnePoint (ZMod p)) :
    zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  intro e
  cases v with
  | infty => simpa [zmodDef_303] using DFunLike.congr_fun e 1
  | coe s => simpa [zmodDef_303] using DFunLike.congr_fun e 0
omit [W.IsDense] in
theorem finset_finsupp_eq_of_nnreal_lem {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) (c : ℝ≥0) :
    B.nnrealFinsetFinsuppDef c = aux_sym_2804 (aux_sym_312 p Finset.univ
      (fun v => B.F (c • 1) (zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
      OnePoint.infty) ^ 2 := by
  rw [AuxNs857.nnrealFinsetFinsuppDef, aux_sym_2444.aux_eq_lem_16612 _ fun v _ =>
    (B.aux_sym_3689 (show aux_sym_5666 p 1 from aux_sym_5666.const 1) c (ne_zero_of_zmod_lem_10 v)).symm]
omit [W.IsDense] in
theorem aux_lem_33160 : AuxNs2909 (aux_sym_352 (aux_sym_9634 (aux_sym_253 0 : aux_sym_7019 p j)) (aux_sym_9634 (aux_sym_253 1 : aux_sym_7019 p j))) :=
  aux_sym_1069.aux_lem_17925 (aux_lem_14047 (1 : aux_sym_2902 p j) Fin.valEmbedding)
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))
theorem aux_eq_lem_8576 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) {L : aux_sym_1797 → ZMod (p ^ (j + 1))}
    (hL : AuxNs2909 L) :
    aux_sym_92 D η l j c (c • γ) L = c • aux_sym_92 D η l j 1 γ L := by
  have hp := aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := 1) hγ
  rw [aux_sym_92, aux_sym_92, ← (integral_finset_eq_of_zmod_lem hp hp c hL).2.1]
  congr 1
  funext i μ
  simp only [aux_sym_7499, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_add, mul_assoc]
def zmodDef_68 (G : aux_sym_6687 W j) (c : ℝ≥0) : OnePoint (ZMod p) → W.M.F :=
  aux_sym_5829 (fun L => c • auxDef_6216 G L) (fun L => c • G.up (j + 1) L) (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 1))

omit [W.IsDense] in
theorem eq_of_zmod_nnreal_lem_62 (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    zmodDef_68 G c v = c • auxDef_6216 G (aux_sym_9634 (zmodDef_15 j v)) ⊞₂ c • G.up (j + 1) (aux_sym_9634 (zmodDef_26 j v)) := by
  rw [eq_of_zmod_lem_30, eq_of_zmod_lem_339]
  rfl
variable (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
include h hG

theorem aux_le_lem_7685 (c : ℝ≥0) : aux_sym_2804 (aux_sym_312 p Finset.univ (zmodDef_68 G c) OnePoint.infty) ^ 2 ≤
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * aux_sym_197 η) +
      (D.B aux_sym_5913).nnrealFinsetFinsuppDef c := by
  have one : aux_sym_5666 p (1 : ℝ → ℝ≥0) := aux_sym_5666.const 1
  have aux_sym_1793 : ∀ {Ξ x y : W.M.F}, aux_sym_7087 Ξ x y → aux_sym_7087 Ξ (c • x) (c • y) := fun e => by
    rw [aux_sym_7087, eq_of_nnreal_lem_303, show distNnrealIInfDef _ _ _ = 0 from e, mul_zero]
  refine (integral_nnreal_le_of_zmod_lem h (one.smul c)
    (fun g E hE => by beta_reduce; rw [smul_comm, (hG.aux_sym_7143 h).eqv g E hE])
    (fun g E hE => by beta_reduce; rw [smul_comm, (aux_sym_10068 h hG).eqv g E hE])
    (fun L hL => by rw [aux_eq_lem_8576 c one hL]; exact aux_sym_1793 (hG.aux_lem_12730 h hL).1) (fun L hL => by
      have e := aux_eq_lem_8576 (D := D) (η := η) (l := l) c (show aux_sym_5666 p 0 from aux_sym_5666.const 0) hL
      rw [_root_.smul_zero] at e
      exact e ▸ aux_sym_1793 (hG.aux_lem_12730 h hL).2) aux_lem_33160 _ _).1.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [finset_finsupp_eq_of_nnreal_lem,
    (measure_integrable_eq_zero_of_finset_lem _).choose_spec.2.2 _ (D.B aux_sym_5913) _ _ (lin_indep_zmod_lem_8 zero_ne_one) _ (one.smul c),
    D.aux_sym_5494, D.aux_sym_3515 (le_trans (by norm_num) h.aux_sym_9678)]
theorem finsupp_of_nnreal_lem (g : aux_sym_2902 p j) (i : ℕ) (c : ℝ≥0) :
    AuxNs1563 G g (Finsupp.single i c) (c • auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i))) ∧
    AuxNs1563 G g (Finsupp.single i c) (c • G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i))) := by
  rw [← (by simp : (c : ℝ) • Finsupp.single i (1 : ℝ) = Finsupp.single i (c : ℝ))]
  constructor <;> refine AuxNs1563.smul h hG ?_ c
  · simpa using finsupp_of_nnreal_lem_3 h hG g i (hG.aux_sym_7143 h).eqv (ϱ := 1) (by simpa using hG.aux_sym_3726 h)
      (by simpa using fun _ hL => (hG.nnreal_eq_zero_lem_8 h hL).1)
  · simpa using finsupp_of_nnreal_lem_3 h hG g i (aux_sym_10068 h hG).eqv (ϱ := 1)
      (by simpa using (hG.zmod_lt_lem_8 h j.le_succ).2.2.1)
      (by simpa [aux_sym_2604] using fun L (hL : AuxNs2909 L) =>
        hG.aux_sym_9005 h (hL.comp (zmod_lem_146 j.le_succ)))
theorem finsupp_of_zmod_nnreal_lem_2 (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    AuxNs1563 G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (zmodDef_68 G c v) := by
  obtain ⟨g, h0, h1, hs⟩ := submodule_zmod_eq_lem_2 (j := j) v
  have hu := (finsupp_of_nnreal_lem h hG g 0 c).1.box h hG (finsupp_of_nnreal_lem h hG g 1 c).2
  rw [h0, h1, ← eq_of_zmod_nnreal_lem_62] at hu
  refine hu.congr h hG (eq_of_submodule_zmod_lem_3 h hG g 1 {0, 1} {0, 1} hs c _ _ ?_ ?_) <;>
    intro i <;> rcases i with _ | _ | i <;> simp [Finsupp.single_apply] <;> omega
end AuxNs1518

namespace AuxNs5555
variable (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
open AuxNs1518
include h hG

omit h hG [W.IsDense] in
def auxDef_9001 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (zmodDef_26 j v) ⊞₂ O.G' (zmodDef_15 j v))

private theorem eq_of_zmod_nnreal_lem_48 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.auxDef_9001 c v = c • O.aux_sym_8744 (aux_sym_1152 G 2) := by
  obtain ⟨g, h0, h1, hs⟩ := submodule_zmod_eq_lem_2 (j := j) v
  rw [auxDef_9001, ← h0, ← h1, aux_sym_7451, ← O.T.eq_of_nnreal_lem_456, ← O.T.eq_of_nnreal_lem_456, ← (dist_eq_lem_82 h hG O.T
      (subset_closure ⟨_, (finsupp_of_nnreal_lem h hG g 1 c).2⟩)
      (subset_closure ⟨_, (finsupp_of_nnreal_lem h hG g 0 c).2⟩)).2.1,
    ← aux_sym_7451, O.T.eq_of_nnreal_lem_456, aux_sym_7494, aux_sym_1152, (by decide : Finset.range 2 = {0, 1}),
    eq_of_submodule_zmod_lem h hG 1 g _ _ hs.symm, aux_sym_2010,
    eq_of_finset_lem_81 g (i := 0) (by simp) fun l => aux_lem_29883 h hG (aux_ne_zero_lem_581 g l),
    Finset.erase_insert (by simp), aux_sym_7945.aux_eq_lem_1467]

theorem finsupp_of_zmod_nnreal_lem (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.AuxNs3975 (O.auxDef_9001 c v) ∧ O.aux_sym_8744 (zmodDef_68 G c v) =
    O.Z.F (c • 1) (zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.auxDef_9001 c v := by
  obtain ⟨g, h0, h1, -⟩ := submodule_zmod_eq_lem_2 (j := j) v
  have k := fun i => O.aux_lem_7941 h hG (aux_ne_zero_lem_581 g i)
  have one : aux_sym_5666 p (1 : ℝ → ℝ≥0) := aux_sym_5666.const 1
  obtain ⟨φ, hφ, h_step_20666⟩ := aux_sym_3218 (aux_ne_zero_lem_581 g 0)
  have cone := O.Z.aux_lem_11811.cone
  rw [auxDef_9001, eq_of_zmod_nnreal_lem_62, ← finsupp_eq_of_zmod_lem (j := j), ← h0, ← h1]
  refine ⟨cone.smul c _ (cone.box _ (k 1) _ (k 0)), ?_⟩
  simp only [(dist_eq_lem_82 h hG O.T (subset_closure ⟨_, (finsupp_of_nnreal_lem h hG g 0 c).1⟩)
    (subset_closure ⟨_, (finsupp_of_nnreal_lem h hG g 1 c).2⟩)).2.1, O.T.eq_of_nnreal_lem_456, O.aux_lem_20000 h hG (aux_ne_zero_lem_581 g 0),
    O.Z.aux_sym_3689 one c (aux_ne_zero_lem_581 g 0)]
  rw [← aux_sym_7451, ← aux_sym_7451]
  exact congrArg _ ((aux_sym_7494 _ _).trans (((O.Z.aux_sym_2786 one hφ h_step_20666).aux_eq_lem_3409 (k 1 _ φ hφ h_step_20666)
    (k 0 _ φ hφ h_step_20666)).symm.trans (aux_sym_7494 _ _)))
theorem card_le_of_zmod_nnreal_lem_3 (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * aux_sym_197 η) ≤ aux_sym_2804 (aux_sym_312 p C (O.auxDef_9001 c) s) ^ 2 := by
  have hP : j * aux_sym_197 η = aux_sym_2804 (O.aux_sym_8744 (aux_sym_1152 G 2)) ^ 2 / 2 := by
    rw [O.aux_sym_9635, ← aux_sym_2604, aux_eq_lem_13614 h hG]
    norm_num
  have lo := sum_le_lem_237 C (O.auxDef_9001 c) s (O.aux_sym_8744 (aux_sym_1152 G 2))
  simp only [O.eq_of_zmod_nnreal_lem_48 h hG, aux_sym_1725, aux_sym_2604, Finset.sum_const, nsmul_eq_mul] at lo
  rw [hP]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg C.card) c.coe_nonneg)
    (sub_nonneg.2 (lo.trans ((le_abs_self _).trans (aux_le_lem_2748 _ _)))),
    sq_nonneg (aux_sym_2804 (aux_sym_312 p C (O.auxDef_9001 c) s) - C.card * c * aux_sym_2804 (O.aux_sym_8744 (aux_sym_1152 G 2)))]
theorem le_of_nnreal_lem_34 (c : ℝ≥0) : O.Z.nnrealFinsetFinsuppDef c ≤ (D.B aux_sym_5913).nnrealFinsetFinsuppDef c := by
  have one : aux_sym_5666 p (1 : ℝ → ℝ≥0) := aux_sym_5666.const 1
  have sp := O.Z.of_zmod_finset_lem_4 (lin_indep_zmod_lem_8 zero_ne_one) (one.smul c) Finset.univ
    (O.auxDef_9001 c) (fun v _ => (O.finsupp_of_zmod_nnreal_lem h hG c v).1) OnePoint.infty
  have up := aux_le_lem_7685 h hG c
  have e := of_zmod_finset_lem_17 h hG O.T Finset.univ (fun v _ => finsupp_of_zmod_nnreal_lem_2 h hG c v) OnePoint.infty
  rw [← O.aux_sym_9635] at up
  rw [show O.aux_sym_8744 (aux_sym_312 p Finset.univ (zmodDef_68 G c) OnePoint.infty) = _ from e,
    aux_sym_2444.aux_eq_lem_16612 _ (fun v _ => (O.finsupp_of_zmod_nnreal_lem h hG c v).2), sp.1, aux_eq_lem_15214, sp.2] at up
  rw [finset_finsupp_eq_of_nnreal_lem]
  linarith [O.card_le_of_zmod_nnreal_lem_3 h hG c Finset.univ OnePoint.infty]
theorem aux_decl_3 : O.Z.m = measureEnnrealDef p := by
  rw [← D.aux_sym_3515 (le_trans (by norm_num) h.aux_sym_9678), ← D.aux_sym_5494 aux_sym_5913]
  refine O.Z.aux_eq_lem_11068 (D.B aux_sym_5913) ?_ (O.le_of_nnreal_lem_34 h hG)
  have aux_sym_1112 : (D.B aux_sym_5913).m.real Set.univ = Real.log p := by
    rw [D.aux_sym_5494]
    exact D.log_eq_zero_lem_7.2.2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    ((O.log_eq_lem_6 h hG).trans aux_sym_1112.symm)
end AuxNs5555

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
