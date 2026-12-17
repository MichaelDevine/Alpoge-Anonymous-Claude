module

public import Proofs.Measure.MeasureSubmoduleLinearMapEq2
public import Proofs.Measure.MeasureSubmoduleLinIndepLe
import Proofs.Measure.MeasureSubmoduleZmodEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}
variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

namespace AuxNs1518
omit [W.IsDense] in
theorem sum_le_lem_237 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, aux_sym_6129 (z v) u ≤ aux_sym_6129 (aux_sym_312 p C z s) u := by
  refine le_trans (le_of_eq ?_) (sum_le_lem_121 p _ _ _ u)
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => by rw [Function.leftInverse_invFun (aux_sym_138 p).injective v]

omit [W.IsDense] in
theorem ne_zero_of_zmod_lem_10 (v : OnePoint (ZMod p)) : zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  obtain ⟨g, hg, -⟩ := submodule_zmod_eq_lem_2 (j := 0) v
  rw [← finsupp_eq_of_zmod_lem (j := 0), ← hg]
  exact aux_ne_zero_lem_581 g 0

omit [W.IsDense] in
theorem finset_finsupp_eq_of_nnreal_lem {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) (c : ℝ≥0) : B.nnrealFinsetFinsuppDef c = aux_sym_2804 (aux_sym_312 p Finset.univ
    (fun v => B.F (c • 1) (zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2 := by
  have one : aux_sym_5666 p 1 := aux_sym_5666.const 1
  simp only [B.aux_sym_3689 one c (ne_zero_of_zmod_lem_10 _), AuxNs857.nnrealFinsetFinsuppDef]

omit [W.IsDense] in
theorem aux_lem_33160 : AuxNs2909 (aux_sym_352 (aux_sym_9634 (aux_sym_253 0 : aux_sym_7019 p j)) (aux_sym_9634 (aux_sym_253 1 : aux_sym_7019 p j))) :=
  (aux_lem_14047 (1 : aux_sym_2902 p j) (Fin.valEmbedding (n := 2))).comp (aux_lem_18682 (piFinTwoEquiv fun _ => _))

theorem aux_eq_lem_8576 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    aux_sym_92 D η l j c (c • γ) L = c • aux_sym_92 D η l j 1 γ L := by
  have e : aux_sym_7499 η l j c (c • γ) = c • aux_sym_7499 η l j 1 γ := by
    funext i μ
    simp only [aux_sym_7499, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_add, mul_assoc]
  rw [aux_sym_92, e]
  have aux_sym_8338 := aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := 1) hγ
  exact (integral_finset_eq_of_zmod_lem aux_sym_8338 aux_sym_8338 c hL).2.1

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
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * aux_sym_197 η) + (D.B aux_sym_5913).nnrealFinsetFinsuppDef c := by
  have one : aux_sym_5666 p 1 := aux_sym_5666.const 1
  have eqv : ∀ {x : aux_sym_6687 W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  have aux_sym_3679 : ∀ {Ξ x y : W.M.F}, aux_sym_7087 Ξ x y → aux_sym_7087 Ξ (c • x) (c • y) := fun hn => by
    rw [aux_sym_7087, eq_of_nnreal_lem_303, hn, mul_zero]
  have zero : ∀ L, AuxNs2909 L → aux_sym_92 D η l j c 0 L = c • aux_sym_92 D η l j 1 0 L := fun L hL => by
    rw [← aux_eq_lem_8576 (γ := 0) c (aux_sym_5666.const 0) hL, _root_.smul_zero]
  have := (integral_nnreal_le_of_zmod_lem (D := D) h (one.smul c) (eqv (hG.aux_sym_7143 h).eqv) (eqv (aux_sym_10068 h hG).eqv)
    (fun L hL => aux_eq_lem_8576 (D := D) c one hL ▸ aux_sym_3679 (hG.aux_lem_12730 h hL).1)
    (fun L hL => zero L hL ▸ aux_sym_3679 (hG.aux_lem_12730 h hL).2)
    aux_lem_33160 Finset.univ OnePoint.infty).1
  rwa [finset_finsupp_eq_of_nnreal_lem, (measure_integrable_eq_zero_of_finset_lem _).choose_spec.2.2 _ _ _ _ (lin_indep_zmod_lem_8 zero_ne_one) _ (one.smul c), D.aux_sym_5494,
    D.aux_sym_3515 (by linarith [h.aux_sym_9678])]

theorem finsupp_of_nnreal_lem (g : aux_sym_2902 p j) (i : ℕ) (c : ℝ≥0) : AuxNs1563 G g (Finsupp.single i c) (c • auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i))) ∧
    AuxNs1563 G g (Finsupp.single i c) (c • G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i))) := by
  have eqv : ∀ {x : aux_sym_6687 W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  refine ⟨finsupp_of_nnreal_lem_3 h hG g i (eqv (hG.aux_sym_7143 h).eqv) ((hG.aux_sym_3726 h).smul c) fun L hL => ?_,
    finsupp_of_nnreal_lem_3 h hG g i (eqv (aux_sym_10068 h hG).eqv) ((hG.zmod_lt_lem_8 h j.le_succ).2.2.1.smul c) fun L hL => ?_⟩
  · rw [aux_sym_1725, (hG.nnreal_eq_zero_lem_8 h hL).1]
  · rw [aux_sym_1725, aux_sym_2604, aux_sym_6687.up, hG.aux_sym_9005 h (hL.comp (zmod_lem_146 j.le_succ))]

theorem finsupp_of_zmod_nnreal_lem_2 (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    AuxNs1563 G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (zmodDef_68 G c v) := by
  obtain ⟨g, h₀, h₁, span⟩ := submodule_zmod_eq_lem_2 (j := j) v
  have β : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, 1} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  rw [eq_of_zmod_nnreal_lem_62, ← h₀, ← h₁]
  exact ((finsupp_of_nnreal_lem h hG g 0 c).1.box h hG (finsupp_of_nnreal_lem h hG g 1 c).2).congr h hG
    (eq_of_submodule_zmod_lem_3 h hG g 1 _ _ span c _ _ β β)
end AuxNs1518

namespace AuxNs5555
variable (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
open AuxNs1518
include h hG

omit h hG [W.IsDense] in
def auxDef_9001 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (zmodDef_26 j v) ⊞₂ O.G' (zmodDef_15 j v))

theorem finsupp_of_zmod_nnreal_lem (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.AuxNs3975 (O.auxDef_9001 c v) ∧ O.aux_sym_8744 (zmodDef_68 G c v) =
    O.Z.F (c • 1) (zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.auxDef_9001 c v := by
  obtain ⟨g, h₀, h₁, -⟩ := submodule_zmod_eq_lem_2 (j := j) v
  have one : aux_sym_5666 p 1 := aux_sym_5666.const 1
  have k₀ := O.aux_lem_7941 h hG (aux_ne_zero_lem_581 g 0)
  have k₁ := O.aux_lem_7941 h hG (aux_ne_zero_lem_581 g 1)
  have cone := O.Z.aux_lem_11811.cone
  rw [O.Z.aux_sym_3689 one c (ne_zero_of_zmod_lem_10 v), ← finsupp_eq_of_zmod_lem (j := j), auxDef_9001, eq_of_zmod_nnreal_lem_62, ← h₀, ← h₁]
  refine ⟨cone.smul c _ (cone.box _ k₁ _ k₀), ?_⟩
  obtain ⟨φ, hφ, hd⟩ := aux_sym_3218 (aux_ne_zero_lem_581 g 0)
  have aux_sym_2786 := O.Z.aux_sym_2786 one hφ hd
  rw [aux_sym_8744, (dist_eq_lem_82 h hG O.T (subset_closure ⟨_, (finsupp_of_nnreal_lem h hG g 0 c).1⟩)
    (subset_closure ⟨_, (finsupp_of_nnreal_lem h hG g 1 c).2⟩)).2.1, O.T.eq_of_nnreal_lem_456, O.T.eq_of_nnreal_lem_456, ← aux_sym_7451, ← aux_sym_7451]
  congr 1
  rw [aux_sym_7494, aux_sym_7494 (O.Z.F _ _),
    aux_sym_5591.aux_lem_58 aux_sym_2786 ((aux_sym_2786.aux_sym_6701 _).1 (k₁ _ φ hφ hd)) ((aux_sym_2786.aux_sym_6701 _).1 (k₀ _ φ hφ hd)),
    ← O.aux_lem_20000 h hG (aux_ne_zero_lem_581 g 0)]

theorem card_le_of_zmod_nnreal_lem_3 (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * aux_sym_197 η) ≤ aux_sym_2804 (aux_sym_312 p C (O.auxDef_9001 c) s) ^ 2 := by
  have h_step_50721 : aux_sym_2804 (O.aux_sym_8744 (aux_sym_1152 G 2)) ^ 2 = 2 * (j * aux_sym_197 η) := by
    rw [O.aux_sym_9635, ← aux_sym_2604, aux_eq_lem_13614 h hG, Nat.cast_ofNat]
  have h_step_9332 : ∀ a : aux_sym_7019 p j, zmodDef_53 a ≠ 0 → a.support ⊆ Finset.range 2 → j * aux_sym_197 η ≤ aux_sym_6129 (O.aux_sym_8744 (aux_sym_1152 G 2)) (O.G' a) :=
    fun a ha ha' => by
      refine le_trans (ge_of_eq ?_) (O.aux_le_lem_5381 _ _)
      rw [← aux_eq_lem_12005 h hG, eq_of_finset_lem_74 h hG bot_le ha ha']
  have aux_sym_5829 : ∀ v, c * aux_sym_2804 (O.aux_sym_8744 (aux_sym_1152 G 2)) ^ 2 ≤ aux_sym_6129 (O.auxDef_9001 c v) (O.aux_sym_8744 (aux_sym_1152 G 2)) := fun v => by
    obtain ⟨g, h₀, h₁, -⟩ := submodule_zmod_eq_lem_2 (j := j) v
    have := aux_lem_27896 (O.aux_sym_8744 (aux_sym_1152 G 2)) (O.G' (zmodDef_26 j v)) (O.G' (zmodDef_15 j v))
    have := h_step_9332 _ (h₀ ▸ aux_ne_zero_lem_581 g 0) (finset_subset_of_zmod_lem v).1
    have := h_step_9332 _ (h₁ ▸ aux_ne_zero_lem_581 g 1) (finset_subset_of_zmod_lem v).2
    rw [auxDef_9001, aux_sym_1725, aux_sym_876, h_step_50721]
    exact mul_le_mul_of_nonneg_left (by linarith) c.2
  have pos := (Finset.card_nsmul_le_sum C _ _ fun v _ => aux_sym_5829 v).trans ((sum_le_lem_237 C _ s _).trans
    ((le_abs_self _).trans (aux_le_lem_2748 _ _)))
  rw [mul_right_comm, mul_assoc 2, mul_comm (j * aux_sym_197 η), ← mul_assoc, mul_right_comm, ← h_step_50721, mul_comm, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) (aux_sym_6881 _)) ?_ 2
  rcases (aux_sym_6881 (O.aux_sym_8744 (aux_sym_1152 G 2))).eq_or_lt with e | e
  · rw [← e, mul_zero]
    exact aux_sym_6881 _
  · refine le_of_mul_le_mul_right ?_ e
    rw [nsmul_eq_mul] at pos
    linarith

theorem le_of_nnreal_lem_34 (c : ℝ≥0) : O.Z.nnrealFinsetFinsuppDef c ≤ (D.B aux_sym_5913).nnrealFinsetFinsuppDef c := by
  have one : aux_sym_5666 p 1 := aux_sym_5666.const 1
  have le := aux_le_lem_7685 h hG c
  obtain ⟨split, aux_sym_8686⟩ := O.Z.of_zmod_finset_lem_4 (lin_indep_zmod_lem_8 zero_ne_one) (one.smul c) Finset.univ (O.auxDef_9001 c)
    (fun v _ => (O.finsupp_of_zmod_nnreal_lem h hG c v).1) OnePoint.infty
  rw [← O.aux_sym_9635, aux_sym_8744, of_zmod_finset_lem_17 h hG O.T _ fun v _ => finsupp_of_zmod_nnreal_lem_2 h hG c v, funext fun v => (O.finsupp_of_zmod_nnreal_lem h hG c v).2, split,
    aux_eq_lem_15214, aux_sym_8686, ← finset_finsupp_eq_of_nnreal_lem] at le
  linarith [O.card_le_of_zmod_nnreal_lem_3 h hG c Finset.univ OnePoint.infty]

theorem aux_decl_3 : O.Z.m = measureEnnrealDef p := by
  rw [← D.aux_sym_3515 (by linarith [h.aux_sym_9678]), ← D.aux_sym_5494 aux_sym_5913]
  refine O.Z.aux_eq_lem_11068 _ ?_ (O.le_of_nnreal_lem_34 h hG)
  rw [← measureReal_eq_measureReal_iff, O.log_eq_lem_6 h hG, D.aux_sym_5494, D.log_eq_zero_lem_7.2.2]
end AuxNs5555

end aux_sym_4249.aux_sym_1256
