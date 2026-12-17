module

public import Proofs.Measure.MeasureSubmoduleLinearMap4
public import Proofs.Measure.MeasurableMeasureLinIndepNe
public import Proofs.Measure.MeasureZmodPrime38

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {η l : ℝ}

theorem zmod_eq_lem_169 (c : ZMod p) : aux_sym_1611 p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have : c.val < p ^ (j + 1) := (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [aux_sym_1611, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem aux_sym_2273 : aux_sym_1611 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  simpa [ZMod.val_one] using zmod_eq_lem_169 (p := p) (j := j) 1
theorem aux_eq_lem_8300 (a b : aux_sym_7019 p j) : zmodDef_53 (a + b) = zmodDef_53 a + zmodDef_53 b := Finsupp.ext fun l => aux_sym_1907 (a l) (b l)
theorem eq_of_zmod_lem_286 (c : ZMod (p ^ (j + 1))) (a : aux_sym_7019 p j) : zmodDef_53 (c • a) = aux_sym_1611 p 0 c • zmodDef_53 a :=
  Finsupp.ext fun l => aux_sym_2518 c (a l)
theorem aux_lem_21082 (g : aux_sym_2902 p j) {a b : ℕ} (h : a ≠ b) : LinearIndependent (ZMod p) ![zmodDef_53 (aux_sym_53 g a), zmodDef_53 (aux_sym_53 g b)] := by
  obtain ⟨c, -, hc, -⟩ := zmod_eq_lem_14 (p := p) (n := j)
  have := (lin_indep_zmod_lem_8 (p := p) h).map' (c g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  funext i
  fin_cases i <;> simp [← hc, finsupp_eq_lem_118]
theorem aux_ne_zero_lem_581 (g : aux_sym_2902 p j) (a : ℕ) : zmodDef_53 (aux_sym_53 g a) ≠ 0 := (aux_lem_21082 g a.succ_ne_self.symm).ne_zero 0
omit [Fact p.Prime] in
theorem aux_lem_26581 {g : aux_sym_2902 p j} {a b : ℕ} {x : aux_sym_7019 p j} (h : x ∈ aux_sym_5458 g {a, b}) :
    auxDef_10189 (aux_sym_9634 x) (aux_sym_352 (aux_sym_9634 (aux_sym_53 g a)) (aux_sym_9634 (aux_sym_53 g b))) := by
  rw [aux_sym_5458, Finset.coe_pair, Set.image_pair, Submodule.mem_span_pair] at h
  obtain ⟨c, c', rfl⟩ := h
  rw [aux_sym_9634, aux_lem_32335, aux_eq_lem_4425, aux_eq_lem_4425]
  exact aux_lem_24822 (aux_sym_352 (aux_sym_9634 (aux_sym_53 g a)) (aux_sym_9634 (aux_sym_53 g b))) fun y => c * y.1 + c' * y.2

abbrev aux_sym_3836 (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def matrixZmodPrimeDef_11 (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, aux_sym_3836 j (6 : ZMod p); 1, aux_sym_3836 j (2 : ZMod p)]
theorem zmod_lem_12 (h : aux_sym_5591 p η l) : IsUnit (aux_sym_3836 j (6 : ZMod p) - aux_sym_3836 j (2 : ZMod p)) := by
  rw [aux_sym_8872]
  intro e
  have := aux_sym_1907 (aux_sym_3836 j (6 : ZMod p) - aux_sym_3836 j (2 : ZMod p)) (aux_sym_3836 j (2 : ZMod p))
  rw [e, sub_add_cancel, zmod_eq_lem_169, zmod_eq_lem_169] at this
  exact zmod_ne_zero_lem_29 h (by linear_combination this)
theorem aux_lem_9865 (h : aux_sym_5591 p η l) : IsUnit (matrixZmodPrimeDef_11 p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, matrixZmodPrimeDef_11, Matrix.det_fin_two_of]
  simpa using (zmod_lem_12 h).neg

structure Base (g : aux_sym_2902 p j) : Prop where
  aux_sym_843 : aux_sym_53 g 0 + aux_sym_3836 j (6 : ZMod p) • aux_sym_53 g 1 = aux_sym_253 0
  two : aux_sym_53 g 0 + aux_sym_3836 j (2 : ZMod p) • aux_sym_53 g 1 = aux_sym_253 1
  sp : aux_sym_5458 g {0, 1} = aux_sym_5458 1 {0, 1}

theorem aux_lem_29971 (h : aux_sym_5591 p η l) : ∃ g : aux_sym_2902 p j, Base g := by
  obtain ⟨k, hk⟩ := aux_lem_30523 (p := p) (n := j)
    ![aux_sym_253 0 + aux_sym_3836 j (6 : ZMod p) • aux_sym_253 1, aux_sym_253 0 + aux_sym_3836 j (2 : ZMod p) • aux_sym_253 1] (by
      have : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : auxDef_270 p) + (6 : ZMod p) • Finsupp.single 1 1,
          Finsupp.single 0 1 + (2 : ZMod p) • Finsupp.single 1 1] := by
        rw [LinearIndependent.pair_iff]
        intro s t e
        have e₀ : s + t = 0 := by simpa using DFunLike.congr_fun e 0
        have e₁ : s * 6 + t * 2 = 0 := by simpa using DFunLike.congr_fun e 1
        have : s = 0 := (mul_eq_zero.1 (by linear_combination e₁ - 2 * e₀ : 4 * s = 0)).resolve_left (zmod_ne_zero_lem_29 h)
        exact ⟨this, by simpa [this] using e₀⟩
      convert this using 1
      funext i
      fin_cases i <;> simp only [aux_eq_lem_8300, eq_of_zmod_lem_286, finsupp_eq_lem_118, zmod_eq_lem_169, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]) Fin.valEmbedding
  have aux_sym_843 : aux_sym_53 k⁻¹ 0 + aux_sym_3836 j (6 : ZMod p) • aux_sym_53 k⁻¹ 1 = aux_sym_253 0 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 0).symm
  have two : aux_sym_53 k⁻¹ 0 + aux_sym_3836 j (2 : ZMod p) • aux_sym_53 k⁻¹ 1 = aux_sym_253 1 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 1).symm
  refine ⟨k⁻¹, aux_sym_843, two, aux_eq_lem_7846 ?_ ?_⟩
  · obtain ⟨u, hu⟩ := zmod_lem_12 (j := j) h
    have m₁ : aux_sym_53 k⁻¹ 1 ∈ aux_sym_5458 (1 : aux_sym_2902 p j) {0, 1} := by
      have : aux_sym_53 k⁻¹ 1 = (u⁻¹ : (ZMod (p ^ (j + 1)))ˣ).1 • (aux_sym_253 0 - aux_sym_253 1) := by
        rw [← aux_sym_843, ← two, add_sub_add_left_eq_sub, ← sub_smul, ← hu, smul_smul, Units.inv_mul, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (sub_mem (aux_sym_1381 1 (l := 0) (by simp)) (aux_sym_1381 1 (l := 1) (by simp)))
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨eq_sub_of_add_eq aux_sym_843 ▸ sub_mem (aux_sym_1381 1 (l := 0) (by simp)) (Submodule.smul_mem _ _ m₁), m₁⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨show aux_sym_253 0 ∈ _ from aux_sym_843 ▸ add_mem (aux_sym_1381 _ (by simp)) (Submodule.smul_mem _ _ (aux_sym_1381 _ (by simp))),
      show aux_sym_253 1 ∈ _ from two ▸ add_mem (aux_sym_1381 _ (by simp)) (Submodule.smul_mem _ _ (aux_sym_1381 _ (by simp)))⟩

namespace Base
variable {g : aux_sym_2902 p j} (hg : Base g)
include hg
theorem zmod_eq_lem_38 : aux_sym_7866 p j 0 = fun ω => aux_sym_9634 (aux_sym_53 g 0) ω + aux_sym_3836 j (6 : ZMod p) * aux_sym_9634 (aux_sym_53 g 1) ω := by
  rw [aux_sym_7866, ← hg.aux_sym_843, aux_sym_9634, aux_lem_32335, aux_eq_lem_4425]
theorem zmod_eq_lem_243 : aux_sym_7866 p j 1 = fun ω => aux_sym_9634 (aux_sym_53 g 0) ω + aux_sym_3836 j (2 : ZMod p) * aux_sym_9634 (aux_sym_53 g 1) ω := by
  rw [aux_sym_7866, ← hg.two, aux_sym_9634, aux_lem_32335, aux_eq_lem_4425]
theorem aux_lem_11381 : aux_sym_378 (matrixZmodPrimeDef_11 p j 0) ![aux_sym_9634 (aux_sym_53 g 0), aux_sym_9634 (aux_sym_53 g 1)] = aux_sym_7866 p j 0 := by
  rw [hg.zmod_eq_lem_38]; funext ω; simp [aux_sym_378, matrixZmodPrimeDef_11]
theorem aux_eq_lem_5504 : aux_sym_378 (matrixZmodPrimeDef_11 p j 1) ![aux_sym_9634 (aux_sym_53 g 0), aux_sym_9634 (aux_sym_53 g 1)] = aux_sym_7866 p j 1 := by
  rw [hg.zmod_eq_lem_243]; funext ω; simp [aux_sym_378, matrixZmodPrimeDef_11]
theorem aux_decl_1006 : auxDef_10189 (aux_sym_352 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1))) (aux_sym_9334 p j 0 1) := fun a b e =>
  Prod.ext (aux_lem_26581 (g := 1) (hg.sp ▸ aux_sym_1381 g (by simp)) a b e) (aux_lem_26581 (g := 1) (hg.sp ▸ aux_sym_1381 g (by simp)) a b e)
theorem zmod_finsupp_eq_lem : zmodDef_303 p (zmodDef_53 (aux_sym_53 g 0)) (zmodDef_53 (aux_sym_53 g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  rw [← finsupp_eq_lem_118 (j := j), ← hg.aux_sym_843, aux_eq_lem_8300, eq_of_zmod_lem_286, zmod_eq_lem_169]; rfl
theorem aux_eq_lem_14203 : zmodDef_303 p (zmodDef_53 (aux_sym_53 g 0)) (zmodDef_53 (aux_sym_53 g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  rw [← finsupp_eq_lem_118 (j := j), ← hg.two, aux_eq_lem_8300, eq_of_zmod_lem_286, zmod_eq_lem_169]; rfl
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem aux_lem_6219 {a : aux_sym_1797 → Γ} {b : aux_sym_1797 → Δ} {c : aux_sym_1797 → Θ} (h : AuxNs2909 (aux_sym_352 (aux_sym_352 a b) c)) : AuxNs2909 (aux_sym_352 b (aux_sym_352 a c)) :=
  aux_lem_29502 h (f := fun x => (x.1.2, x.1.1, x.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => ((x.2.1, x.1), x.2.2), fun _ => rfl, fun _ => rfl⟩)

theorem eq_of_nnreal_lem_101 [W.IsDense] [AddCommGroup Γ] {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • aux_sym_9505 W E) {L A : aux_sym_1797 → Γ} {Y : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 (aux_sym_352 L Y) A)) {y : W.M.F}
    (hN : AuxNs3846 y) (hy : aux_sym_34 Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • aux_sym_9505 W A = (y ⊞₂ x L) ⊞₂ ϱ • aux_sym_9505 W A := by
  obtain ⟨-, u, i⟩ := aux_sym_3104.1 (aux_lem_6219 h)
  obtain ⟨h_step_54936, aux_sym_9707, -⟩ := aux_sym_3104.1 u
  have aux_sym_5055 : aux_sym_34 (aux_sym_352 L A) (ϱ • aux_sym_9505 W A) := ((aux_lem_5172 A).1.smul ϱ _ (aux_sym_9660 aux_sym_9707.1)).mono (aux_sym_2975 L A)
  rw [← (dist_eq_lem_62 i hN hy ((hx.aux_sym_35 (aux_sym_3104.1 (aux_lem_3356 u)).1).mono
      (aux_lem_24822 (aux_sym_352 L A) fun x => x.1 + x.2)) aux_sym_5055).2,
    ← (dist_eq_lem_62 i hN hy ((hx.aux_sym_35 h_step_54936).mono (aux_sym_10186 L A)) aux_sym_5055).2, hle L A u]
end Shift

variable {D : AuxNs413 W} {G : aux_sym_6687 W j}
structure AuxStruct209 (O : AuxNs5555 D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : aux_sym_34 (aux_sym_9334 p j 0 1) u
  aux_sym_4902 : AuxNs1563 G 1 (aux_sym_5783 {0, 1} c) u
  aux_sym_8744 : O.aux_sym_8744 u = c • (O.G' (aux_sym_253 0) ⊞₂ O.G' (aux_sym_253 1)) ⊞₂ (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  aux_sym_3679 : aux_sym_7087 (auxDef_1815 W j) u (aux_sym_92 D η l j c a (aux_sym_7866 p j 0) ⊞₂ aux_sym_92 D η l j c a' (aux_sym_7866 p j 1))
  shift : ∃ τ : auxDef_4947, aux_decl_574 τ (aux_sym_7866 p j 0) = (fun ω => aux_sym_7866 p j 0 ω + aux_sym_7866 p j 2 ω) ∧
    aux_decl_574 τ (aux_sym_7866 p j 1) = (fun ω => aux_sym_7866 p j 1 ω + aux_sym_7866 p j 2 ω) ∧ aux_decl_574 τ (aux_sym_7866 p j 2) = aux_sym_7866 p j 2 ∧
    τ • (c • aux_sym_9505 W (aux_sym_7866 p j 2) ⊞₂ u) = c • aux_sym_9505 W (aux_sym_7866 p j 2) ⊞₂ u

theorem aux_lem_641 : AuxNs2909 (aux_sym_352 (aux_sym_9334 p j 0 1) (aux_sym_7866 p j 2)) :=
  ((aux_lem_31127 zero_ne_one).aux_sym_352 (aux_lem_10079 2) (by simp [aux_sym_1563, aux_iff_lem_757])).aux_sym_4795

variable [W.IsDense] (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
include h hG
theorem aux_eq_lem_11569 (g : aux_sym_2902 p j) {a b : ℕ} (hab : a ≠ b) : O.G' (aux_sym_53 g a) ⊞₂ O.G' (aux_sym_53 g b) = O.aux_sym_8744 (aux_sym_2010 G g {a, b}) := by
  rw [aux_sym_2010, aux_eq_lem_14272 hab]
  exact (dist_eq_lem_82 h hG O.T (aux_mem_lem_1884 ((O.aux_lem_27726 h hG).aux_sym_4902 h hG g a))
    (aux_mem_lem_1884 ((O.aux_lem_27726 h hG).aux_sym_4902 h hG g b))).2.1.symm

variable {O}
theorem aux_sym_5632 {h_step_12601 h_step_26546 : ℝ → ℝ≥0} (hb : AuxNs2234 p η l h_step_12601 h_step_26546) {S : Set ℝ} (hS : MeasurableSet S) {x : aux_sym_6687 W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : aux_sym_2902 p j} (hg : Base g) :
    AuxStruct209 O (aux_sym_162 p l) (S.indicator h_step_12601) (S.indicator h_step_26546) (aux_sym_312 p (aux_sym_1150 p)
      (aux_sym_5829 x (fun E => l.toNNReal • G.up (j + 1) E) (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1))) (6 : ZMod p)) := by
  have hE := aux_lem_33160 g zero_ne_one
  have ny := of_nnreal_lem_113 (O.aux_lem_27726 h hG).aux_sym_2841 l.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), aux_sym_34 (aux_sym_352 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)))
      (aux_sym_5829 x (fun E => l.toNNReal • G.up (j + 1) E) (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) v) := fun v =>
    (aux_lem_10403 hx.aux_sym_2841.eqv ny.eqv (aux_lem_14401 hE v).1).mono (aux_lem_14401 hE v).2.1
  refine ⟨((aux_lem_10354 _).fib _ _ _ fun v _ => fix v).mono hg.aux_decl_1006, aux_lem_23856 h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := AuxNs1563.aux_sym_347 h hG (aux_sym_1150 p) (fun v _ => (hx.finsupp_lem_16 h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [finsupp_eq_of_nnreal_lem_3 zero_ne_one, aux_sym_162, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.of_zmod_finset_lem_17 h hG, hb.aux_sym_5632 _ _ _ _ (aux_lem_21082 g zero_ne_one) S hS, hg.zmod_finsupp_eq_lem, hg.aux_eq_lem_14203,
      aux_eq_lem_11569 O h hG g zero_ne_one, eq_of_submodule_zmod_lem h hG g 1 _ _ hg.sp, ← aux_eq_lem_11569 O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.nnreal_card_lem_3 h hG hE (aux_sym_1150 p) (card_eq_lem_58 h).ge (zmod_lem_42 h)).1
    have n₂ := aux_lem_9134 D (by linarith [h.aux_sym_9678]) hE (aux_lem_9865 h)
      (aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_162 p l) (hb.hp.aux_decl_155 hS))
      (aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_162 p l) (hb.hm.aux_decl_155 hS))
    have e := (finset_eq_of_matrix_zmod_lem (W := W) (aux_lem_1808 hE) _ (aux_lem_9865 h)).1
    rw [zmodFinsetDef_2, zmodFinsetDef_2, finset_eq_lem_94, finset_eq_lem_94, hg.aux_lem_11381, hg.aux_eq_lem_5504] at e
    rw [hb.aux_decl_193 D h hS _ hE, zmodFinsetDef_2, finset_eq_lem_94] at n₁
    rw [hg.aux_lem_11381, hg.aux_eq_lem_5504] at n₂
    simp only [matrixZmodPrimeDef_11, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, aux_sym_2273, zmod_eq_lem_169] at n₂
    rw [auxDef_1815, e]
    exact aux_lem_17280 n₁ (aux_lem_26128 n₂)
  · obtain ⟨-, aux_sym_9707, iA⟩ := aux_sym_3104.1 (aux_lem_641 (p := p) (j := j))
    have i := iA.mono hg.aux_decl_1006 fun _ _ e => e
    have u₃ := aux_sym_3104.2 ⟨hE, aux_sym_9707, i⟩
    obtain ⟨h_step_15480, -, iX⟩ := aux_sym_3104.1 (u₃.comp (aux_lem_18682 (Equiv.prodAssoc _ _ _)) :
      AuxNs2909 (aux_sym_352 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_352 (aux_sym_9634 (aux_sym_53 g 1)) (aux_sym_7866 p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := aux_lem_23983 h_step_15480 iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, aux_sym_9634 (aux_sym_53 g 0) (τ.1.symm ω) = aux_sym_9634 (aux_sym_53 g 0) ω + aux_sym_7866 p j 2 ω := congrFun t₁
    have aux_sym_4655 : ∀ ω, aux_sym_9634 (aux_sym_53 g 1) (τ.1.symm ω) = aux_sym_9634 (aux_sym_53 g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have aux_sym_6470 : aux_decl_574 τ (aux_sym_7866 p j 2) = aux_sym_7866 p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, aux_sym_6470, ?_⟩
    · rw [hg.zmod_eq_lem_38]; funext ω; simp only [Function.comp_apply, tX, aux_sym_4655]; ring
    · rw [hg.zmod_eq_lem_243]; funext ω; simp only [Function.comp_apply, tX, aux_sym_4655]; ring
    rw [aux_sym_7494, aux_sym_162, ← nnreal_card_eq_of_zmod_lem_5 aux_sym_9707 i.symm _ _ fun v _ => fix v]
    refine (aux_eq_lem_12582 {τ}).fib _ _ _ (fun v aux_sym_6589 _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    obtain ⟨h_step_54936, fL, -⟩ := aux_lem_14401 hE (s : OnePoint (ZMod p))
    obtain ⟨h_step_1997, h_step_17257, -⟩ := aux_sym_3104.1 h_step_54936
    have h_step_53533 : aux_decl_574 τ (aux_sym_4010 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) (s : OnePoint (ZMod p))) =
        fun ω => aux_sym_4010 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) (s : OnePoint (ZMod p)) ω + aux_sym_7866 p j 2 ω := by
      funext ω; simp only [aux_sym_4010, Function.comp_apply, tX, aux_sym_4655]; ring
    rw [e, Function.Embedding.coeFn_mk, aux_sym_5829, aux_sym_5795, aux_sym_5795, hx.aux_sym_2841.eqv τ _ h_step_1997, ny.eqv τ _ h_step_17257, smul_comm, aux_sym_7913 τ aux_sym_9707.1,
      aux_sym_6470, h_step_53533, show aux_decl_574 τ (aux_sym_8286 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) (s : OnePoint (ZMod p))) = _ from funext aux_sym_4655,
      aux_sym_7494 (x _), aux_sym_7494 (x _)]
    exact eq_of_nnreal_lem_101 hx.aux_sym_2841.eqv hx.le (aux_sym_3104.2 ⟨h_step_54936, aux_sym_9707, i.mono fL fun _ _ e => e⟩) (ny.aux_sym_3123 _ h_step_17257)
      (ny.eqv.aux_sym_35 h_step_17257)

end aux_sym_4249.aux_sym_1256.AuxNs2796
