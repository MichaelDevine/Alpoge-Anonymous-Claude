import Proofs.Matrix.MatrixSubgroupComplexEq8
import Proofs.MvPolynomial.MvpolyMatrixComplex89
import Proofs.MvPolynomial.MvpolyMatrixComplexNeZero5
import Proofs.MvPolynomial.MvpolyIdealComplexLe2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs1170
open aux_sym_6671 aux_sym_4729.K MvPolynomial
theorem eval_eq_of_mvpoly_complex_lem_27 {σ : Type} [Fintype σ] {j : ℕ} {P : MvPolynomial σ ℂ} (p : P.IsHomogeneous j) (s : ℂ) (x : σ → ℂ) :
    eval (fun i => s * x i) P = s ^ j * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = j := by rw [← p (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem of_complex_lem_731 {Z r : ℕ} {P : MvPolynomial (Fin r) ℂ} (z : aux_sym_6058 Z) (l : r ≤ Z) (p : AuxNs30 Z P) {x : Fin r → ℂ} (s : ∀ i, aux_sym_1701 Z (x i)) :
    aux_sym_1701 (A 1 Z) (eval x P) := by
  have : aux_sym_2733 (aux_sym_4813 z) r 0 := ⟨l⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 z) x 0 := ⟨fun y => s y.1⟩
  have := aux_sym_360.aux_sym_1783 (s := aux_sym_4813 z) p
  exact aux_lem_7231 (K.aux_sym_13 (K := ℂ) (aux_sym_4813 z) 99 (b := eval x P) (by decide) ()) (aux_le_lem_1210 z 99)
theorem prod_of_complex_lem_4 {Z j r : ℕ} (z : aux_sym_6058 Z) (l : j ≤ Z) {x : Fin r → ℂ} (s : ∀ i, aux_sym_1701 Z (x i)) (I : Fin j → Fin r) :
    aux_sym_1701 (A 1 Z) (∏ l, x (I l)) := by
  have : aux_sym_2733 (aux_sym_4813 z) j 0 := ⟨l⟩
  have : ∀ i, aux_sym_8737 ℂ (aux_sym_4813 z) (x i) 0 := fun i => ⟨fun _ => s i⟩
  exact aux_lem_7231 (K.aux_sym_13 (K := ℂ) (aux_sym_4813 z) 99 (b := ∏ l, x (I l)) (by decide) ()) (aux_le_lem_1210 z 99)
theorem aux_lem_12469 (aux_sym_10261 : auxDef_369) (aux_sym_1028 : aux_sym_7188.complexDef_243) (pr : aux_sym_10278.compactDef_4) (aux_sym_8370 : complexFinsetDef_15) {F : ℕ → ℕ} (g : AuxStruct114 F) (wr : complexDef_385 F) : auxDef_13555 F := by
  intro D R q h B l M m v m0 aux_sym_8287
  obtain ⟨w, r, η, d, sz, aux_sym_4002, va⟩ := h B l M m v m0 aux_sym_8287
  obtain ⟨β, hβ⟩ := (aux_sym_1028 D).1
  obtain ⟨cd, c⟩ := aux_sym_7188.K.ex aux_sym_1028 hβ
  obtain ⟨t, P, t0, hP⟩ := wr D R q h (F B) (l.trans (aux_sym_10656 g B)) M w r η β (aux_lem_32283 v (aux_sym_10656 g B)) sz aux_sym_4002
    (fun B' b => va B' ((aux_sym_10656 g B).trans b)) hβ
  have aux_sym_1876 : AuxStruct114 (aux_sym_8270 F) := aux_lem_27188 g (j := 99) (by omega)
  have aux_sym_6904 : ∀ x, F x ≤ aux_sym_8270 F x := aux_lem_14776 g (j := 1) (k := 99) (by omega)
  generalize aux_sym_8270 F = G at hP aux_sym_1876 aux_sym_6904 ⊢
  have a1 : ∀ x, A 1 x ≤ G x := fun x => (aux_le_lem_6523 (by omega) x).trans (aux_sym_1876.le x)
  have top : ∀ x, G (G (G x)) ≤ aux_sym_8270 G x := aux_lem_14776 aux_sym_1876 (j := 3) (k := 99) (by omega)
  have nz : ∀ y ∈ D.X, ∃ I, eval (η y) (P I) ≠ 0 := fun y x => (AuxNs3854.aux_sym_8220 c aux_sym_10261 v.1 v.2.1 aux_sym_4002.2 x).imp fun I n =>
    right_ne_zero_of_mul (((hP I).2.2 y x).symm.trans_ne (pow_ne_zero w n))
  obtain ⟨k, aux_sym_5336, e, u, θ, u0, aux_sym_8874, hθ⟩ := AuxNs3854.complex_norm_ne_zero_of_mvpoly_lem aux_sym_8370 v.1 v.2.1 aux_sym_4002.2 (Nat.succ_pos _) (Q := P) (fun I => ⟨(hP I).1, fun t' =>
    AuxNs3854.aux_lem_26616 (pr D M w r η β I v.1 v.2.1 (AuxNs3854.aux_lem_5866 aux_sym_4002.2) hβ).2.1 (t' / t) fun y x =>
      ((congrArg (t' / t * ·) ((hP I).2.2 y x)).trans (by rw [← mul_assoc, div_mul_cancel₀ _ t0])).symm⟩) nz
  have b : aux_sym_6058 (F B) := q.sd.1.trans (l.trans (aux_sym_10656 g B))
  have : aux_sym_2733 (aux_sym_4813 b) w 0 := ⟨le_of_add_le_left sz⟩
  have : aux_sym_2733 (aux_sym_4813 b) r 0 := ⟨le_of_add_le_right sz⟩
  have : aux_sym_2733 (aux_sym_4813 b) (W.aux_decl_190 D) 0 := ⟨((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans (q.sd.2.1.1.trans (l.trans (aux_sym_10656 g B)))⟩
  have n1 : w * (W.aux_decl_190 D + 1) + 1 ≤ A 1 (F B) := aux_le_lem_3231 b _
  have aux_sym_6544 : w * (w * (W.aux_decl_190 D + 1) + 1) + (Fintype.card (Fin (W.aux_decl_190 D + 1) → Fin r) + r ^ (w * (W.aux_decl_190 D + 1) + 1)) ≤ A 1 (F B) := aux_le_lem_3231 b _
  refine ⟨_, k, θ, d.mul_right _, (((Nat.add_le_add_left aux_sym_5336 _).trans aux_sym_6544).trans (a1 _)).trans
    ((aux_sym_1876.mono ((aux_sym_6904 B).trans (aux_sym_10656 aux_sym_1876 _))).trans (top B)), aux_sym_8874, fun B' l' y cm => ⟨fun z => ?_, ?_⟩⟩
  · obtain ⟨I, n⟩ := nz y cm.1.1
    obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_sym_8874.1.2.2.2.2 1 (fun y => eval (η y) (P I)) (by rw [mul_one]; exact AuxNs3854.aux_lem_1535 (AuxNs3854.aux_lem_5866 aux_sym_4002.2) (hP I).1)
    refine n ((aux_sym_1492 y cm.1.1).trans ?_)
    rw [z, eval_zero]
    exact aux_sym_1323.coeff_eq_zero (by simp)
  obtain ⟨-, s, s0, hs⟩ := va B' l' y cm
  have m1 : G (F B) ≤ G (F B') := aux_sym_1876.mono (g.mono l')
  have z : aux_sym_6058 (G (F B')) := b.trans ((aux_sym_10656 aux_sym_1876 _).trans m1)
  have hs' := fun i => aux_lem_7231 (hs i) (aux_sym_10656 aux_sym_1876 _)
  refine ⟨s ^ (w * (W.aux_decl_190 D + 1) + 1) / u, div_ne_zero (pow_ne_zero _ s0) u0, fun i =>
    aux_lem_7231 (R := A 1 (G (F B'))) ?_ ((a1 _).trans ((aux_sym_1876.mono (aux_sym_1876.mono (aux_sym_6904 B'))).trans (top B')))⟩
  rw [hθ, ← mul_assoc, div_mul_cancel₀ _ u0]
  rcases e i with I | I
  · rw [Sum.elim_inl, ← eval_eq_of_mvpoly_complex_lem_27 (hP I).1]
    exact of_complex_lem_731 z ((le_of_add_le_right sz).trans ((aux_sym_10656 aux_sym_1876 _).trans m1))
      ⟨(hP I).1.totalDegree_le.trans (n1.trans ((a1 _).trans m1)), fun μ => aux_lem_7231 ((hP I).2.1 μ) m1⟩ hs'
  · have := prod_of_complex_lem_4 z (n1.trans ((a1 _).trans m1)) hs' I
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at this
    simpa only [Sum.elim_inr, map_prod, eval_X] using this

end aux_sym_4729.aux_sym_6445.AuxNs1170
