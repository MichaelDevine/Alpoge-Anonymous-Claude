import Proofs.Measure.MeasurableMeasureIntegrable23

noncomputable section
open Complex Polynomial
namespace aux_sym_7646.aux_sym_8701
namespace AuxNs6370
section
variable {A : Type} [Ring A] [Algebra ℂ A] {x y z : A}
def aux_sym_10665 (x y : A) : Prop := x * y + y * x = 0
omit [Algebra ℂ A] in
theorem aux_sym_10665.symm (h : aux_sym_10665 x y) : aux_sym_10665 y x := (add_comm _ _).trans h
theorem aux_sym_10665.aux_sym_1193 (h : aux_sym_10665 x z) (k : aux_sym_10665 y z) (c d : ℂ) : aux_sym_10665 (c • (x + d • y)) z ∧ aux_sym_10665 (c • (x - d • y)) z := by
  unfold aux_sym_10665 at *
  constructor <;> simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left k] <;> module
omit [Algebra ℂ A] in
theorem aux_sym_10665.aux_sym_1126 (h : aux_sym_10665 x z) (k : aux_sym_10665 y z) : Commute (x * y) z := by
  rw [Commute, SemiconjBy, mul_assoc, eq_neg_of_add_eq_zero_left k, mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_neg, mul_assoc]
theorem aux_sym_10665.aux_sym_273 (h : aux_sym_10665 x x) : x * x = 0 := (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1 ((two_smul ℂ _).trans h)
end
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {u : V} {v : ℕ → ℂ}
theorem aux_sym_10665.AuxNs283 {x y : V →L[ℂ] V} (h : aux_sym_10665 x y) (u : V) : x (y u) = -y (x u) := eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h u)
theorem aux_decl_338 {T : V →L[ℂ] V} {μ : ℂ} (h : T u = μ • u) (p : ℂ[X]) : aeval T p u = p.eval μ • u := by
  induction p using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q a b => simp [a, b, add_smul]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp, h, map_smul, e, eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem aux_sym_35 (aux_sym_6589 : ∀ j, v j = n - 2 * j) {T : V →L[ℂ] V} {k : ℕ} (l : k ≤ n) (h : T u = v k • u) : aeval T (Lagrange.basis (Finset.range (n + 1)) v k) u = u := by
  rw [aux_decl_338 h, Lagrange.eval_basis_self (fun a _ b _ e => by simpa [aux_sym_6589] using e) (Finset.mem_range_succ_iff.2 l), one_smul]
theorem aux_decl_456 {P : Fin n → V →L[ℂ] V} (i : ∀ j, P j * P j = P j) (c : ∀ j k, Commute (P j) (P k)) {F : V →L[ℂ] V} (h : ∀ u, (∀ j, P j u = u ∨ P j u = 0) → F u = 0) : F = 0 := by
  have a : ∀ (s : Finset (Fin n)) u, (∀ j ∉ s, P j u = u ∨ P j u = 0) → F u = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun u q => h u fun j => q j (by simp)
    | insert a s _ ih =>
      intro u q
      have e : ∀ j, P j (P a u) = P a (P j u) := fun j => DFunLike.congr_fun (c j a) u
      have f : P a (P a u) = P a u := DFunLike.congr_fun (i a) u
      rw [← add_sub_cancel (P a u) u, map_add, ih, ih, add_zero] <;> intro j m <;> rcases eq_or_ne j a with rfl | t
      · simp [f]
      · rcases q j (by simp [m, t]) with w | w <;> simp [e, w]
      · simp [f]
      · rcases q j (by simp [m, t]) with w | w <;> simp [e, w]
  exact ContinuousLinearMap.ext fun u => a Finset.univ u (by simp)
theorem aux_sym_1814 (aux_sym_6589 : ∀ j, v j = n - 2 * j) {c d : Fin n → V →L[ℂ] V} (cc : ∀ j k, aux_sym_10665 (c j) (c k)) (aux_sym_4684 : ∀ j k, aux_sym_10665 (d j) (d k)) (cd : ∀ j k, j ≠ k → aux_sym_10665 (c j) (d k)) (one : ∀ j, c j * d j + d j * c j = 1)
    {T : V →L[ℂ] V} (hT : ∀ u, T u = (n : ℂ) • u - (2 : ℂ) • ∑ j, c j (d j u)) :
    aeval T (Lagrange.nodal (Finset.range (n + 1)) v) = 0 ∧ ∀ u, aeval T (Lagrange.basis (Finset.range (n + 1)) v 0) u = u ↔ ∀ j, d j u = 0 := by
  classical
  have e : ∀ j, d j * (c j * d j) = d j := fun j => by rw [← mul_assoc, eq_sub_of_add_eq' (one j), sub_mul, one_mul, mul_assoc, (aux_sym_4684 j j).aux_sym_273, mul_zero, sub_zero]
  have k := fun F => aux_decl_456 (F := F) (P := fun j => c j * d j) (fun j => by rw [mul_assoc, e]) fun j k => (eq_or_ne j k).elim (fun e => e ▸ .refl _) fun t =>
    ((cc j k).aux_sym_1126 (cd k j t.symm).symm).mul_right ((cd j k t).aux_sym_1126 (aux_sym_4684 j k))
  have g : ∀ u, (∀ j, c j (d j u) = u ∨ c j (d j u) = 0) → ∃ m ≤ n, T u = v m • u ∧ (m = 0 → ∀ j, d j u = 0) := fun u q =>
    ⟨(Finset.univ.filter fun j => c j (d j u) ≠ 0).card, (Finset.card_filter_le _ _).trans (by simp), by
      rw [hT, ← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun j m => (q j).resolve_right (Finset.mem_filter.1 m).2, Finset.sum_const, aux_sym_6589, sub_smul, mul_smul,
        Nat.cast_smul_eq_nsmul ℂ (Finset.card _)], fun z j => (DFunLike.congr_fun (e j) u).symm.trans (by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, not_not.1 (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 z) (Finset.mem_univ j)), map_zero])⟩
  refine ⟨k _ fun u q => ?_, fun u => ⟨fun h j => ?_, fun h => aux_sym_35 aux_sym_6589 n.zero_le (by simp [hT, h, aux_sym_6589])⟩⟩
  · obtain ⟨m, l, a, -⟩ := g u q
    rw [aux_decl_338 a, Lagrange.eval_nodal_at_node (Finset.mem_range_succ_iff.2 l), zero_smul]
  rw [← h]
  refine DFunLike.congr_fun (k (d j * aeval T (Lagrange.basis (Finset.range (n + 1)) v 0)) fun u q => ?_) u
  obtain ⟨m, l, a, b⟩ := g u q
  rw [mul_apply_eq_comp, aux_decl_338 a, map_smul]
  rcases eq_or_ne 0 m with z | z
  · rw [b z.symm, smul_zero]
  · rw [Lagrange.eval_basis_of_ne z (Finset.mem_range_succ_iff.2 l), zero_smul]
theorem wt {T Y : V →L[ℂ] V} {c : ℂ} (h : T * Y - Y * T = c • Y) (u : V) : T (Y u) = Y (T u) + c • Y u := eq_add_of_sub_eq' (DFunLike.congr_fun h u)
theorem aux_decl_33 {Y : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} (h : ∀ k, Y (Pi.single k 1) = 0 ∧ Y (I • Pi.single k 1) = 0) : Y = 0 := ContinuousLinearMap.ext fun w => by
  have e : w = ∑ k, ((w k).re • (Pi.single k 1 : (Fin n → ℂ)) + (w k).im • I • (Pi.single k 1 : (Fin n → ℂ))) := funext fun j => by simp [Pi.single_apply, Finset.sum_add_distrib]
  rw [e]
  simp only [map_sum, map_add, map_smul, h, smul_zero, add_zero, Finset.sum_const_zero, zero_apply]
end AuxNs6370
theorem AuxNs6370.aux_eq_lem_4199 {n : ℕ} (Y : E n →L[ℝ] E n) (w : E n) : aux_sym_19 Y (I • w) = -I • aux_sym_19 Y w := by
  ext j
  simp [aux_sym_19, aux_sym_5531, smul_smul]
  linear_combination (2⁻¹ * Y (I • w) j) * I_mul_I
open AuxNs6370

theorem aux_lem_12305 : algHomComplexListDef → complexSumDef_33 → aux_decl_904 := by
  intro pl dl n V _ _ _ G
  obtain ⟨d1, d2, -, -, -, aux_sym_7310, h_step_52562, -, h_step_25864, h_step_39544, h_step_52523, aux_sym_8050, h_step_5417⟩ := dl n V G
  have ii : ∀ w w', aux_sym_10665 (G.aux_sym_1850 w) (G.aux_sym_1850 w') ∧ aux_sym_10665 (G.aux_sym_795 w) (G.aux_sym_1850 w') ∧ aux_sym_10665 (G.aux_sym_795 w) (G.aux_sym_795 w') := fun w w' =>
    have p := fun X => aux_sym_10665.aux_sym_1193 (G.ii w' X) (G.ii (I • w') X) (1 / 2) I
    ⟨(aux_sym_10665.aux_sym_1193 (p w).2.symm (p _).2.symm _ _).2, (aux_sym_10665.aux_sym_1193 (p w).2.symm (p _).2.symm _ _).1, (aux_sym_10665.aux_sym_1193 (p w).1.symm (p _).1.symm _ _).1⟩
  have aux_sym_1895 : ∀ j w, G.a j * G.aux_sym_1850 w + G.aux_sym_1850 w * G.a j = w j • 1 := fun j w => (d1 _ w).1.trans (congrArg (· • 1) (by
    show 1 / 2 * (w j - I * (I * w j)) = w j
    linear_combination (-1 / 2 * w j) * I_mul_I))
  have aux_sym_1749 : ∀ j k, G.b j * G.b' k + G.b' k * G.b j = (Pi.single k 1 : E n) j • 1 := fun j k => (d1 _ _).2.1.trans (congrArg (· • 1) (by
    by_cases e : j = k <;> simp [aux_sym_4629, aux_sym_9322, e]
    norm_num))
  have aux_sym_1303 : ∀ j k, aux_sym_10665 (G.a j) (G.b' k) := fun j k => (d1 _ _).2.1.trans (by
    by_cases e : j = k <;> simp [aux_sym_9322, e])
  have a1 : ∀ j, G.a' j * G.a j + G.a j * G.a' j = 1 := fun j => (add_comm _ _).trans ((aux_sym_1895 j _).trans (by simp))
  have t2 : ∀ u, (G.N + G.h) u = (n : ℂ) • u - (2 : ℂ) • ∑ j, G.a' j (G.a j u) := fun u => by
    simp [AuxNs3443.N, AuxNs3443.h, eq_sub_of_add_eq' (a1 _), Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul, two_smul]
    abel
  obtain ⟨g1, aux_sym_8244⟩ := aux_sym_1814 (v := aux_sym_118 n) (fun _ => rfl) (c := G.b) (d := G.b') (T := G.N - G.h) (fun _ _ => G.aux_sym_2758 _ _) (fun _ _ => (ii _ _).2.2) (fun j k t => (aux_sym_1749 j k).trans (by simp [t]))
    (fun j => (aux_sym_1749 j j).trans (by simp)) fun u => by
      simp [AuxNs3443.N, AuxNs3443.h, Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul, two_smul]
      abel
  obtain ⟨g2, aux_sym_10718⟩ := aux_sym_1814 (v := aux_sym_118 n) (fun _ => rfl) (c := G.a') (d := G.a) (fun _ _ => (ii _ _).1) (fun _ _ => G.aux_sym_2758 _ _) (fun j k t => aux_sym_10665.symm ((aux_sym_1895 k _).trans (by simp [t.symm]))) a1 t2
  have aux_sym_626 : G.q G.top G.top = 1 := G.aux_sym_2998
  have aux_sym_4651 : ∀ w j, G.a j (G.aux_sym_1850 w G.top) = w j • G.top := fun w j => by simpa [(h_step_52523 j).1] using DFunLike.congr_fun (aux_sym_1895 j w) G.top
  refine ⟨g1, g2, aux_sym_8244, aux_sym_10718, fun u h p => ?_, fun w j => ⟨aux_sym_4651 w j, ((ii _ w).2.1.AuxNs283 _).trans (by rw [show G.aux_sym_795 _ G.top = 0 from (h_step_52523 j).2, map_zero, neg_zero])⟩, fun Y => ?_, fun g w => ?_⟩
  · obtain ⟨-, -, -, aux_sym_2364, -, -, -, aux_sym_9482, -⟩ := (pl _ n _).2.2.1 g2
    have s : (G.N + G.h) (aux_sym_297 n 1 (G.N + G.h) u) = aux_sym_118 n 1 • aux_sym_297 n 1 (G.N + G.h) u := DFunLike.congr_fun (aux_sym_2364 1) u
    rw [p, t2, aux_sym_118, sub_smul, Nat.cast_one, mul_one, sub_right_inj, smul_right_inj two_ne_zero] at s
    rw [(d1 0 _).2.2.2, sum_apply]
    refine s.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    have w : aux_sym_7418 (G.N + G.h) (G.a j) 2 := by
      rw [aux_sym_7418, add_mul, mul_add, add_sub_add_comm, (h_step_52562 j).1, (h_step_52562 j).2.2.2.2.1, ← add_smul, one_add_one_eq_two]
    have f : G.a j (aux_sym_297 n 1 (G.N + G.h) u) = aux_sym_297 n 0 (G.N + G.h) (G.a j u) := DFunLike.congr_fun ((aux_sym_9482 _ w).2.1 0) u
    rw [p] at f
    obtain ⟨c, e⟩ := aux_sym_8050 (G.a j u) fun k => ⟨(aux_sym_10718 _).1 f.symm k, by rw [(aux_sym_1303 j k).symm.AuxNs283, h, map_zero, neg_zero]⟩
    simp [e, aux_sym_626]
  · have k : G.aux_sym_1211 Y G.top = ∑ j, G.e (aux_sym_9322 j ∘L aux_sym_19 Y) (G.a' j G.top) := sum_apply _ _ _
    have aux_sym_6602 : ∀ ξ, aux_sym_7418 G.h (G.e ξ) 1 := fun ξ => by
      rw [aux_sym_7418, aux_sym_7310, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_sub_sub_cancel_right, d2, one_smul, ContinuousLinearMap.comp_id]
    have h0 : G.h (G.aux_sym_1211 Y G.top) = 0 := by
      rw [k, map_sum]
      exact Finset.sum_eq_zero fun j _ => by simp [wt (aux_sym_6602 _), wt (h_step_52562 j).2.2.2.2.2.2.1, h_step_39544]
    have n1 : G.N (G.aux_sym_1211 Y G.top) = aux_sym_118 n 1 • G.aux_sym_1211 Y G.top := by rw [wt (h_step_5417 Y).1, h_step_25864, map_smul, ← add_smul, aux_sym_118, Nat.cast_one, mul_one, sub_eq_add_neg]
    refine and_assoc.1 ⟨?_, fun z => aux_decl_33 fun l => ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | n0
      · simp [k]
      · exact ⟨aux_sym_35 (v := aux_sym_118 n) (fun _ => rfl) n0 (by simp [h0, n1]), aux_sym_35 (v := aux_sym_118 n) (fun _ => rfl) n0 (by simp [h0, n1])⟩
    suffices e : aux_sym_19 Y (Pi.single l 1) = 0 from ⟨e, by rw [aux_eq_lem_4199, e, smul_zero]⟩
    ext j
    have e : G.e (aux_sym_9322 j ∘L aux_sym_19 Y) G.top = 0 := by
      have := congrArg (G.a j) (k.symm.trans z)
      simpa [aux_sym_10665.AuxNs283 (x := G.a j) (G.aux_sym_2758 _ _), AuxNs3443.a', aux_sym_4651, Pi.single_apply, apply_ite (G.e _)] using this
    have f := congrArg (G.q G.top) (DFunLike.congr_fun (d1 (aux_sym_9322 j ∘L aux_sym_19 Y) (Pi.single l 1)).2.1 G.top)
    rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, e, show G.aux_sym_795 _ G.top = 0 from (h_step_52523 l).2] at f
    simp only [map_zero, add_zero, smul_apply, one_apply_eq_self, map_smul, aux_sym_626, smul_eq_mul, mul_one, ContinuousLinearMap.comp_apply, aux_eq_lem_4199] at f
    replace f : 0 = 1 / 2 * (aux_sym_19 Y (Pi.single l 1) j + I * (-I * aux_sym_19 Y (Pi.single l 1) j)) := f
    show aux_sym_19 Y (Pi.single l 1) j = 0
    linear_combination -f + (1 / 2 * aux_sym_19 Y (Pi.single l 1) j) * I_mul_I
  have e : ∀ j k, G.a j (G.b k (G.aux_sym_1850 w G.top)) = -(w j • G.b k G.top) := fun j k => by rw [aux_sym_10665.AuxNs283 (x := G.a j) (y := G.b k) (G.aux_sym_2758 _ _), aux_sym_4651, map_smul]
  simp only [AuxNs3443.L, smul_apply, sum_apply, mul_apply_eq_comp, e, smul_neg, Finset.sum_neg_distrib, neg_smul,
    Finset.sum_smul, smul_smul, mul_comm (w _)]
  rw [Finset.sum_comm]
end aux_sym_7646.aux_sym_8701
