import Proofs.Matrix.MatrixDetLinearMapDefs3
import Proofs.Matrix.MatrixDetTraceLe16

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.aux_sym_9386
open aux_sym_6671 aux_sym_6671.aux_sym_4730.aux_sym_5800 Matrix Complex Metric Function
open aux_sym_6671.N (AuxNs120 complexDef_122)
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 aux_sym_5776)

def aux_sym_5566 {X : Type} (S : Set X) (b : X → ℝ) (h : ∀ z ∈ S, 2 ≤ b z) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | ∃ k : ℕ, ∀ z ∈ S, ‖f z‖ ≤ b z ^ k}
  mul_mem' := fun ⟨k, a⟩ ⟨l, c⟩ => ⟨k + l, fun z u => (norm_mul _ _).trans_le
    ((mul_le_mul (a z u) (c z u) (norm_nonneg _) ((norm_nonneg _).trans (a z u))).trans_eq (pow_add _ _ _).symm)⟩
  add_mem' := fun ⟨k, a⟩ ⟨l, c⟩ => ⟨k + l + 1, fun z u =>
    have p := one_le_two.trans (h z u)
    (norm_add_le _ _).trans ((add_le_add ((a z u).trans (pow_le_pow_right₀ p le_self_add)) ((c z u).trans
      (pow_le_pow_right₀ p le_add_self))).trans ((mul_two _).ge.trans ((mul_le_mul_of_nonneg_left (h z u)
        (pow_nonneg (zero_le_one.trans p) _)).trans_eq (pow_succ _ _).symm)))⟩
  algebraMap_mem' t := (pow_unbounded_of_one_lt ‖t‖ one_lt_two).imp fun k a z u => a.le.trans (pow_le_pow_left₀ zero_le_two (h z u) k)
theorem aux_sym_27 {a : ℕ} {Y : Type} [Zero Y] {m : V a → Y} (p : ∀ z ∈ aux_sym_2849 (3 / 4) a, ∀ j, m (z + Pi.single j 1) = m z) {z} (u : z ∈ aux_sym_2849 (3 / 4) a) :
    ∃ z' : V a, (∀ j, (z' j).im = (z j).im ∧ |(z' j).re| ≤ 1) ∧ m z' = m z := by
  have aux_sym_9551 : ∀ j, Periodic ((aux_sym_2849 (3 / 4) a).indicator m) (Pi.single j 1) := fun j z => by
    have e : z + Pi.single j 1 ∈ aux_sym_2849 (3 / 4) a ↔ z ∈ aux_sym_2849 (3 / 4) a := forall_congr' fun l => by
      rw [Pi.add_apply, Pi.single_apply]; split_ifs <;> simp
    by_cases h : z ∈ aux_sym_2849 (3 / 4) a
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.2 h), p z h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt e.1 h)]
  have aux_sym_8905 := Finset.sum_induction (s := Finset.univ) (fun j => (-round (z j).re) • (Pi.single j 1 : V a)) (Periodic _)
    (fun _ _ => Periodic.add_period) (periodic_with_period_zero _) (fun j _ => (aux_sym_9551 j).zsmul _) z
  rw [show z + _ = fun j => z j - round (z j).re from funext fun j => by simp [Finset.sum_apply, Pi.single_apply, sub_eq_add_neg],
    Set.indicator_of_mem u, Set.indicator_of_mem (show _ ∈ aux_sym_2849 (3 / 4) a from fun j => by simpa using u j)] at aux_sym_8905
  exact ⟨_, fun j => ⟨by simp, by simpa using (abs_sub_round (z j).re).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩, aux_sym_8905⟩

theorem aux_lem_440 (H : aux_sym_10496) : auxDef_10920 := by
  intro D M R R' a q y T N G G' S₀ S₁ aux_sym_3431 aux_sym_5201 b nil eT aux_sym_5355 fl
  have c0 : ∀ j, ad D.L ℂ (aux_sym_135 (aux_sym_8218 (N j))) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) := fun j =>
    (congrArg (ad D.L ℂ) (funext fun _ => ofReal_ratCast _)).trans (aux_sym_8411.aux_eq_lem_10227 D.L (Rat.castHom ℂ) (N j)).symm
  have aux_sym_2634 : ∀ u v w, ad D.L ℂ (aux_sym_4347 N u) * ad D.L ℂ (aux_sym_4347 N v) * ad D.L ℂ (aux_sym_4347 N w) = 0 := fun u v w => by
    simp only [aux_sym_4347, L.sum_eq_of_finset_lem_161, L.aux_sym_8511, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, c0, ← map_mul, (nil.2.2 _ _ _).2, map_zero,
      smul_zero, Finset.sum_const_zero]
  have aux_sym_7356 : ∀ j ζ, aux_sym_4347 N (Pi.single j ζ) = ζ • aux_sym_135 (aux_sym_8218 (N j)) := fun j ζ => by simp [aux_sym_4347, Pi.single_apply]
  have aux_sym_1252 : ∀ Z u, aux_sym_135 Z = aux_sym_4347 N u → ad D.L ℝ Z ^ 3 = 0 := fun Z u e => Matrix.map_injective ofReal_injective
    (show ofRealHom.mapMatrix _ = ofRealHom.mapMatrix _ by
      rw [map_zero, map_pow, pow_three', show ofRealHom.mapMatrix _ = _ from (L.complex_eq_lem_106 Z).symm, e, aux_sym_2634])
  obtain ⟨g, eg⟩ : ∃ g : V a → aux_sym_5046 D.n ℂ, ∀ u, D.e2 (aux_sym_4347 N u) = g u := ⟨_, fun _ => rfl⟩
  have ga : ∀ u v X, g u * (g v * X) = g (u + v) * X := fun u v X => by
    rw [← eg, ← eg, ← eg, ← mul_assoc, ← eq_of_complex_lem_167 ?_ (aux_sym_2634 _ _ _) (aux_sym_2634 _ _ _)]
    · simp only [aux_sym_4347, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    simp only [aux_sym_4347, L.sum_eq_of_finset_lem_161, L.aux_sym_8511, c0]
    exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map (sub_eq_zero.1 ((L.aux_eq_lem_5927 _ _).symm.trans
      ((congrArg _ (nil.2.2 i j i).1).trans L.aux_eq_zero_lem_1359))) _).smul_left _).smul_right _
  have aux_sym_6713 : g 0 = 1 := by rw [← eg, ← aux_sym_7247 (D := D)]; simp [aux_sym_4347]
  have aux_sym_1524 : ∀ u, AuxNs120 D (g u) := fun u => eg u ▸ (H.aux_sym_1524 D).1 _ ((pow_three' _).trans (aux_sym_2634 _ _ _))
  have aux_sym_6909 : ∀ 𝓡 : Subalgebra ℂ (V a → ℂ), (∀ j, (· j) ∈ 𝓡) → (∀ i k, (G · i k) ∈ 𝓡) → ∀ u, aux_sym_5904 𝓡 fun z => g u * (g (-z) * (G z * S₁)) :=
    fun 𝓡 h h' u => (aux_sym_5904.const _).mul (aux_sym_5904.mul (by simp only [← eg]; exact (aux_sym_9621.aux_decl_322 (aux_sym_9621.aux_sym_191 h) _).e2)
      fun i k => aux_sym_5776 (h' i) fun l => 𝓡.algebraMap_mem (S₁ l k))
  obtain ⟨m, m1, aux_sym_1112, aux_sym_9946⟩ : ∃ m : V a → aux_sym_5046 D.n ℂ, (∀ z ∈ aux_sym_2849 (3 / 4) a, ∀ j, m (z + Pi.single j 1) = m z) ∧ (∀ z ∈ aux_sym_2849 (3 / 4) a,
      (∀ u, aux_sym_5904 (subalgebraComplexAnalyticDef_2 z) fun z => g u * m z) ∧ m z * D.aux_sym_68 D.y₀ = m z ∧ aux_sym_5458 (g z * m z) (y z)) ∧ ∀ u, ∃ k : ℕ, ∀ z ∈ aux_sym_2849 (3 / 4) a,
        (∀ j, |(z j).re| ≤ 1) → ∀ i j, ‖(g u * m z) i j‖ ≤ Real.exp (1 + ∑ j, ((z j).im + 1)) ^ k := by
    refine ⟨fun z => g (-z) * (G z * S₁), fun z u j => ?_, fun z u => ⟨aux_sym_6909 _ (fun j => analyticAt_pi_iff.1 analyticAt_id j) fun i k =>
      (aux_sym_5355.aux_sym_5420 i k).1 z u, by rw [mul_assoc, Matrix.mul_assoc, (fl z u).1], ?_⟩, fun u => ?_⟩
    · beta_reduce
      rw [((aux_sym_5355.aux_sym_5201 z u).2 j).1, eT, ← one_smul ℂ (aux_sym_135 _), ← aux_sym_7356, eg, Matrix.mul_assoc, ga, neg_add, neg_add_cancel_right]
    · have hy := aux_sym_5201.2.1 (show z ∈ aux_sym_2849 1 a from fun j => lt_trans (by norm_num) (u j))
      choose c hc using fun j => ((fl z u).2.1 (D.aux_sym_68 (y z) *ᵥ Pi.single j 1)).1 (by rw [mulVec_mulVec, aux_sym_10665.P.aux_eq_lem_9013 hy])
      rw [ga, add_neg_cancel, aux_sym_6713, one_mul]
      exact ⟨hy, ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans (((fl z u).2.1 _).2 ⟨v, rfl⟩), of fun i j => c j i,
        Matrix.ext fun i j => (congrFun (hc j) i).trans (by simp)⟩
    have s0 : ∀ z ∈ aux_sym_2849 (3 / 4) a, ∀ j ∈ Finset.univ, 0 ≤ (z j).im + 1 := fun z u j _ => by linarith [u j]
    have s1 : ∀ z ∈ {z ∈ aux_sym_2849 (3 / 4) a | ∀ j, |(z j).re| ≤ 1}, 2 ≤ Real.exp (1 + ∑ j, ((z j).im + 1)) := fun z u =>
      le_trans (by linarith [Finset.sum_nonneg (s0 z u.1)]) (Real.add_one_le_exp _)
    choose k hk using aux_sym_6909 (aux_sym_5566 _ _ s1) (fun j => ⟨1, fun z u => (norm_le_abs_re_add_abs_im _).trans (le_trans (by
      have := Finset.single_le_sum (s0 z u.1) (Finset.mem_univ j)
      linarith [u.2 j, show |(z j).im| ≤ 1 + ∑ j, ((z j).im + 1) from abs_le.2 ⟨by linarith [u.1 j], by linarith⟩])
        ((Real.add_one_le_exp _).trans_eq (pow_one _).symm))⟩) (fun i l => ⟨R' + R', fun z u => (aux_sym_5355.aux_sym_8744 z u.1 u.2 i l).1.trans (by
      rw [pow_add, Real.exp_nat_mul]
      exact mul_le_mul (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (s1 z u) _))
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (le_add_of_nonneg_left zero_le_one)) _) (by positivity) (by positivity))⟩) u
    exact ⟨Finset.univ.sup (uncurry k), fun z v w i j => (hk i j z ⟨v, w⟩).trans (pow_le_pow_right₀ (one_le_two.trans (s1 z ⟨v, w⟩))
      (Finset.le_sup (f := uncurry k) (Finset.mem_univ (i, j))))⟩
  clear aux_sym_6909 fl aux_sym_5355 eT G G' S₀ S₁
  have up : ∀ z ∈ aux_sym_2849 (3 / 4) a, ∀ j, ∀ ζ ∈ aux_sym_4628, update z j ζ ∈ aux_sym_2849 (3 / 4) a := fun z u j ζ v =>
    (forall_update_iff z fun _ w => -(3 / 4) < w.im).2 ⟨v, fun l _ => u l⟩
  have st : ∀ (S : Finset (Fin a)) j, j ∉ S → (∀ z ∈ aux_sym_2849 (3 / 4) a, ∃ x, aux_sym_5458 (g (S.piecewise 0 z) * m z) x) → ∀ z ∈ aux_sym_2849 (3 / 4) a,
      AuxNs11 (aux_sym_8218 (N j)) ∧ ∃ β : ℂ → aux_sym_3583 D.n ℝ, Set.MapsTo β aux_sym_9057 D.X ∧ AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) aux_sym_9057 ∧
        ∀ ζ ∈ aux_sym_4628, aux_sym_5458 (g ((insert j S).piecewise 0 z) * m (update z j ζ)) (β (Periodic.qParam 1 ζ)) := fun S j n h z u => by
    obtain ⟨k, hk⟩ := aux_sym_9946 ((insert j S).piecewise 0 z)
    refine complex_mem_of_deriv_norm_lem H (aux_sym_1252 _ _ ((one_smul ℂ _).symm.trans (aux_sym_7356 j 1).symm)) (k := k)
      (C := Real.exp (2 + ∑ l ∈ Finset.univ \ {j}, ((z l).im + 1)) ^ k) (fun ζ v => ⟨fun i l => ?_, ?_,
        by rw [mul_assoc, (aux_sym_1112 _ (up z u j ζ v)).2.1], ?_⟩) fun ζ v i l => ?_
    · exact (AnalyticAt.differentiableAt ((aux_sym_1112 _ (up z u j ζ v)).1 _ i l)).comp ζ (hasDerivAt_update z j ζ).differentiableAt
    · rw [← m1 _ (up z u j ζ v) j, show update z j (ζ + 1) = update z j ζ + Pi.single j 1 from funext fun l => by
        by_cases c : l = j <;> simp [c]]
    · rw [← aux_sym_7356, eg, ga, show Pi.single j ζ + _ = S.piecewise 0 (update z j ζ) from funext fun l => by
        by_cases c : l = j <;> by_cases d : l ∈ S <;> simp [c, d, n]]
      exact h _ (up z u j ζ v)
    · have w := up z u j ζ (lt_trans (by norm_num) v)
      obtain ⟨z', e1, e2⟩ := aux_sym_27 m1 w
      rw [← e2, Real.exp_nat_mul, ← mul_pow, ← Real.exp_add]
      refine (hk z' (fun l => (w l).trans_eq (e1 l).1.symm) (fun l => (e1 l).2) i l).trans_eq (congrArg (Real.exp · ^ k) ?_)
      simp only [(e1 _).1, apply_update (fun _ (w : ℂ) => w.im + 1), Finset.sum_update_of_mem (Finset.mem_univ j)]
      ring
  have cs : ∀ S : Finset (Fin a), ∀ z ∈ aux_sym_2849 (3 / 4) a, ∃ x, aux_sym_5458 (g (S.piecewise 0 z) * m z) x := fun S => S.induction_on
    (fun z u => ⟨y z, by rw [Finset.piecewise_empty]; exact (aux_sym_1112 z u).2.2⟩) fun j S n h z u => (st S j n h z u).2.elim fun β w =>
      ⟨_, by simpa only [update_eq_self] using w.2.2 _ (u j)⟩
  have al := fun j => st _ j (Finset.notMem_erase j Finset.univ) (cs _)
  have c1 := cs Finset.univ
  have aux_sym_1889 : ∀ (j : Fin a) (z : V a), (insert j (Finset.univ.erase j)).piecewise (0 : V a) z = (0 : V a) := fun j z => funext fun l =>
    Finset.piecewise_eq_of_mem _ _ _ (Finset.subset_insert_iff.2 subset_rfl (Finset.mem_univ l))
  simp only [aux_sym_1889, Finset.piecewise_univ, aux_sym_6713, one_mul] at al c1
  choose! x hx using c1
  have h0 : ∀ z : V a, (∀ j, 0 ≤ (z j).im) → z ∈ aux_sym_2849 (3 / 4) a := fun z u j => lt_of_lt_of_le (by norm_num) (u j)
  refine ⟨fun j => (al j 0 (h0 0 fun _ => le_rfl)).1, fun z u => ?_⟩
  let s : V a := fun j => (z j).re
  have ch : ∀ S : Finset (Fin a), aux_sym_6671.H.Eqv D ((2 ^ R * 2 ^ R) ^ S.card) (x s) (x (S.piecewise z s)) := fun S => S.induction_on
    (by rw [Finset.piecewise_empty, Finset.card_empty, pow_zero]; exact aux_lem_4105) fun j S n h => by
      have p : ∀ l, 0 ≤ (S.piecewise z s l).im := fun l => S.piecewise_cases (p := fun w : ℂ => 0 ≤ w.im) z s (u l).2 le_rfl
      obtain ⟨β, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (al j _ (h0 _ p)).2
      have l : ball (0 : ℂ) 2 ⊆ aux_sym_9057 := ball_subset_ball (le_trans (by linarith [Real.two_le_pi]) (Real.add_one_le_exp _))
      have k : ∀ ζ : ℂ, 0 ≤ ζ.im → x (update (S.piecewise z s) j ζ) = β (Periodic.qParam 1 ζ) ∧ ‖Periodic.qParam 1 ζ - 0‖ ≤ 2 / 2 := fun ζ v =>
        have w : ζ ∈ aux_sym_4628 := lt_of_lt_of_le (by norm_num) v
        ⟨(aux_sym_5404 ζ w).eq H (hx _ (up _ (h0 _ p) j ζ w)), by simpa [Periodic.qParam] using (aux_sym_2672 (w := 0)).2 v⟩
      rw [Finset.card_insert_of_notMem n, pow_succ, Finset.piecewise_insert, (k _ (u j).2).1]
      refine aux_lem_5444 (by positivity) (by positivity) h ?_
      rw [← update_eq_self j (S.piecewise z s), (k _ (p j)).1]
      exact aux_sym_105 aux_sym_3431 two_pos (aux_sym_8407.mono_left l) (aux_sym_6691.mono l) (k _ (p j)).2 (k _ (u j).2).2
  have c2 := ch Finset.univ
  rw [Finset.piecewise_univ, Finset.card_univ, Fintype.card_fin] at c2
  have eZ : aux_sym_135 (∑ j, (z j).re • aux_sym_8218 (N j)) = aux_sym_4347 N s := funext fun i => by simp [aux_sym_4347, aux_sym_135, s, Finset.sum_apply]
  have t := fun w v => (hx w v).aux_sym_79 (aux_sym_1524 s) (eg s ▸ eZ ▸ aux_lem_29 H (aux_sym_1252 _ _ eZ) (hx w v).1)
  have aux_sym_10146 := aux_sym_10225 (L.exp_mem_lem_10 D (∑ j, (z j).re • aux_sym_8218 (N j))).1 c2
  have us := h0 s fun _ => le_rfl
  have aux_sym_10895 := h0 z fun j => (u j).2
  rw [(aux_sym_1112 s us).2.2.eq H (t s us)] at aux_sym_10146
  have ln : Set.MapsTo (fun ζ : ℂ => ζ • s) (ball (1 / 2) 1) (aux_sym_2849 1 a) := fun ζ v j => by
    have : |ζ.im| < 1 := by simpa using (abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 v)
    simpa [s] using neg_lt_of_abs_lt ((abs_mul ζ.im (z j).re).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) this (u j).1))
  have aux_sym_10046 := aux_sym_105 aux_sym_3431 (β := fun ζ => y (ζ • s)) (t := 0) (t' := 1) one_pos (aux_sym_5201.2.1.comp ln) (fun ζ v =>
    (aux_sym_5201.2.2.1 _ (ln v)).comp (f := fun ζ : ℂ => ζ • s) (analyticAt_id.smul analyticAt_const)) (by norm_num) (by norm_num)
  rw [zero_smul, one_smul] at aux_sym_10046
  have r : 4 ≤ R := le_trans (by norm_num) aux_sym_3431.aux_sym_10448.1
  have o : (1 : ℝ) ≤ 2 ^ R * 2 ^ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two)
  refine ⟨_, (t z aux_sym_10895).1, (aux_sym_2804 aux_sym_3431.aux_sym_10448.2 (by omega) (aux_sym_1112 0 (h0 0 fun _ => le_rfl)).2.2.1 (t z aux_sym_10895).1 b (one_le_mul_of_one_le_of_one_le o
    (one_le_pow₀ o)) (aux_lem_5444 (by positivity) (by positivity) aux_sym_10046 aux_sym_10146)).trans (le_trans (mul_le_mul_of_nonneg_right ((pow_succ' _ _).ge.trans
      (pow_le_pow_right₀ o (Nat.succ_le_succ nil.1))) (by positivity)) (by exact_mod_cast aux_sym_373 r)), (t z aux_sym_10895).to (eg _ ▸ aux_sym_1524 _) ?_⟩
  rw [eg, ga, show _ + s = z from funext fun j => (add_comm _ _).trans ((congrArg _ (mul_comm _ _)).trans (re_add_im (z j)))]
  exact (aux_sym_1112 z aux_sym_10895).2.2
end aux_sym_4729.AuxNs475.aux_sym_9386
