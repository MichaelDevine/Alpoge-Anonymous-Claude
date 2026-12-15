module

public import Proofs.CoreArithmetic.CoreArithmeticNs1648MulCoreArithmeticSumPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1648CoreArithmetic84Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1648
open TensorLiouvilleTellNs
open Flat (PolynomialRingsNs1990)
variable {A B M ι κ : Type} [Fintype M] [Fintype ι] [Fintype κ] (F : Flat) {s G R : ℝ}

theorem log_exp_card_le_lem_40 (a : CoreArithmeticNs3752) (v₀ : a.V) (c : a.X v₀ → M) [Nonempty M] (Y : M → CoreArithmeticNs3752) (hY : ∀ m, (Y
    m).T ≠ 0)
    (hR : 0 ≤ R) (hq : ∀ m v, dist ((Y m).y v) (a.y v₀) ≤ R) (hG : 0 < G) : (a.coreArithmeticDef_46 v₀ c Y).ex F
        G ≤
      (a.coreArithmeticDef_2944 v₀ fun x => (Y (c x)).IsMatrixDetNeZeroPred8 F).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card
          M) / G) := by
  classical
  have key := CoreArithmeticNs3752.log_exp_card_le_lem_6 F a {v₀}
    (Function.update (β := fun v => a.X v → M) (fun _ _ => Classical.arbitrary M) v₀ c)
    (fun _ _ u hu w hw => by rw [mem_singleton.1 hu, mem_singleton.1 hw]) (mem_singleton_self v₀) Y
        hY hG
  rw [Function.update_self] at key
  have hV : PolynomialRingsNs1990 (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y
      p.2) ≤
      Real.pi * R := by
    refine (convex_measure_le_lem_110 _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [convex_measure_eq_zero_lem_996, zero_add])
    rintro (⟨v, core_arithmetic_eq_lem_15176⟩ | ⟨m, v⟩)
    · simpa [mem_singleton.1 core_arithmetic_eq_lem_15176] using hR
    · exact hq m v
  have h0 := convex_measure_le_lem_3032 fun v : ({v₀} : Finset a.V) => a.y v
  have hl := Real.log_natCast_nonneg (Fintype.card M)
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hl) hG.le

open Classical in
def coreArithmeticDef_2274 (Y : M → CoreArithmeticNs3752) : TensorLiouvilleTellNs M where
  L := Σ m, (Y m).V
  X p := Option ((Y p.1).X p.2)
  T m := CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun m => (Y m).X) m (Y m).T
  d p := (Y p.1).y p.2
  wt p o := o.elim 0 ((Y p.1).wt p.2)
  polynomial_rings_lt_lem_158 := 0

def IsSumEqPred46 (Y : M → CoreArithmeticNs3752) (m : M) (y : ∀ v, (Y m).X v) : ∀ p, (coreArithmeticDef_2274 Y).X p :=
  fun p => IsCoreArithmeticEqPred10 (fun m => coreArithmeticDef_84 (Y m)) m y (some p)

theorem sum_eq_lem_150 (Y : M → CoreArithmeticNs3752) (m : M) (z) : (coreArithmeticDef_2274 Y).T m z = ∑ y, polynomial_rings_prop_of_mvpoly_poly_lem_412 (z = IsSumEqPred46 Y m y) * (Y m).T y :=
    by
  have key := sum_eq_lem_436 (fun m => coreArithmeticDef_84 (Y m)) (m, ()) fun | none => m | some p => z p
  refine ((ite_eq_left rfl).symm.trans key).trans (sum_congr rfl fun y _ => ?_)
  refine congrArg (polynomial_rings_prop_of_mvpoly_poly_lem_412 · * _) (propext ⟨fun h => funext fun p => congrFun h (some p), ?_⟩)
  rintro rfl
  funext o
  cases o <;> rfl

theorem core_arithmetic_eq_lem_9434 (Y : M → CoreArithmeticNs3752) (m : M) (y) : (Y m).polynomial_rings_lt_lem_158 + (coreArithmeticDef_2274 Y).witt_subspace_eq_lem_40 (IsSumEqPred46 Y m y) = (Y m).witt_subspace_eq_lem_40 y
    := by
  have h := Fintype.sum_option fun o => (core_arithmetic_eq_lem_17920 fun m => coreArithmeticDef_84 (Y m)).wt o (IsCoreArithmeticEqPred10 _ m y o)
  refine Eq.trans ?_ (sum_eq_lem_628 (a := fun m => coreArithmeticDef_84 (Y m)) y)
  exact (add_assoc ..).symm.trans (congrArg (· + (0 : ℝ)) h.symm)

theorem core_arithmetic_eq_lem_11602 (a : ι → TensorLiouvilleTellNs A) (g : ι → ℝ) (z) :
    (core_arithmetic_eq_lem_17920 fun i => (a i).up (g i)).witt_subspace_eq_lem_40 z = (core_arithmetic_eq_lem_17920 a).witt_subspace_eq_lem_40 z + g (z none) := by
  have h1 := Fintype.sum_option fun o => (core_arithmetic_eq_lem_17920 fun i => (a i).up (g i)).wt o (z o)
  have h2 := Fintype.sum_option fun o => (core_arithmetic_eq_lem_17920 a).wt o (z o)
  refine (add_zero _).trans (h1.trans (Eq.symm ?_))
  exact (congrArg (· + g (z none)) ((add_zero _).trans h2)).trans (add_right_comm ..)

variable (a : ι → TensorLiouvilleTellNs A) (c : ι → M) (Y : M → CoreArithmeticNs3752)

def val_iff_lem_392 : TensorLiouvilleTellNs (ι × A) := ((core_arithmetic_eq_lem_17920 fun i => (a i).up (Y (c i)).polynomial_rings_lt_lem_158).mul (coreArithmeticDef_2274 Y)).tensorLiouvilleDef_10 fun ω => (ω, c
    ω.1)

theorem core_arithmetic_eq_lem_1762 (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i) :
    (core_arithmetic_eq_lem_17920 fun i => coreArithmeticDef_1396 (a i) (Y (c i))).Loc (val_iff_lem_392 a c Y) := by
  refine core_arithmetic_prop_of_sum_lem_92 (e := val_iff_lem_392 a c Y)
    (fun i y => Sum.rec (IsCoreArithmeticEqPred10 a i fun l => y (.inl l)) (IsSumEqPred46 Y (c i) fun v => y (.inr v))) (fun ω
        x => ?_)
    (fun i y => ?_) (fun x => fun | none => x (.inl none) | some ⟨i, .inl l⟩ => x (.inl (some ⟨i,
        l⟩))
                                  | some ⟨i, .inr v⟩ => x (.inr ⟨c i, v⟩)) ?_
    fun i y => (core_arithmetic_iff_lem_484 _).2 ⟨rfl, ?_, ?_⟩
  · refine (congrArg₂ (· * ·) (sum_eq_lem_436 a ω fun l => x (.inl l)) (sum_eq_lem_150 Y (c ω.1) fun l => x (.inr
      l))).trans
      ((sum_eq_lem_2580 (X := (coreArithmeticDef_1396 (a ω.1) (Y (c ω.1))).X) _ _).symm.trans (sum_congr rfl fun y _ =>
          ?_))
    refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((prod_lt_lem_8 ..).symm.trans (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412
        (propext ?_))))
    refine ⟨fun h => funext ?_, by rintro rfl; exact ⟨rfl, rfl⟩⟩
    rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · refine Eq.ge ((core_arithmetic_eq_lem_25208 (core_arithmetic_eq_lem_17920 fun i => (a i).up (Y (c i)).polynomial_rings_lt_lem_158) (coreArithmeticDef_2274 Y) _).trans ?_)
    refine (congrArg (· + _) (core_arithmetic_eq_lem_11602 a (fun i => (Y (c i)).polynomial_rings_lt_lem_158) (IsCoreArithmeticEqPred10 a i fun l => y (.inl
        l)))).trans ?_
    exact (add_assoc ..).trans ((congrArg₂ (· + ·) (sum_eq_lem_628 _) (core_arithmetic_eq_lem_9434 ..)).trans (core_arithmetic_eq_lem_18566
        ..).symm)
  · rintro (_ | ⟨i, l | v⟩) x x' h
    exacts [h (.inl none) rfl, h (.inl (some ⟨i, l⟩)) rfl, h (.inr ⟨c i, v⟩) rfl]
  · rintro j (l | v) hj
    exacts [core_arithmetic_eq_lem_22044 _ hj l, core_arithmetic_eq_lem_22044 (a := fun m => coreArithmeticDef_84 (Y m)) _ (mt (hc i j v) hj) v]
  · rintro (l | v)
    exacts [core_arithmetic_eq_lem_18616 _ l, core_arithmetic_eq_lem_18616 (a := fun m => coreArithmeticDef_84 (Y m)) _ v]

variable [Fintype A] [Fintype B]

theorem core_arithmetic_prop_lem_3684 (t : TensorLiouvilleTellNs B) (k : B → ι × A → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t (val_iff_lem_392 a c Y) k).TensorLiouvilleNs146 ((core_arithmetic_eq_of_matrix_zmod_lem s t (core_arithmetic_eq_lem_17920 a) k).coreArithmeticDef_46 (.inr none) c Y) := by
  refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
        fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl
        fun α _ => ?_)))
    refine (mul_assoc ..).trans (congrArg _ ?_)
    by_cases h : z (.inr (.inl none)) = α.1
    · exact congrArg (fun i => _ * (coreArithmeticDef_2274 Y).T (c i) fun p => z (.inr (.inr p))) h
    · have h0 := core_arithmetic_eq_zero_lem_554 (a := a) (z := fun l => z (.inr (.inl l))) h
      exact (mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm
  · refine Eq.le ((core_arithmetic_eq_lem_524 ..).trans (Eq.symm ((CoreArithmeticNs974.sum_eq_lem_484 ..).trans
      ((congrArg (· + _) (core_arithmetic_eq_lem_524 ..)).trans ?_))))
    refine (add_assoc ..).trans (congrArg _ (Eq.symm ((core_arithmetic_eq_lem_25208 _ (coreArithmeticDef_2274 Y) _).trans ?_)))
    exact (congrArg (· + _) (core_arithmetic_eq_lem_11602 a (fun i => (Y (c i)).polynomial_rings_lt_lem_158) _)).trans
      ((add_assoc ..).trans (congrArg _ (congrArg _ (add_zero _))))

theorem log_exp_le_of_norm_lem [Nonempty M] (t : TensorLiouvilleTellNs B) (k : B → ι × A → ℚ) (hc : ∀ i j, (Y (c j)).V → c j
    = c i → j = i)
    (hY : ∀ m, (Y m).T ≠ 0) (hR : 0 ≤ R) (hq : ∀ m v, ‖(Y m).y v‖ ≤ R) (hG : 0 < G) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t (core_arithmetic_eq_lem_17920 fun i => coreArithmeticDef_1396 (a i) (Y (c i))) k).ex F G ≤
      (core_arithmetic_eq_of_matrix_zmod_lem s t (core_arithmetic_eq_lem_17920 fun i => (a i).up ((Y (c i)).IsMatrixDetNeZeroPred8 F)) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  have h_step_hyp_13994 : ((core_arithmetic_eq_of_matrix_zmod_lem s t (core_arithmetic_eq_lem_17920 a) k).coreArithmeticDef_2944 (.inr none) fun x => (Y (c x)).IsMatrixDetNeZeroPred8 F).TensorLiouvilleNs146
      (core_arithmetic_eq_of_matrix_zmod_lem s t (core_arithmetic_eq_lem_17920 fun i => (a i).up ((Y (c i)).IsMatrixDetNeZeroPred8 F)) k) := by
    refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun z => ?_) fun z _ =>
        ?_
    · rw [prod_const_one, one_mul]
      rfl
    · refine ((CoreArithmeticNs974.sum_eq_lem_1388 ..).trans ((congrArg (· + _) (core_arithmetic_eq_lem_524 ..)).trans
        ((add_assoc ..).trans ?_))).le
      exact Eq.symm ((core_arithmetic_eq_lem_524 ..).trans (congrArg _ (core_arithmetic_eq_lem_11602 a (fun i => (Y (c i)).IsMatrixDetNeZeroPred8 F) _)))
  have step := (core_arithmetic_prop_lem_3928 (s := s) (Loc.core_arithmetic_eq_lem_114 t) (core_arithmetic_eq_lem_1762 a c Y hc) k).IsAbsExistsPred156.trans (core_arithmetic_prop_lem_3684 a
      c Y t k)
  have sum_ne_zero_of_abs_lem := log_exp_card_le_lem_40 F (core_arithmetic_eq_of_matrix_zmod_lem s t (core_arithmetic_eq_lem_17920 a) k) (.inr none) c Y hY hR
    (fun m v => (dist_zero_right _).trans_le (hq m v)) hG
  exact ((step.combinatorics_graph_le_lem_722 F hG).trans sum_ne_zero_of_abs_lem).trans
    (mul_le_mul_of_nonneg_right (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F h_step_hyp_13994 hG) (Real.exp_pos _).le)

private def mvpoly_poly_eq_lem : CoreArithmeticNs3752 := { CoreArithmeticNs3752.tensor_liouville_prop_lem_2 Unit (Empty.elim : Empty → EuclideanPlaneR2) with T := fun _ => 1 }

private theorem core_arithmetic_eq_lem_9734 (e : TensorLiouvilleTellNs A) : e.TensorLiouvilleNs146 (coreArithmeticDef_1396 e mvpoly_poly_eq_lem) := by
  refine TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (Sum.elim id Empty.elim) (Sum.rec (fun _ => rfl) fun v => v.elim)
    (fun l => Or.inr ⟨.inl l, rfl⟩) (fun _ _ => 1) (Sum.rec (fun _ => id) fun v => v.elim) (fun ω z
        => ?_)
    fun ω z _ => ?_
  · rw [prod_const_one, one_mul]
    exact (mul_one _).symm
  · exact Eq.ge ((core_arithmetic_eq_lem_18566 ..).trans ((congrArg _ ((add_zero _).trans sum_const_zero)).trans
      (add_zero _)))

omit [Fintype A] in
private theorem core_arithmetic_eq_lem_5634 (e : TensorLiouvilleTellNs A) (c c' : ℝ) : (e.up c).up c' = e.up (c + c') :=
  congrArg (fun w => { e with polynomial_rings_lt_lem_158 := w }) (add_assoc ..)

theorem log_exp_le_of_matrix_norm_lem_2 {r r' : TensorLiouvilleTellNs A} {Y : CoreArithmeticNs3752} (h : r'.TensorLiouvilleNs146 (coreArithmeticDef_1396 r Y)) (hY : Y.T ≠ 0) (hR : 0
    ≤ R)
    (hq : ∀ v, ‖Y.y v‖ ≤ R) (hG : 0 < G) (w : ℝ) (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A) (m : Matrix
        (Option κ) ι ℚ) :
    (poly_exists_lem_16 s (fun o => o.elim (r'.up w) b) a m).ex F G ≤
      (poly_exists_lem_16 s (fun o => o.elim (r.up (w + Y.IsMatrixDetNeZeroPred8 F)) b) a m).ex F G * Real.exp (Real.pi * R *
          Real.log 2 / G) := by
  have h1 : mvpoly_poly_eq_lem.T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (), one_ne_zero⟩
  have h2 : mvpoly_poly_eq_lem.IsMatrixDetNeZeroPred8 F = 0 := CoreArithmeticNs974.core_arithmetic_ne_zero_lem_738 F ⟨Empty.elim⟩ h1
  have key := log_exp_le_of_norm_lem F (s := -s) (fun o : Option κ => o.elim (r.up w) b) Option.isSome
    (fun μ => cond μ mvpoly_poly_eq_lem Y) (core_arithmetic_eq_lem_17920 a) (fun α β => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β.2 = α.2) * m β.1 α.1)
    (by rintro (_ | i) (_ | j) v core_arithmetic_eq_lem_15176; exacts [rfl, v.elim, absurd core_arithmetic_eq_lem_15176 Bool.false_ne_true, v.elim])
    (by rintro (_ | _); exacts [hY, h1]) hR (by rintro (_ | _) v; exacts [hq v, v.elim]) hG
  rw [← core_arithmetic_eq_lem_21428, ← core_arithmetic_eq_lem_21428, Fintype.card_bool, Nat.cast_ofNat] at key
  rw [log_card_eq_of_matrix_lem, log_card_eq_of_matrix_lem, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem, mul_assoc]
  refine mul_le_mul_of_nonneg_left (((core_arithmetic_prop_lem_730 (core_arithmetic_eq_lem_24836 ?_) (TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _) _).combinatorics_graph_le_lem_722 F hG).trans
      (key.trans
    (mul_le_mul_of_nonneg_right ((core_arithmetic_prop_lem_730 (core_arithmetic_eq_lem_24836 ?_) (TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _) _).combinatorics_graph_le_lem_722 F hG) (Real.exp_pos
        _).le)))
    (Real.exp_pos _).le
  · rintro (_ | k)
    exacts [core_arithmetic_eq_lem_16680 r Y w ▸ h.up le_rfl, core_arithmetic_eq_lem_9734 _]
  · rintro (_ | k)
    · exact core_arithmetic_eq_lem_5634 r w _ ▸ TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _
    · simpa [TensorLiouvilleTellNs.up, h2] using TensorLiouvilleNs146.core_arithmetic_eq_lem_114 (b k)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1648
