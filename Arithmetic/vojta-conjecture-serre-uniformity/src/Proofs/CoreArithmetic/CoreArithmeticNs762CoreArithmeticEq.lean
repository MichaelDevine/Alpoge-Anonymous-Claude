module

public import Proofs.CoreArithmetic.CoreArithmeticNs3798Matrix316

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
open Flat (PolynomialRingsNs1990)

theorem core_arithmetic_eq_lem_15432 {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → EuclideanPlaneR2) (z : Fin 2 → M) :
    (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M y).T z = if z 0 = z 1 then 1 else 0 := by
  refine ite_congr (propext ⟨fun h => h 0 1, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl
  simp [Fin.forall_fin_two, h]

theorem core_arithmetic_eq_zero_lem_210 {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → EuclideanPlaneR2) (z) : (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M y).witt_subspace_eq_lem_40 z = 0 := by
  simp [CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs3752.tensor_liouville_prop_lem_2]

theorem core_arithmetic_eq_lem_25208 (a b : CoreArithmeticNs3752) (z) : (a.mul b).witt_subspace_eq_lem_40 z = a.witt_subspace_eq_lem_40 (fun v => z (.inl v)) + b.witt_subspace_eq_lem_40 fun v => z (.inr v) := by
  have : (a.mul b).witt_subspace_eq_lem_40 z = (∑ v, a.wt v (z (.inl v)) + ∑ v, b.wt v (z (.inr v))) + (a.polynomial_rings_lt_lem_158 + b.polynomial_rings_lt_lem_158) :=
    congrArg (· + (a.polynomial_rings_lt_lem_158 + b.polynomial_rings_lt_lem_158)) (Fintype.sum_sum_type _)
  rw [this]
  simp only [CoreArithmeticNs3752.witt_subspace_eq_lem_40]
  ring

theorem log_exp_card_eq_lem_10 (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : EuclideanPlaneR2) :
    (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  classical
  have h0 : (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M ![p, q]).T ≠ 0 := fun h => by
    have := (core_arithmetic_eq_lem_15432 _ fun _ => Classical.arbitrary M).symm.trans (congrFun h _)
    exact one_ne_zero ((ite_eq_left rfl).symm.trans this)
  rw [CoreArithmeticNs3752.ex, ite_eq_right h0, CoreArithmeticNs3752.log_card_eq_lem_20, convex_measure_eq_lem_4960]

namespace CoreArithmeticNs3798
variable {H : CoreArithmeticNs2198} {K K' : Type} [Fintype K] [Fintype K'] (F : Flat) {h s G : ℝ}

open Classical in
@[reducible] def card_eq_lem_300 (J : Type) [Fintype J] (X : CoreArithmeticNs3798 H K) : CoreArithmeticNs3798 H K where
  O := J × X.O
  Z := J × X.Z
  T a b k x := if a.1 = b.1 then X.T a.2 b.2 k x else 0
  w a := X.w a.2

section card_eq_lem_300
variable {J J' : Type} [Fintype J] [Fintype J'] (X : CoreArithmeticNs3798 H K)

omit [Fintype K] in
theorem core_arithmetic_eq_of_inj_lem_20 (e : J → J') (he : Function.Injective e) : (card_eq_lem_300 J X).TensorRestricts (card_eq_lem_300 J' X) := by
  classical
  exact .core_arithmetic_prop_lem_984 (Prod.map e id) (Prod.map e id)
    (fun _ _ => funext₂ fun _ _ => ite_congr (propext he.eq_iff.symm) (fun _ => rfl) fun _ => rfl) fun _ => le_rfl

omit [Fintype K] in
theorem abs_lt_lem_26 : (card_eq_lem_300 (Option J) X).TensorRestricts (X ⊞ card_eq_lem_300 J X) := by
  classical
  refine .core_arithmetic_prop_lem_984 (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) ?_ ?_
  · rintro ⟨_ | j, a⟩ ⟨_ | j', b⟩ <;> funext k x
    exacts [by simp, by simp, by simp, ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl]
  · rintro ⟨_ | j, a⟩ <;> exact le_rfl

omit [Fintype K] in
theorem abs_le_lem_1324 : (X ⊞ card_eq_lem_300 J X).TensorRestricts (card_eq_lem_300 (Option J) X) := by
  classical
  refine .core_arithmetic_prop_lem_984 (Sum.elim (Prod.mk none) (Prod.map some id)) (Sum.elim (Prod.mk none) (Prod.map some id)) ?_ ?_
  · rintro (a | ⟨j, a⟩) (b | ⟨j', b⟩) <;> funext k x
    exacts [by simp, by simp, by simp, (ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl).symm]
  · rintro (a | ⟨j, a⟩) <;> exact le_rfl

theorem log_exp_card_eq_lem [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (card_eq_lem_300 J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b : CoreArithmeticNs3752 := (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 J ![0, !₂[0, h]]).mul (X.coreArithmeticDef_2640 h s)
  let r : (∀ v, ((card_eq_lem_300 J X).coreArithmeticDef_2640 h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec ![(x .o).1, (x .z).1] (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 (x .o).2 (x .z).2 (x .t) fun l => x (.coreArithmeticDef_2274 l))
  have key : ((card_eq_lem_300 J X).coreArithmeticDef_2640 h s).TensorLiouvilleNs146 b ∧ b.TensorLiouvilleNs146 ((card_eq_lem_300 J X).coreArithmeticDef_2640 h s) := by
    refine tensor_liouville_prop_of_inj_lem r ?_ (fun x x' e => ?_) (fun x => ?_) (fun x _ => ?_) fun x _ => ?_
    · rintro (i | _ | _ | _ | l) x₁ x₂ e
      · fin_cases i
        exacts [congrArg Prod.fst (e .o rfl), congrArg Prod.fst (e .z rfl)]
      exacts [congrArg Prod.snd (e .o rfl), congrArg Prod.snd (e .z rfl), e .t rfl, e (.coreArithmeticDef_2274 l) rfl]
    · funext v
      rcases v with _ | _ | _ | l
      exacts [Prod.ext (congrFun e (.inl (0 : Fin 2))) (congrFun e (.inr .o)),
        Prod.ext (congrFun e (.inl (1 : Fin 2))) (congrFun e (.inr .z)), congrFun e (.inr .t),
        congrFun e (.inr (.coreArithmeticDef_2274 l))]
    · refine Eq.trans ?_ (congrArg (· * _) (core_arithmetic_eq_lem_15432 _ _).symm)
      exact (ite_congr rfl (fun _ => (one_mul _).symm) fun _ => (zero_mul _).symm).trans (ite_mul _ _ _ _).symm
    · refine ⟨CoreArithmeticNs2748.IsCoreArithmeticEqPred18 (x (.inl (0 : Fin 2)), x (.inr .o)) (x (.inl (1 : Fin 2)), x (.inr .z)) (x (.inr .t))
        fun l => x (.inr (.coreArithmeticDef_2274 l)), funext ?_⟩
      rintro (i | _ | _ | _ | l)
      · fin_cases i <;> rfl
      all_goals rfl
    · obtain ⟨a, c, k, x, rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x
      rw [sum_eq_lem_758, core_arithmetic_eq_lem_25208]
      exact ((congrArg₂ (· + ·) (core_arithmetic_eq_zero_lem_210 _ _) (sum_eq_lem_758 X h s a.2 c.2 k x)).trans (zero_add _)).symm
  refine (le_antisymm (key.1.combinatorics_graph_le_lem_722 F hG) (key.2.combinatorics_graph_le_lem_722 F hG)).trans ?_
  rw [CoreArithmeticNs3752.exp_eq_zero_lem_6, log_exp_card_eq_lem_10, norm_exists_lem_60 hh]
end card_eq_lem_300

theorem log_exp_card_le_lem_18 [Nonempty K] (P : CoreArithmeticNs3798 H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.matrixDef_316 K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b : CoreArithmeticNs3752 := (P.coreArithmeticDef_2640 h h).mul (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.matrixDef_316 K).coreArithmeticDef_2640 h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 (x .o) (x .z).1.1 (x .z).1.2 fun l => x (.coreArithmeticDef_2274 l)) ![(x .z).2, x .t]
  have key : ((P.matrixDef_316 K).coreArithmeticDef_2640 h s).TensorLiouvilleNs146 b := by
    refine tensor_liouville_prop_lem_224 r ?_ (fun x => ?_) fun x _ => ?_
    · rintro ((_ | _ | _ | l) | i) x₁ x₂ e
      exacts [e .o rfl, congrArg (·.1.1) (e .z rfl), congrArg (·.1.2) (e .z rfl), e (.coreArithmeticDef_2274 l) rfl,
        by fin_cases i; exacts [congrArg Prod.snd (e .z rfl), e .t rfl]]
    · refine Eq.trans ?_ (congrArg (_ * ·) (core_arithmetic_eq_lem_15432 _ _).symm)
      exact (ite_congr rfl (fun _ => (mul_one _).symm) fun _ => (mul_zero _).symm).trans (mul_ite _ _ _ _).symm
    · obtain ⟨a, c, k, x, rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x
      rw [sum_eq_lem_758, core_arithmetic_eq_lem_25208]
      exact ((congrArg₂ (· + ·) (sum_eq_lem_758 P h h a c.1.1 c.1.2 x) (core_arithmetic_eq_zero_lem_210 _ _)).trans (add_zero _)).ge
  refine (key.combinatorics_graph_le_lem_722 F hG).trans_eq ?_
  rw [CoreArithmeticNs3752.exp_eq_zero_lem_6, log_exp_card_eq_lem_10, euclid_sqrt_eq_zero_lem hs]

open Classical in
@[reducible] def coreArithmeticDef_8 (H : CoreArithmeticNs2198) (K : Type) [Fintype K] : CoreArithmeticNs3798 H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem log_exp_card_le_lem_30 [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (coreArithmeticDef_8 H K).ex F h s G := by
  classical
  have key : (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 K ![0, !₂[0, s]]).TensorLiouvilleNs146 ((coreArithmeticDef_8 H K).coreArithmeticDef_2640 h s) := by
    refine tensor_liouville_prop_lem_224 (fun x : Fin 2 → K => CoreArithmeticNs2748.IsCoreArithmeticEqPred18 (x 0) () (x 1) H.blank) ?_ (fun x => ?_) fun x _ => ?_
    · rintro (_ | _ | _ | l) x₁ x₂ e
      exacts [e (0 : Fin 2) rfl, rfl, e (1 : Fin 2) rfl, rfl]
    · exact (core_arithmetic_eq_lem_15432 _ _).trans (ite_congr (propext (and_iff_left rfl).symm) (fun _ => rfl) fun _ => rfl)
    · exact (core_arithmetic_eq_zero_lem_210 _ _).trans_le (core_arithmetic_eq_lem_12874 (coreArithmeticDef_8 H K) h s _ _ _).ge
  refine le_of_eq_of_le ?_ (key.combinatorics_graph_le_lem_722 F hG)
  rw [log_exp_card_eq_lem_10, norm_exists_lem_60 hs]

open Classical in
@[reducible] def IsConvexMeasureExistsPred2 (H : CoreArithmeticNs2198) (k₀ : K) (g : ℝ) : CoreArithmeticNs3798 H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem exp_eq_lem_34 (k₀ : K) (g : ℝ) (hG : 0 < G) : (IsConvexMeasureExistsPred2 H k₀ g).ex F h s G = Real.exp (g / G) := by
  classical
  let b : CoreArithmeticNs3752 := (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 (V := Empty) Unit Empty.elim).up g
  have hb : ∀ x, b.T x = 1 := fun x => by simp [b, CoreArithmeticNs3752.up, CoreArithmeticNs3752.tensor_liouville_prop_lem_2]
  have hx : ((IsConvexMeasureExistsPred2 H k₀ g).coreArithmeticDef_2640 h s).T (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 () () k₀ H.blank) = 1 := ite_eq_left ⟨rfl, rfl⟩
  have key : b.TensorLiouvilleNs146 ((IsConvexMeasureExistsPred2 H k₀ g).coreArithmeticDef_2640 h s) ∧ ((IsConvexMeasureExistsPred2 H k₀ g).coreArithmeticDef_2640 h s).TensorLiouvilleNs146 b := by
    refine tensor_liouville_prop_of_inj_lem (fun _ => CoreArithmeticNs2748.IsCoreArithmeticEqPred18 () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext fun e : Empty => e.elim) (fun x => (hb x).trans hx.symm) (fun x h0 => ?_) fun x _ => ?_
    · obtain ⟨a, c, k, x, rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x
      obtain ⟨rfl, rfl⟩ : k = k₀ ∧ x = H.blank := (ite_ne_right_iff.1 h0).1
      exact ⟨fun e : Empty => e.elim, rfl⟩
    · rw [core_arithmetic_eq_lem_12874]
      simp [b, CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs3752.up, CoreArithmeticNs3752.tensor_liouville_prop_lem_2]
  have h0 : b.T ≠ 0 := fun e => one_ne_zero ((hb fun e : Empty => e.elim).symm.trans (congrFun e _))
  refine (le_antisymm (key.2.combinatorics_graph_le_lem_722 F hG) (key.1.combinatorics_graph_le_lem_722 F hG)).trans ?_
  rw [CoreArithmeticNs3752.ex, ite_eq_right h0, CoreArithmeticNs3752.exp_eq_lem_26, CoreArithmeticNs3752.log_card_eq_lem_20]
  simp

theorem core_arithmetic_le_lem_1508 (P : CoreArithmeticNs3798 H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (tensor_liouville_prop_lem_224 (a := P.coreArithmeticDef_2640 h s) (b := P.coreArithmeticDef_2640 h' s) id ?_ (fun _ => rfl) fun _ _ => le_rfl).combinatorics_graph_le_lem_722 F hG
  rintro (_ | _ | _ | l) x₁ x₂ e
  exacts [e .o rfl, Subsingleton.elim (α := P.Z) _ _, e .t rfl, e (.coreArithmeticDef_2274 l) rfl]

end CoreArithmeticNs3798
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
