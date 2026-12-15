module

public import Proofs.CoreArithmetic.CoreArithmeticNs3798Matrix316Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
open Flat (PolynomialRingsNs1990)

theorem core_arithmetic_eq_lem_15432 {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → EuclideanPlaneR2) (z : Fin 2 → M) :
    (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M y).T z = if z 0 = z 1 then 1 else 0 := by
  simp only [CoreArithmeticNs3752.tensor_liouville_prop_lem_2, Fin.forall_fin_two]; by_cases h : z 0 = z 1 <;> simp [h, eq_comm]

theorem core_arithmetic_eq_zero_lem_210 {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → EuclideanPlaneR2) (z) :
    (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M y).witt_subspace_eq_lem_40 z = 0 := by
  simp [CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs3752.tensor_liouville_prop_lem_2]

theorem log_exp_card_eq_lem_10 (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : EuclideanPlaneR2) :
    (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have h1 : (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M ![p, q]).T (fun _ => m) = 1 := by simp [CoreArithmeticNs3752.tensor_liouville_prop_lem_2]
  rw [CoreArithmeticNs3752.exp_eq_zero_lem_12 F G fun h => by rw [h] at h1; exact zero_ne_one h1, CoreArithmeticNs3752.log_card_eq_lem_20, convex_measure_eq_lem_4960]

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
  refine TensorRestricts.core_arithmetic_prop_lem_984 (Prod.map e id) (Prod.map e id) (fun a b => funext fun k => funext fun x => ?_)
    fun _ => le_rfl
  by_cases h : a.1 = b.1 <;> simp [h, he.eq_iff]

omit [Fintype K] in
theorem abs_lt_lem_26 : (card_eq_lem_300 (Option J) X).TensorRestricts (X ⊞ card_eq_lem_300 J X) := by
  refine TensorRestricts.core_arithmetic_prop_lem_984 (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) (fun a b => ?_) fun ⟨j, _⟩ => ?_
  · obtain ⟨_ | i, a⟩ := a <;> obtain ⟨_ | j, b⟩ := b <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · cases j <;> exact le_rfl

omit [Fintype K] in
theorem abs_le_lem_1324 : (X ⊞ card_eq_lem_300 J X).TensorRestricts (card_eq_lem_300 (Option J) X) := by
  refine TensorRestricts.core_arithmetic_prop_lem_984 (Sum.elim (fun a => (none, a)) fun a => (some a.1, a.2))
    (Sum.elim (fun b => (none, b)) fun b => (some b.1, b.2)) (fun a b => ?_) fun a => ?_
  · rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩ <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · rcases a with a | a <;> exact le_rfl

theorem log_exp_card_eq_lem [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (card_eq_lem_300 J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b := (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 J ![(0 : EuclideanPlaneR2), !₂[0, h]]).mul (X.coreArithmeticDef_2640 h s)
  let r : (∀ v, ((card_eq_lem_300 J X).coreArithmeticDef_2640 h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl i => ![(x CoreArithmeticNs2748.o).1, (x CoreArithmeticNs2748.z).1] i | .inr .o => (x CoreArithmeticNs2748.o).2 | .inr .z => (x CoreArithmeticNs2748.z).2
    | .inr .t => x CoreArithmeticNs2748.t | .inr (.coreArithmeticDef_2274 l) => x (CoreArithmeticNs2748.coreArithmeticDef_2274 l)
  have key := tensor_liouville_prop_of_inj_lem (a := (card_eq_lem_300 J X).coreArithmeticDef_2640 h s) (b := b) r ?_ ?_ ?_ ?_ ?_
  · have hb : b.ex F G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
      rw [CoreArithmeticNs3752.exp_eq_zero_lem_6, log_exp_card_eq_lem_10, norm_exists_lem_60 hh]
    exact hb ▸ le_antisymm (key.1.combinatorics_graph_le_lem_722 F hG) (key.2.combinatorics_graph_le_lem_722 F hG)
  · rintro (i | (_ | _ | _ | l)) x₁ x₂ hx
    · fin_cases i <;> [exact congrArg (·.1) (hx CoreArithmeticNs2748.o rfl); exact congrArg (·.1) (hx CoreArithmeticNs2748.z rfl)]
    exacts [congrArg (·.2) (hx CoreArithmeticNs2748.o rfl), congrArg (·.2) (hx CoreArithmeticNs2748.z rfl), hx _ rfl, hx _ rfl]
  · intro x₁ x₂ hr; funext v; cases v
    exacts [Prod.ext (congrFun hr (.inl (0 : Fin 2))) (congrFun hr (.inr .o)),
      Prod.ext (congrFun hr (.inl (1 : Fin 2))) (congrFun hr (.inr .z)), congrFun hr (.inr .t),
      congrFun hr (.inr (.coreArithmeticDef_2274 _))]
  · intro x
    by_cases hx : (x CoreArithmeticNs2748.o).1 = (x CoreArithmeticNs2748.z).1 <;>
      simp [b, r, CoreArithmeticNs3752.mul, CoreArithmeticNs3752.tensor_liouville_prop_lem_2, Fin.forall_fin_two, hx, eq_comm]
  · intro x' _
    refine ⟨fun v => match v with
      | .o => (x' (.inl (0 : Fin 2)), x' (.inr .o)) | .z => (x' (.inl (1 : Fin 2)), x' (.inr .z))
      | .t => x' (.inr .t) | .coreArithmeticDef_2274 l => x' (.inr (.coreArithmeticDef_2274 l)), funext ?_⟩
    rintro (i | (_ | _ | _ | _)) <;> try fin_cases i
    all_goals rfl
  · intro x _
    simp only [CoreArithmeticNs3752.witt_subspace_eq_lem_40, b, CoreArithmeticNs3752.mul]; erw [Fintype.sum_sum_type]; simp [CoreArithmeticNs3752.tensor_liouville_prop_lem_2, r, CoreArithmeticNs2748.sum_eq]
end card_eq_lem_300

theorem log_exp_card_le_lem_18 [Nonempty K] (P : CoreArithmeticNs3798 H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.matrixDef_316 K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b := (P.coreArithmeticDef_2640 h h).mul (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.matrixDef_316 K).coreArithmeticDef_2640 h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl .o => x CoreArithmeticNs2748.o | .inl .z => (x CoreArithmeticNs2748.z).1.1 | .inl .t => (x CoreArithmeticNs2748.z).1.2
    | .inl (.coreArithmeticDef_2274 l) => x (CoreArithmeticNs2748.coreArithmeticDef_2274 l) | .inr i => ![(x CoreArithmeticNs2748.z).2, x CoreArithmeticNs2748.t] i
  have hb : b.ex F G = P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
    rw [CoreArithmeticNs3752.exp_eq_zero_lem_6, log_exp_card_eq_lem_10, euclid_sqrt_eq_zero_lem hs]
  refine hb ▸ (tensor_liouville_prop_lem_224 (a := (P.matrixDef_316 K).coreArithmeticDef_2640 h s) (b := b) r ?_ (fun x => ?_)
    fun x _ => ?_).combinatorics_graph_le_lem_722 F hG
  · rintro ((_ | _ | _ | l) | i) x₁ x₂ hx
    pick_goal 5
    · fin_cases i <;> [exact congrArg (·.2) (hx CoreArithmeticNs2748.z rfl); exact hx CoreArithmeticNs2748.t rfl]
    exacts [hx CoreArithmeticNs2748.o rfl, congrArg (·.1.1) (hx CoreArithmeticNs2748.z rfl), congrArg (·.1.2) (hx CoreArithmeticNs2748.z rfl),
      hx _ rfl]
  · by_cases hx : (x CoreArithmeticNs2748.z).2 = x CoreArithmeticNs2748.t <;>
      simp [b, r, CoreArithmeticNs3752.mul, CoreArithmeticNs3752.tensor_liouville_prop_lem_2, Fin.forall_fin_two, hx, eq_comm]
  · simp only [CoreArithmeticNs3752.witt_subspace_eq_lem_40, b, CoreArithmeticNs3752.mul]; erw [Fintype.sum_sum_type]; simp [CoreArithmeticNs3752.tensor_liouville_prop_lem_2, r, CoreArithmeticNs2748.sum_eq]

open Classical in
@[reducible] def coreArithmeticDef_8 (H : CoreArithmeticNs2198) (K : Type) [Fintype K] : CoreArithmeticNs3798 H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem log_exp_card_le_lem_30 [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (coreArithmeticDef_8 H K).ex F h s G := by
  classical
  have hT : ∀ x : Fin 2 → K, (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 K ![(0 : EuclideanPlaneR2), !₂[0, s]]).T x =
      (coreArithmeticDef_8 H K).T (x 0) () (x 1) H.blank := fun x => by
    rw [core_arithmetic_eq_lem_15432]; by_cases hx : x 0 = x 1 <;> simp [hx]
  have := (tensor_liouville_prop_lem_224 (a := CoreArithmeticNs3752.tensor_liouville_prop_lem_2 K ![(0 : EuclideanPlaneR2), !₂[0, s]]) (b := (coreArithmeticDef_8 H K).coreArithmeticDef_2640 h s)
    (fun (x : Fin 2 → K) => CoreArithmeticNs2748.IsCoreArithmeticEqPred18 (x 0) () (x 1) H.blank) ?_ hT fun x _ => ?_).combinatorics_graph_le_lem_722 F hG
  · rwa [log_exp_card_eq_lem_10, norm_exists_lem_60 hs] at this
  · rintro (_ | _ | _ | _) x₁ x₂ hx
    exacts [hx (0 : Fin 2) rfl, rfl, hx (1 : Fin 2) rfl, rfl]
  · rw [core_arithmetic_eq_zero_lem_210]; exact (core_arithmetic_eq_lem_12874 (K := K) (coreArithmeticDef_8 H K) h s _ _ _).ge

open Classical in
@[reducible] def IsConvexMeasureExistsPred2 (H : CoreArithmeticNs2198) (k₀ : K) (g : ℝ) : CoreArithmeticNs3798 H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem exp_eq_lem_34 (k₀ : K) (g : ℝ) (hG : 0 < G) : (IsConvexMeasureExistsPred2 H k₀ g).ex F h s G = Real.exp (g / G) := by
  let a := (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 (V := Empty) Unit Empty.elim).up g
  have h1 : (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 (V := Empty) Unit Empty.elim).T Empty.elim = 1 := by simp [CoreArithmeticNs3752.tensor_liouville_prop_lem_2]
  have ha : a.ex F G = Real.exp (g / G) := by
    rw [CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem_12 F G fun h => by rw [h] at h1; exact zero_ne_one h1, CoreArithmeticNs3752.log_card_eq_lem_20]
    simp
  have key : a.TensorLiouvilleNs146 ((IsConvexMeasureExistsPred2 H k₀ g).coreArithmeticDef_2640 h s) ∧ ((IsConvexMeasureExistsPred2 H k₀ g).coreArithmeticDef_2640 h s).TensorLiouvilleNs146 a := by
    refine tensor_liouville_prop_of_inj_lem (fun _ => CoreArithmeticNs2748.IsCoreArithmeticEqPred18 () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext (·.elim)) (fun x => by simp [a, CoreArithmeticNs3752.up, CoreArithmeticNs3752.tensor_liouville_prop_lem_2, CoreArithmeticNs2748.IsCoreArithmeticEqPred18])
      (fun x hx => ⟨Empty.elim, ?_⟩) fun x _ => ?_
    · obtain ⟨_, _, k, y, rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x
      have : k = k₀ ∧ y = H.blank := by by_contra coeff_ne_zero_of_val_lem; exact hx (by simp [CoreArithmeticNs2748.IsCoreArithmeticEqPred18, coeff_ne_zero_of_val_lem])
      rw [this.1, this.2]
    · rw [core_arithmetic_eq_lem_12874]; simp [a, CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs3752.up, CoreArithmeticNs3752.tensor_liouville_prop_lem_2]
  exact ha ▸ le_antisymm (key.2.combinatorics_graph_le_lem_722 F hG) (key.1.combinatorics_graph_le_lem_722 F hG)

theorem core_arithmetic_le_lem_1508 (P : CoreArithmeticNs3798 H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (tensor_liouville_prop_lem_224 (a := P.coreArithmeticDef_2640 h s) (b := P.coreArithmeticDef_2640 h' s) (fun x => x) ?_ (fun _ => rfl)
    fun _ _ => le_rfl).combinatorics_graph_le_lem_722 F hG
  rintro (_ | _ | _ | _) x₁ x₂ hx
  exacts [hx _ rfl, Subsingleton.elim _ _, hx _ rfl, hx _ rfl]

end CoreArithmeticNs3798
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
