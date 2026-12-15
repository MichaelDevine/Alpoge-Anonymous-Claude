module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphNs60Part2
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiLenTensorLiouvilleEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs558ExpLe170Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1520MatrixEq2176Part2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace TensorLiouvilleTellNs
section
theorem norm_le_lem_1004 (e : TensorLiouvilleTellNs A) : 0 ≤ e.sum_mem_of_ideal_lem_10 := Real.iSup_nonneg fun _ => norm_nonneg _
theorem norm_le_lem_1134 (e : TensorLiouvilleTellNs A) (l) : ‖e.d l‖ ≤ e.sum_mem_of_ideal_lem_10 := le_ciSup (f := fun l => ‖e.d l‖)
    (Finite.bddAbove_range _) l
theorem abs_eq_lem_838 (e : TensorLiouvilleTellNs A) (e' : TensorLiouvilleTellNs B) : (e.mul e').sum_mem_of_ideal_lem_10 = max e.sum_mem_of_ideal_lem_10 e'.sum_mem_of_ideal_lem_10 := le_antisymm
    (Real.iSup_le (Sum.forall.2 ⟨fun l => (norm_le_lem_1134 e l).trans (le_max_left _ _),
    fun l => (norm_le_lem_1134 e' l).trans (le_max_right _ _)⟩) ((norm_le_lem_1004 e).trans (le_max_left _ _)))
    (max_le (Real.iSup_le (fun l => norm_le_lem_1134 (e.mul e') (.inl l)) (norm_le_lem_1004 _))
      (Real.iSup_le (fun l => norm_le_lem_1134 (e.mul e') (.inr l)) (norm_le_lem_1004 _)))
theorem sum_le_lem_396 {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, TensorLiouvilleTellNs (A p)) : (coreArithmeticDef_34 e).sum_mem_of_ideal_lem_10 ≤ ∑ p, (e
    p).sum_mem_of_ideal_lem_10 := by
  have h0 : ∀ p, 0 ≤ (e p).sum_mem_of_ideal_lem_10 := fun p => Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => ?_) (sum_nonneg fun p _ => h0 p)
  have h1 : ‖(e l.1).d l.2‖ ≤ (e l.1).sum_mem_of_ideal_lem_10 := le_ciSup (f := fun l' => ‖(e l.1).d l'‖)
      (Finite.bddAbove_range _) l.2
  exact h1.trans (single_le_sum (f := fun p => (e p).sum_mem_of_ideal_lem_10) (fun p _ => h0 p) (mem_univ l.1))
theorem tensor_liouville_eq_lem_278 (e : TensorLiouvilleTellNs A) {t : ℝ} (ht : 0 ≤ t) : (e.tensorLiouvilleDef_6 t).sum_mem_of_ideal_lem_10 = t * e.sum_mem_of_ideal_lem_10 := by
  simp only [sum_mem_of_ideal_lem_10, tensorLiouvilleDef_6, norm_smul, Real.norm_of_nonneg ht]
  exact (Real.mul_iSup_of_nonneg ht _).symm
theorem euclid_norm_eq_lem_6 (e : TensorLiouvilleTellNs A) : e.matrix_lt_lem.sum_mem_of_ideal_lem_10 = e.sum_mem_of_ideal_lem_10 := by simp [sum_mem_of_ideal_lem_10, matrix_lt_lem, coreArithmeticDef_1164,
    EuclideanSpace.norm_eq]
omit [Fintype A] in
private theorem tensor_liouville_eq_lem_374 (e : TensorLiouvilleTellNs A) : e.CoreArithmeticNs14 e := fun l => .inr ⟨l, rfl⟩
omit [Fintype A] in
private theorem tensor_liouville_eq_lem_706 (e : TensorLiouvilleTellNs A) : e.Loc e :=
  Loc.core_arithmetic_prop_lem_3004 id (fun l' _ _ hx => hx l' rfl) (fun _ => 1) (core_arithmetic_mem_lem_828 1) (fun _ _ => (one_mul
      _).symm)
    fun _ _ _ => le_rfl
omit [Fintype A] [Fintype B] in
private theorem tensor_liouville_prop_lem_12 {e e' : TensorLiouvilleTellNs A} {f f' : TensorLiouvilleTellNs B} (h : e.CoreArithmeticNs14 e') (h' : f.CoreArithmeticNs14 f') :
    (e.mul f).CoreArithmeticNs14 (e'.mul f') :=
  Sum.forall.2 ⟨fun l => (h l).imp_right fun ⟨l', h⟩ => ⟨.inl l', h⟩,
    fun l => (h' l).imp_right fun ⟨l', h⟩ => ⟨.inr l', h⟩⟩
omit [Fintype A] [Fintype B] in
private theorem core_arithmetic_eq_of_nat_deg_lem_12 {e e' : TensorLiouvilleTellNs A} {f f' : TensorLiouvilleTellNs B} (h : e.Loc e') (h' : f.Loc f') :
    (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h; obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l)) * K' (fun l => x (.inr l))
      (fun l => x' (.inr l)),
    core_arithmetic_mem_lem_196 (core_arithmetic_mem_lem_1260 hK id _ _ (fun v _ _ hx => hx (.inl v) rfl) (fun v _ _ hx => hx (.inl v)
        rfl))
      (core_arithmetic_mem_lem_1260 hK' id _ _ (fun v _ _ hx => hx (.inr v) rfl) (fun v _ _ hx => hx (.inr v) rfl)),
    fun ω x => ?_, fun ω x x' h0 h1 => ?_⟩
  · exact (congrArg₂ (· * ·) (hT ω.1 _) (hT' ω.2 _)).trans ((sum_eq_lem_2580 (X := (e'.mul f').X)
      (fun y => K _ y * e'.T ω.1 y) fun y => K' _ y * f'.T ω.2 y).symm.trans
        (sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _))
  · rw [core_arithmetic_eq_lem_25208, core_arithmetic_eq_lem_25208]
    exact add_le_add (hw ω.1 _ _ (left_ne_zero_of_mul h0) (left_ne_zero_of_mul h1))
      (hw' ω.2 _ _ (right_ne_zero_of_mul h0) (right_ne_zero_of_mul h1))
omit [Fintype A] in
theorem TensorLiouvilleNs146.core_arithmetic_eq_lem_114 (e : TensorLiouvilleTellNs A) : e.TensorLiouvilleNs146 e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem TensorLiouvilleNs146.trans {e e' e'' : TensorLiouvilleTellNs A} (h : e.TensorLiouvilleNs146 e') (h' : e'.TensorLiouvilleNs146 e'') : e.TensorLiouvilleNs146 e'' :=
    Relation.ReflTransGen.trans h h'
theorem TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem {e e' : TensorLiouvilleTellNs A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.witt_subspace_eq_lem_40 z ≤ e'.witt_subspace_eq_lem_40 fun l => r l (z (h l))) : e.TensorLiouvilleNs146 e' := by
  refine .single (core_arithmetic_iff_lem_448.2 ⟨hn, Loc.core_arithmetic_prop_lem_3004 (fun x l => r l (x (h l))) ?_ (fun x => ∏ l, f l (x
      l)) ?_ hT hw⟩)
  · intro l' x₁ x₂ hx; rw [hx (h l') (hd l').symm]
  · exact prod_mem_lem_132 _ fun l _ => CoreArithmeticClosureNs2.convex_measure_mem_lem_12 (z := e.d l) fun x₁ x₂ _ _ h1 _ => by rw [h1 l rfl]
theorem TensorLiouvilleNs146.tensorLiouvilleDef_10 {e e' : TensorLiouvilleTellNs A} (h : e.TensorLiouvilleNs146 e') (f : B → A) : (e.tensorLiouvilleDef_10 f).TensorLiouvilleNs146 (e'.tensorLiouvilleDef_10 f) :=
    h.lift (·.tensorLiouvilleDef_10 f) fun _ _ ho ⟨K, hK, hT, hw⟩ => ⟨ho, K, hK, fun ω => hT (f ω), fun ω => hw (f
    ω)⟩
theorem TensorLiouvilleNs146.up {e e' : TensorLiouvilleTellNs A} (h : e.TensorLiouvilleNs146 e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).TensorLiouvilleNs146 (e'.up c') :=
    (h.lift (·.up c) fun _ _ ho ⟨K, hK, hT, hw⟩ => ⟨ho, K, hK, hT, fun ω x x' h1 h2 => by
    simpa [core_arithmetic_eq_lem_6570] using hw ω x x' h1 h2⟩).trans (.single (core_arithmetic_iff_lem_448.2 ⟨tensor_liouville_eq_lem_374 _, Loc.core_arithmetic_prop_lem_3004 id
      (fun l' _ _ hx => hx l' rfl) (fun _ => 1) (core_arithmetic_mem_lem_828 1) (fun _ _ => (one_mul _).symm)
      fun _ x _ => by
        exact (core_arithmetic_eq_lem_6570 e' c x).trans_le ((by linarith : e'.witt_subspace_eq_lem_40 x + c ≤ e'.witt_subspace_eq_lem_40 x + c').trans_eq
            (core_arithmetic_eq_lem_6570 e' c' x).symm)⟩))
theorem TensorLiouvilleNs146.mul {e e' : TensorLiouvilleTellNs A} {f f' : TensorLiouvilleTellNs B} (h : e.TensorLiouvilleNs146 e') (h' : f.TensorLiouvilleNs146 f') : (e.mul f).TensorLiouvilleNs146
    (e'.mul f') := (h.lift (·.mul f) fun _ _ ho hl => ⟨tensor_liouville_prop_lem_12 ho (tensor_liouville_eq_lem_374 f), core_arithmetic_eq_of_nat_deg_lem_12 hl
    (tensor_liouville_eq_lem_706 f)⟩).trans
    (h'.lift (e'.mul ·) fun _ _ ho hl => ⟨tensor_liouville_prop_lem_12 (tensor_liouville_eq_lem_374 e') ho, core_arithmetic_eq_of_nat_deg_lem_12 (tensor_liouville_eq_lem_706 e') hl⟩)
theorem TensorLiouvilleNs146.matrix_lt_lem {e e' : TensorLiouvilleTellNs A} (h : e.TensorLiouvilleNs146 e') : e.matrix_lt_lem.TensorLiouvilleNs146 e'.matrix_lt_lem := h.lift (·.matrix_lt_lem) fun _ _ ho
    ⟨K, hK, hT, hw⟩ => ⟨fun l => (ho l).imp
    (fun h => (congrArg coreArithmeticDef_1164 h).trans core_arithmetic_eq_zero_lem_468) fun ⟨l', h⟩ => ⟨l', congrArg coreArithmeticDef_1164 h⟩, K,
      core_arithmetic_mem_lem_1260 hK coreArithmeticDef_1164 id id (fun v _ _ hx => hx v rfl) (fun v _ _ hx => hx v rfl), hT, hw⟩
theorem TensorLiouvilleNs146.tensorLiouvilleDef_6 {e e' : TensorLiouvilleTellNs A} (h : e.TensorLiouvilleNs146 e') {t : ℝ} (ht : 0 ≤ t) : (e.tensorLiouvilleDef_6 t).TensorLiouvilleNs146 (e'.tensorLiouvilleDef_6 t)
    := h.lift (·.tensorLiouvilleDef_6 t) fun e₁ e₂ ho ⟨K, hK, hT, hw⟩ => ⟨fun l => (ho l).imp
    (fun h => (congrArg (t • ·) h).trans (smul_zero t)) fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, K,
      core_arithmetic_mem_lem_1260 hK (t • ·) id id (fun v _ _ hx => hx v rfl) (fun v _ _ hx => hx v rfl), hT,
        fun ω x x' h1 h2 => (sum_le_lem_102 e₁ t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h1
            h2) ht).trans_eq
          (sum_le_lem_102 e₂ t x').symm)⟩

private theorem tensor_liouville_prop_lem_120 (e : TensorLiouvilleTellNs A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.witt_subspace_eq_lem_40 x = 0) (φ : (∀ l,
    e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = polynomial_rings_prop_of_mvpoly_poly_lem_412 (φ x = ω)) : e.WittSubspaceSystemNs := by
  refine ⟨.single (core_arithmetic_iff_lem_448.2 ⟨fun l => .inl (hd l), Loc.core_arithmetic_prop_lem_3004 (fun x _ => φ x) (fun _ x₁ x₂ hx
      => ?_)
    (fun _ => 1) (core_arithmetic_mem_lem_828 1) (fun ω x => by rw [hT, one_mul]; rfl) fun _ x _ => by rw [hw]; simp
        [witt_subspace_eq_lem_40, polynomialRingsDef_20]⟩),
    .single (core_arithmetic_iff_lem_448.2 ⟨fun _ => .inl rfl, Loc.core_arithmetic_prop_lem_3004 (fun z => φ.symm (z ())) (fun l' z₁ z₂ hz
        => ?_)
      (fun _ => 1) (core_arithmetic_mem_lem_828 1) (fun ω z => by rw [hT, one_mul]; erw [φ.apply_symm_apply]; rfl)
        fun _ z _ => by rw [hw]; simp [witt_subspace_eq_lem_40, polynomialRingsDef_20]⟩)⟩
  · rw [funext fun l => hx l (by simp [hd, polynomialRingsDef_20])]
  · rw [hz () (by simp [hd, polynomialRingsDef_20])]

theorem abs_lt_lem_376 : ((polynomialRingsDef_20 A).mul (polynomialRingsDef_20 B)).WittSubspaceSystemNs := tensor_liouville_prop_lem_120 _ (Sum.forall.2 ⟨fun _ =>
    rfl, fun _ => rfl⟩)
    (fun _ => by simp only [witt_subspace_eq_lem_40]; rw [sum_eq_zero fun l _ => by cases l <;> rfl]; simp [mul, polynomialRingsDef_20])
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) (fun _ => p.2),
      fun x => funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩), fun _ => rfl⟩ fun ω x => by
    show _ = polynomial_rings_prop_of_mvpoly_poly_lem_412 ((x (.inl ()), x (.inr ())) = ω)
    simp only [mul, polynomialRingsDef_20, polynomial_rings_prop_of_mvpoly_poly_lem_412, Prod.ext_iff]; split_ifs <;> simp_all [Prod.ext_iff]
theorem tensor_liouville_eq_lem_774 {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (coreArithmeticDef_34 fun p => polynomialRingsDef_20 (A p)).WittSubspaceSystemNs := tensor_liouville_prop_lem_120 _ (fun _ => rfl) (fun _ => by simp [witt_subspace_eq_lem_40, coreArithmeticDef_34,
             polynomialRingsDef_20])
    ⟨fun x p => x ⟨p, ()⟩, fun a l => a l.1, fun _ => rfl, fun _ => rfl⟩
    fun ω x => by
      show _ = polynomial_rings_prop_of_mvpoly_poly_lem_412 ((fun p => x ⟨p, ()⟩) = ω); simp only [coreArithmeticDef_34, polynomialRingsDef_20, polynomial_rings_prop_of_mvpoly_poly_lem_412, prod_boole]
      congr 1; exact propext ⟨fun h => funext fun i => h i (mem_univ i), fun h i _ => congrFun h i⟩
theorem tensor_liouville_eq_lem_932 : (polynomialRingsDef_20 A).matrix_lt_lem.WittSubspaceSystemNs := tensor_liouville_prop_lem_120 _ (fun _ => core_arithmetic_eq_zero_lem_468) (fun _ => by
    simp [witt_subspace_eq_lem_40, matrix_lt_lem, polynomialRingsDef_20]) (Equiv.funUnique Unit A)
    fun _ _ => rfl
theorem tensor_liouville_eq_lem_936 (t : ℝ) : ((polynomialRingsDef_20 A).tensorLiouvilleDef_6 t).WittSubspaceSystemNs := tensor_liouville_prop_lem_120 _ (fun _ => smul_zero t)
    (fun _ => by simp [witt_subspace_eq_lem_40, tensorLiouvilleDef_6, polynomialRingsDef_20])
    (Equiv.funUnique Unit A) fun _ _ => rfl
end
end TensorLiouvilleTellNs

theorem matrix_eq_lem_876 {s : ℝ} {t t' u u' : TensorLiouvilleTellNs A} (h : t.TensorLiouvilleNs146 t') (h' : u.TensorLiouvilleNs146 u') : (mvpoly_poly_eq_lem_28 s t u).TensorLiouvilleNs146
    (mvpoly_poly_eq_lem_28 s t' u') := (core_arithmetic_prop_lem_730 h h' _).up _
theorem tensor_liouville_prop_of_matrix_lem_8 {s : ℝ} {b b' : κ → TensorLiouvilleTellNs A} {a a' : ι → TensorLiouvilleTellNs A} (h : ∀ k, (b k).TensorLiouvilleNs146 (b' k))
    (h' : ∀ i, (a i).TensorLiouvilleNs146 (a' i)) (m : Matrix κ ι ℚ) : (poly_exists_lem_16 s b a m).TensorLiouvilleNs146 (poly_exists_lem_16 s b' a' m) :=
        (core_arithmetic_prop_lem_730 (TensorLiouvilleTellNs.core_arithmetic_eq_lem_24836 h) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_24836 h') _).up _
theorem tensor_liouville_eq_of_matrix_lem_24 (e : B ≃ A) (s G : ℝ) (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A) (m : Matrix κ ι ℚ) :
    (poly_exists_lem_16 s (fun k => (b k).tensorLiouvilleDef_10 e) (fun i => (a i).tensorLiouvilleDef_10 e) m).ex F G = (poly_exists_lem_16 s b a m).ex F G
        := by
  unfold poly_exists_lem_16
  rw [Fintype.card_congr e]
  congr 2
  refine core_arithmetic_eq_of_sum_lem_50 s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) (Prod.map id e) (Prod.map id e) fun f =>
    Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
      Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  simp only [Prod.map, id]
  congr 2
  exact propext e.injective.eq_iff.symm
theorem tensor_liouville_eq_lem_484 (s G : ℝ) (t u : TensorLiouvilleTellNs A) :
    (poly_exists_lem_16 s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (mvpoly_poly_eq_lem_28 s t u).ex F G := by
  convert CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F G (matrix_eq_lem_1634 (s := s) (fun _ : Unit => t) (fun _ : Unit => u)
      () () 1)
    (matrix_norm_sum_le_lem_6 (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()) using 3
  ext ⟨⟩ ⟨⟩; simp
theorem tensor_liouville_eq_lem_458 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → EuclideanPlaneR2 := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hU (z : Unit ⊕ Unit → A) : (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 :=
    if_congr ⟨fun h => h _ _, fun h => by rintro (_ | _) (_ | _) <;> simp [h]⟩ rfl rfl
  have hL (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) *
      (if c' = α then 1 else 0) = if c = c' then 1 else 0 := by simp [eq_comm]
  have hV : Flat.PolynomialRingsNs1990 y = s := by
    rw [convex_measure_le_lem_560 y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), convex_measure_eq_lem_4960]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  have h0 : (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 A y).T ≠ 0 := fun h => by
    have := (hU fun _ => Classical.arbitrary A).symm.trans (congrFun h _); simp at this
    exact one_ne_zero this
  rw [mvpoly_poly_eq_lem_28, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F G (b := CoreArithmeticNs3752.tensor_liouville_prop_lem_2 A y), CoreArithmeticNs3752.exp_eq_zero_lem_12 F G h0, CoreArithmeticNs3752.log_card_eq_lem_20,
      hV,
    ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  all_goals
    refine .tensor_liouville_prop_of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id)
      (fun z => ?_) fun z _ => by rw [core_arithmetic_eq_lem_524]; simp [TensorLiouvilleTellNs.witt_subspace_eq_lem_40, TensorLiouvilleTellNs.polynomialRingsDef_20, CoreArithmeticNs3752.tensor_liouville_prop_lem_2, CoreArithmeticNs3752.witt_subspace_eq_lem_40]
  · rw [prod_const_one, one_mul]; exact Eq.symm ((hU _).trans (hL _ _).symm)
  · rw [prod_const_one, one_mul]; exact (hU _).trans (hL _ _).symm
theorem tensor_liouville_eq_of_matrix_lem_44 (hF : F.WittSubspaceNs908) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs
    A)
    (m : Matrix κ ι ℚ) : (poly_exists_lem_16 (t * s) (fun k => (b k).tensorLiouvilleDef_6 t) (fun i => (a i).tensorLiouvilleDef_6 t) m).ex F
        (t * G) =
      (poly_exists_lem_16 s b a m).ex F G := by
  rw [← CoreArithmeticNs3752.combinatorics_graph_eq_zero_lem_56 F hF (poly_exists_lem_16 s b a m) ht]
  congr 1
  have e : (!₂[0, t * s] : EuclideanPlaneR2) = t • !₂[0, s] := by ext i; fin_cases i <;> simp
  have key {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (poly_exists_lem_16 s b a m).core_arithmetic_mem_lem_676 y w c = (poly_exists_lem_16 s b a m).core_arithmetic_mem_lem_676 y' w' c' := by subst hy hw hc; rfl
  refine key (funext ?_) (funext ?_) ?_
  · rintro ((_ | l) | (_ | l))
    · show (0 : EuclideanPlaneR2) + !₂[0, t * s] = t • ((0 : EuclideanPlaneR2) + !₂[0, s]); rw [e, smul_add, smul_zero]
    · show t • _ + !₂[0, t * s] = t • (_ + !₂[0, s]); rw [e, smul_add]; rfl
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l)) <;> first | rfl | exact funext fun o => o.rec (mul_zero t).symm fun
      _ => rfl
  · show 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem matrix_eq_lem_358 (a : ι → TensorLiouvilleTellNs A) : (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).matrix_lt_lem = TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 fun i => (a i).matrix_lt_lem := by
  simp only [TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920, TensorLiouvilleTellNs.matrix_lt_lem]; congr 1; funext o; cases o <;> simp [TensorLiouvilleTellNs.core_arithmetic_eq_zero_lem_468]
theorem tensor_liouville_eq_of_matrix_lem_12 {F F' : Flat} (h : CombinatoricsGraphNs60 F F') (s G : ℝ) (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A)
    (m : Matrix κ ι ℚ) : (poly_exists_lem_16 s b a m).ex F' G =
      (poly_exists_lem_16 s (fun i => (a i).matrix_lt_lem) (fun k => (b k).matrix_lt_lem) m.transpose).ex F G := by
  unfold poly_exists_lem_16
  rw [CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_184 h, core_arithmetic_eq_lem_15686, matrix_eq_lem_358, matrix_eq_lem_358, core_arithmetic_eq_lem_21428, neg_neg]
  congr 3; funext α β; congr 1; exact propext eq_comm
theorem sum_le_of_matrix_lem_16 {s R G : ℝ} (hs : 0 ≤ s) (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).sum_mem_of_ideal_lem_10 ≤ R) (ha : ∀ i, (a i).sum_mem_of_ideal_lem_10 ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 <
        G) :
    (poly_exists_lem_16 s b a m).ex F G ≤ ∑ k, ∑ i, (mvpoly_poly_eq_lem_28 s (b k) (a i)).ex F G := sum_le_of_matrix_norm_lem_6 F b a hs
        m hR (fun k l => (TensorLiouvilleTellNs.norm_le_lem_1134 _ l).trans (hb k))
    (fun i l => (TensorLiouvilleTellNs.norm_le_lem_1134 _ l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem tensor_liouville_prop_lem_150 (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)) (t : R → ∀
    σ, TensorLiouvilleTellNs (𝒜 σ))
    (hu : CombinatoricsGraphNs74 (𝒰 : Filter S) u) (ht : CombinatoricsGraphNs74 (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (mvpoly_poly_eq_lem_28 s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : PolynomialRingsNs2058 C R, TensorLiouvilleNs54 F 𝒰 s u t r ∧ r.HasHasseSchmidtDerivationKernel := by
  refine CoreArithmeticNs558.core_arithmetic_prop_of_matrix_lem_104 hs hu ht
    (fun b a m => (tendstoDef_26 𝒰 fun σ => (CoreArithmeticNs558.log_exp_le_of_norm_lem_12 s u t b a m σ).ex F s).toNNReal) fun b a m =>
        ?_
  obtain ⟨B, hB⟩ := CoreArithmeticNs558.abs_eventually_of_matrix_lem hs hu ht hb b a m
  have h := tendsto_eq_lem_214 𝒰 hB
  unfold CoreArithmeticNs558.MatrixLinearNs2860
  rwa [Real.coe_toNNReal _ (ge_of_tendsto h (Eventually.of_forall fun σ => CoreArithmeticNs3752.exp_ne_zero_lem_4 F s _))]

theorem TensorLiouvilleNs54.mvpoly_poly_eq_lem {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {r :
    PolynomialRingsNs2058 C R}
    (h : TensorLiouvilleNs54 F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (mvpoly_poly_eq_lem_28 s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.mvpoly_poly_eq_lem ⟨k, 0⟩ ⟨c, 0⟩)) := by
  have h0 : ∀ {A} (e : TensorLiouvilleTellNs A), e.up 0 = e := fun e => by cases e; simp [TensorLiouvilleTellNs.up]
  have := h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1
  simp only [mul_zero, neg_zero, h0, tensor_liouville_eq_lem_484] at this
  exact this

theorem TensorLiouvilleNs54.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {t t' : R → ∀
    σ, TensorLiouvilleTellNs (𝒜 σ)}
    {r : PolynomialRingsNs2058 C R} (h : TensorLiouvilleNs54 F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : TensorLiouvilleNs54 F 𝒰 s u' t' r := by
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with
      σ h1 h2
  exact CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F s (tensor_liouville_prop_of_matrix_lem_8 (fun k => (h2 k).1.up le_rfl) (fun i => (h1 i).1.up le_rfl)
      m)
    (tensor_liouville_prop_of_matrix_lem_8 (fun k => (h2 k).2.up le_rfl) (fun i => (h1 i).2.up le_rfl) m)

def Tag.IsTensorLiouvilleEqPred8 {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f
    h.1, h.2⟩⟩

theorem TensorLiouvilleNs54.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {r :
    PolynomialRingsNs2058 C R}
    (h : TensorLiouvilleNs54 F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    TensorLiouvilleNs54 F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.IsTensorLiouvilleEqPred8 f) (Tag.IsTensorLiouvilleEqPred8 g)) := fun b a m => h (Tag.map g
        ∘ b) (Tag.map f ∘ a) m

theorem TensorLiouvilleNs54.matrix_lt_lem {F F' : Flat} (hm : CombinatoricsGraphNs60 F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜
    σ)}
    {t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {r : PolynomialRingsNs2058 C R} (h : TensorLiouvilleNs54 F 𝒰 s u t r) :
    TensorLiouvilleNs54 F' 𝒰 s (fun k σ => (t k σ).matrix_lt_lem) (fun c σ => (u c σ).matrix_lt_lem) r.matrix_lt_lem := by
  intro ι κ _ _ b a m
  rw [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642]
  refine (h (Tag.mvpoly_poly_eq_lem_14 ∘ a) (Tag.mvpoly_poly_eq_lem_14 ∘ b) m.transpose).congr fun σ => ?_
  rw [tensor_liouville_eq_of_matrix_lem_12 hm]
  simp [Tag.mvpoly_poly_eq_lem_14, CoreArithmeticNs1520.core_arithmetic_eq_lem_21816, TensorLiouvilleTellNs.tensor_liouville_eq_lem_16, mul_neg]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
