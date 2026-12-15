module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphNs60
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiLenTensorLiouvilleEq
import Proofs.CoreArithmetic.CoreArithmeticNs558ExpLe170
import Proofs.CoreArithmetic.CoreArithmeticNs1520MatrixEq2176

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace TensorLiouvilleTellNs
section
set_option linter.unusedSectionVars false
theorem norm_le_lem_1004 (e : TensorLiouvilleTellNs A) : 0 ≤ e.sum_mem_of_ideal_lem_10 := Real.iSup_nonneg fun _ => norm_nonneg _
theorem norm_le_lem_1134 (e : TensorLiouvilleTellNs A) (l) : ‖e.d l‖ ≤ e.sum_mem_of_ideal_lem_10 :=
  le_ciSup (f := fun l => ‖e.d l‖) (Finite.bddAbove_range _) l
theorem abs_eq_lem_838 (e : TensorLiouvilleTellNs A) (e' : TensorLiouvilleTellNs B) : (e.mul e').sum_mem_of_ideal_lem_10 = max e.sum_mem_of_ideal_lem_10 e'.sum_mem_of_ideal_lem_10 := by
  refine le_antisymm (Real.iSup_le ?_ (le_max_of_le_left e.norm_le_lem_1004)) (max_le ?_ ?_)
  · rintro (l | l)
    exacts [le_max_of_le_left (e.norm_le_lem_1134 l), le_max_of_le_right (e'.norm_le_lem_1134 l)]
  · exact Real.iSup_le (fun l => (e.mul e').norm_le_lem_1134 (.inl l)) (norm_le_lem_1004 _)
  · exact Real.iSup_le (fun l => (e.mul e').norm_le_lem_1134 (.inr l)) (norm_le_lem_1004 _)
theorem sum_le_lem_396 {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, TensorLiouvilleTellNs (A p)) : (coreArithmeticDef_34 e).sum_mem_of_ideal_lem_10 ≤ ∑ p, (e p).sum_mem_of_ideal_lem_10 := by
  have h0 (p) : 0 ≤ (e p).sum_mem_of_ideal_lem_10 := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => le_trans ?_ (single_le_sum (fun p _ => h0 p) (mem_univ l.1)))
    (sum_nonneg fun p _ => h0 p)
  exact le_ciSup (f := fun l' => ‖(e l.1).d l'‖) (Finite.bddAbove_range _) l.2
theorem tensor_liouville_eq_lem_278 (e : TensorLiouvilleTellNs A) {t : ℝ} (ht : 0 ≤ t) : (e.tensorLiouvilleDef_6 t).sum_mem_of_ideal_lem_10 = t * e.sum_mem_of_ideal_lem_10 :=
  Eq.symm ((Real.mul_iSup_of_nonneg ht _).trans (iSup_congr fun l => (norm_smul_of_nonneg ht (e.d l)).symm))
theorem euclid_norm_eq_lem_6 (e : TensorLiouvilleTellNs A) : e.matrix_lt_lem.sum_mem_of_ideal_lem_10 = e.sum_mem_of_ideal_lem_10 :=
  iSup_congr fun l => show ‖coreArithmeticDef_1164 (e.d l)‖ = ‖e.d l‖ by simp [coreArithmeticDef_1164, EuclideanSpace.norm_eq]
omit [Fintype A] in
theorem TensorLiouvilleNs146.core_arithmetic_eq_lem_114 (e : TensorLiouvilleTellNs A) : e.TensorLiouvilleNs146 e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem TensorLiouvilleNs146.trans {e e' e'' : TensorLiouvilleTellNs A} (h : e.TensorLiouvilleNs146 e') (h' : e'.TensorLiouvilleNs146 e'') : e.TensorLiouvilleNs146 e'' := Relation.ReflTransGen.trans h h'
theorem TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem {e e' : TensorLiouvilleTellNs A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.witt_subspace_eq_lem_40 z ≤ e'.witt_subspace_eq_lem_40 fun l => r l (z (h l))) : e.TensorLiouvilleNs146 e' :=
  (Loc.core_arithmetic_prop_lem_3004 _ (fun l _ _ hx => congrArg (r l) (hx (h l) (hd l).symm)) _
    (prod_mem_lem_132 _ fun l _ => CoreArithmeticClosureNs2.convex_measure_mem_lem_12 (z := e.d l) fun _ _ _ _ hx _ => congrArg (f l) (hx l rfl)) hT hw).IsAbsExistsPred156 hn
theorem TensorLiouvilleNs146.tensorLiouvilleDef_10 {e e' : TensorLiouvilleTellNs A} (h : e.TensorLiouvilleNs146 e') (f : B → A) : (e.tensorLiouvilleDef_10 f).TensorLiouvilleNs146 (e'.tensorLiouvilleDef_10 f) :=
  h.lift (TensorLiouvilleTellNs.tensorLiouvilleDef_10 · f) fun _ _ ho hl => ⟨ho, hl.tensorLiouvilleDef_10 f⟩
theorem TensorLiouvilleNs146.up {e e' : TensorLiouvilleTellNs A} (h : e.TensorLiouvilleNs146 e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).TensorLiouvilleNs146 (e'.up c') :=
  (h.lift (TensorLiouvilleTellNs.up · c) fun _ _ ho hl => ⟨ho, hl.up le_rfl⟩).trans (((Loc.core_arithmetic_eq_lem_114 e').up hc).IsAbsExistsPred156 (CoreArithmeticNs14.core_arithmetic_eq_lem_114 e'))
theorem TensorLiouvilleNs146.mul {e e' : TensorLiouvilleTellNs A} {f f' : TensorLiouvilleTellNs B} (h : e.TensorLiouvilleNs146 e') (h' : f.TensorLiouvilleNs146 f') : (e.mul f).TensorLiouvilleNs146 (e'.mul f') :=
  (h.lift (TensorLiouvilleTellNs.mul · f) fun _ _ ho hl => ⟨ho.mul (CoreArithmeticNs14.core_arithmetic_eq_lem_114 f), hl.mul (Loc.core_arithmetic_eq_lem_114 f)⟩).trans
    (h'.lift e'.mul fun _ _ ho hl => ⟨(CoreArithmeticNs14.core_arithmetic_eq_lem_114 e').mul ho, (Loc.core_arithmetic_eq_lem_114 e').mul hl⟩)
theorem TensorLiouvilleNs146.matrix_lt_lem {e e' : TensorLiouvilleTellNs A} (h : e.TensorLiouvilleNs146 e') : e.matrix_lt_lem.TensorLiouvilleNs146 e'.matrix_lt_lem :=
  h.lift TensorLiouvilleTellNs.matrix_lt_lem fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg coreArithmeticDef_1164 h).trans core_arithmetic_eq_zero_lem_468)
    fun ⟨l', h⟩ => ⟨l', congrArg coreArithmeticDef_1164 h⟩, hl.matrix_lt_lem⟩
theorem TensorLiouvilleNs146.tensorLiouvilleDef_6 {e e' : TensorLiouvilleTellNs A} (h : e.TensorLiouvilleNs146 e') {t : ℝ} (ht : 0 ≤ t) : (e.tensorLiouvilleDef_6 t).TensorLiouvilleNs146 (e'.tensorLiouvilleDef_6 t) :=
  h.lift (TensorLiouvilleTellNs.tensorLiouvilleDef_6 · t) fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg (t • ·) h).trans (smul_zero t))
    fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, hl.tensorLiouvilleDef_6 ht⟩

private theorem tensor_liouville_prop_lem_120 (e : TensorLiouvilleTellNs A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.witt_subspace_eq_lem_40 x = 0) (φ : (∀ l, e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = polynomial_rings_prop_of_mvpoly_poly_lem_412 (φ x = ω)) : e.WittSubspaceSystemNs := by
  have hp (ω : A) (z) : (polynomialRingsDef_20 A).T ω z = polynomial_rings_prop_of_mvpoly_poly_lem_412 (z () = ω) := (core_arithmetic_lt_lem_154 1).trans (mul_one _)
  have hp' (z) : (polynomialRingsDef_20 A).witt_subspace_eq_lem_40 z = 0 := (add_zero _).trans sum_const_zero
  constructor
  · exact (Loc.core_arithmetic_prop_lem_3004 (e' := polynomialRingsDef_20 A) (fun x _ => φ x) (fun _ _ _ h => congrArg φ (funext fun l => h l (hd l)))
      (fun _ => 1) (core_arithmetic_mem_lem_828 1) (fun ω x => (hT ω x).trans ((one_mul _).trans (hp ω fun _ => φ x)).symm)
      fun _ x _ => ((hw x).trans (hp' _).symm).le).IsAbsExistsPred156 fun l => Or.inl (hd l)
  · exact (Loc.core_arithmetic_prop_lem_3004 (e := polynomialRingsDef_20 A) (fun x => φ.symm (x ())) (fun l _ _ h => by rw [h () (hd l).symm])
      (fun _ => 1) (core_arithmetic_mem_lem_828 1) (fun ω x => by rw [hT, one_mul, φ.apply_symm_apply (x ())]; exact hp ω x)
      fun _ x _ => by rw [hw, hp']).IsAbsExistsPred156 fun _ => Or.inl rfl

theorem abs_lt_lem_376 : ((polynomialRingsDef_20 A).mul (polynomialRingsDef_20 B)).WittSubspaceSystemNs := by
  refine tensor_liouville_prop_lem_120 _ (by rintro (l | l) <;> rfl) (fun x => (core_arithmetic_eq_lem_25208 ..).trans (by simp [witt_subspace_eq_lem_40, polynomialRingsDef_20]))
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) fun _ => p.2,
      fun x => funext (by rintro (l | l) <;> rfl), fun _ => rfl⟩ fun ω x => ?_
  refine (congrArg₂ (· * ·) (core_arithmetic_lt_lem_154 1) (core_arithmetic_lt_lem_154 1)).trans ?_
  rw [mul_one, mul_one, ← prod_lt_lem_8]
  exact congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩)
theorem tensor_liouville_eq_lem_774 {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (coreArithmeticDef_34 fun p => polynomialRingsDef_20 (A p)).WittSubspaceSystemNs := by
  refine tensor_liouville_prop_lem_120 _ (fun _ => rfl) (fun x => (sum_eq_lem_2254 ..).trans (by simp [witt_subspace_eq_lem_40, polynomialRingsDef_20]))
    ⟨fun x p => x ⟨p, ()⟩, fun ω l => ω l.1, fun _ => rfl, fun _ => rfl⟩ fun ω x => ?_
  refine (prod_congr rfl fun p _ => (core_arithmetic_lt_lem_154 1).trans (mul_one _)).trans ((sum_prod_eq_lem_20 _).symm.trans ?_)
  exact congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext funext_iff.symm)
theorem tensor_liouville_eq_lem_932 : (polynomialRingsDef_20 A).matrix_lt_lem.WittSubspaceSystemNs :=
  tensor_liouville_prop_lem_120 _ (fun _ => core_arithmetic_eq_zero_lem_468) (fun _ => (add_zero _).trans sum_const_zero) (Equiv.funUnique Unit A)
    fun _ _ => (core_arithmetic_lt_lem_154 1).trans (mul_one _)
theorem tensor_liouville_eq_lem_936 (t : ℝ) : ((polynomialRingsDef_20 A).tensorLiouvilleDef_6 t).WittSubspaceSystemNs :=
  tensor_liouville_prop_lem_120 _ (fun _ => smul_zero t) (fun _ => (sum_le_lem_102 ..).trans (by simp [witt_subspace_eq_lem_40, polynomialRingsDef_20]))
    (Equiv.funUnique Unit A) fun _ _ => (core_arithmetic_lt_lem_154 1).trans (mul_one _)
end
end TensorLiouvilleTellNs

theorem matrix_eq_lem_876 {s : ℝ} {t t' u u' : TensorLiouvilleTellNs A} (h : t.TensorLiouvilleNs146 t') (h' : u.TensorLiouvilleNs146 u') : (mvpoly_poly_eq_lem_28 s t u).TensorLiouvilleNs146 (mvpoly_poly_eq_lem_28 s t' u') :=
  (core_arithmetic_prop_lem_730 h h' _).up _
theorem tensor_liouville_prop_of_matrix_lem_8 {s : ℝ} {b b' : κ → TensorLiouvilleTellNs A} {a a' : ι → TensorLiouvilleTellNs A} (h : ∀ k, (b k).TensorLiouvilleNs146 (b' k))
    (h' : ∀ i, (a i).TensorLiouvilleNs146 (a' i)) (m : Matrix κ ι ℚ) : (poly_exists_lem_16 s b a m).TensorLiouvilleNs146 (poly_exists_lem_16 s b' a' m) :=
  (core_arithmetic_prop_lem_730 (TensorLiouvilleTellNs.core_arithmetic_eq_lem_24836 h) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_24836 h') _).up _
theorem tensor_liouville_eq_of_matrix_lem_24 (e : B ≃ A) (s G : ℝ) (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A) (m : Matrix κ ι ℚ) :
    (poly_exists_lem_16 s (fun k => (b k).tensorLiouvilleDef_10 e) (fun i => (a i).tensorLiouvilleDef_10 e) m).ex F G = (poly_exists_lem_16 s b a m).ex F G := by
  classical
  refine congrArg (CoreArithmeticNs3752.ex F G) (congrArg₂ CoreArithmeticNs3752.up ?_ (by rw [Fintype.card_congr e]))
  refine core_arithmetic_eq_of_sum_lem_50 s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) (Prod.map id e) (Prod.map id e) fun f => ?_
  refine Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
    Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  exact congrArg (· * _) (if_congr e.injective.eq_iff.symm rfl rfl)
theorem tensor_liouville_eq_lem_484 (s G : ℝ) (t u : TensorLiouvilleTellNs A) :
    (poly_exists_lem_16 s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (mvpoly_poly_eq_lem_28 s t u).ex F G := by
  refine CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F G ?_ ?_
  · convert matrix_eq_lem_1634 (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () () 1
    ext
    simp
  · convert matrix_norm_sum_le_lem_6 (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()
    ext
    simp
theorem tensor_liouville_eq_lem_458 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → EuclideanPlaneR2 := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hT (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) * (if c' = α then 1 else 0) =
      if c = c' then 1 else 0 := by simp [eq_comm]
  have hU (z : Unit ⊕ Unit → A) : (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 := by
    refine if_congr ⟨fun h => h _ _, fun h => ?_⟩ rfl rfl
    rintro (l | l) (l' | l')
    exacts [rfl, h, h.symm, rfl]
  have hw (z) : (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 A y).witt_subspace_eq_lem_40 z = 0 := (add_zero _).trans sum_const_zero
  have hw' (k z) : (core_arithmetic_eq_of_matrix_zmod_lem s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) k).witt_subspace_eq_lem_40 z = 0 :=
    (core_arithmetic_eq_lem_524 ..).trans (by simp [TensorLiouvilleTellNs.witt_subspace_eq_lem_40, TensorLiouvilleTellNs.polynomialRingsDef_20])
  have h0 : (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 A y).T ≠ 0 := fun h =>
    one_ne_zero (((hU _).trans (ite_eq_left rfl)).symm.trans (congrFun h fun _ => Classical.arbitrary A))
  have hV : Flat.PolynomialRingsNs1990 y = s := by
    rw [convex_measure_le_lem_560 y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), convex_measure_eq_lem_4960]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [mvpoly_poly_eq_lem_28, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F G (b := CoreArithmeticNs3752.tensor_liouville_prop_lem_2 A y), CoreArithmeticNs3752.ex, ite_eq_right h0, CoreArithmeticNs3752.log_card_eq_lem_20, hV, ← Real.exp_add,
    neg_div, neg_add_cancel, Real.exp_zero]
  · refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw' _ z).trans (hw _).symm).le
    rw [prod_const_one, one_mul]
    exact Eq.symm ((hU _).trans (hT _ _).symm)
  · refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw z).trans (hw' _ _).symm).le
    rw [prod_const_one, one_mul]
    exact (hU _).trans (hT _ _).symm
theorem tensor_liouville_eq_of_matrix_lem_44 (hF : F.WittSubspaceNs908) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A)
    (m : Matrix κ ι ℚ) : (poly_exists_lem_16 (t * s) (fun k => (b k).tensorLiouvilleDef_6 t) (fun i => (a i).tensorLiouvilleDef_6 t) m).ex F (t * G) =
      (poly_exists_lem_16 s b a m).ex F G := by
  refine Eq.trans (congrArg (CoreArithmeticNs3752.ex F (t * G)) ?_) (CoreArithmeticNs3752.combinatorics_graph_eq_zero_lem_56 F hF (poly_exists_lem_16 s b a m) ht)
  have h {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (poly_exists_lem_16 s b a m).core_arithmetic_mem_lem_676 y w c = (poly_exists_lem_16 s b a m).core_arithmetic_mem_lem_676 y' w' c' := by rw [hy, hw, hc]
  refine h (funext ?_) (funext ?_) ?_
  · have e : (!₂[0, t * s] : EuclideanPlaneR2) = t • !₂[0, s] := by
      ext i
      fin_cases i <;> simp
    rintro ((_ | l) | (_ | l))
    · exact (congrArg₂ (· + ·) (smul_zero t).symm e).trans (smul_add ..).symm
    · exact (congrArg _ e).trans (smul_add ..).symm
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l))
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
  · change 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem matrix_eq_lem_358 (a : ι → TensorLiouvilleTellNs A) : (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).matrix_lt_lem = TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 fun i => (a i).matrix_lt_lem := by
  simp only [TensorLiouvilleTellNs.matrix_lt_lem, TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920]
  congr 1
  funext o
  cases o
  exacts [TensorLiouvilleTellNs.core_arithmetic_eq_zero_lem_468, rfl]
theorem tensor_liouville_eq_of_matrix_lem_12 {F F' : Flat} (h : CombinatoricsGraphNs60 F F') (s G : ℝ) (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A)
    (m : Matrix κ ι ℚ) : (poly_exists_lem_16 s b a m).ex F' G =
      (poly_exists_lem_16 s (fun i => (a i).matrix_lt_lem) (fun k => (b k).matrix_lt_lem) m.transpose).ex F G := by
  classical
  rw [poly_exists_lem_16, poly_exists_lem_16, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_184 h, core_arithmetic_eq_lem_15686, core_arithmetic_eq_lem_21428, neg_neg, matrix_eq_lem_358, matrix_eq_lem_358]
  congr 3
  exact funext₂ fun α β => if_congr eq_comm rfl rfl
theorem sum_le_of_matrix_lem_16 {s R G : ℝ} (hs : 0 ≤ s) (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).sum_mem_of_ideal_lem_10 ≤ R) (ha : ∀ i, (a i).sum_mem_of_ideal_lem_10 ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (poly_exists_lem_16 s b a m).ex F G ≤ ∑ k, ∑ i, (mvpoly_poly_eq_lem_28 s (b k) (a i)).ex F G :=
  sum_le_of_matrix_norm_lem_6 F b a hs m hR (fun k l => ((b k).norm_le_lem_1134 l).trans (hb k))
    (fun i l => ((a i).norm_le_lem_1134 l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem tensor_liouville_prop_lem_150 (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)) (t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ))
    (hu : CombinatoricsGraphNs74 (𝒰 : Filter S) u) (ht : CombinatoricsGraphNs74 (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (mvpoly_poly_eq_lem_28 s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : PolynomialRingsNs2058 C R, TensorLiouvilleNs54 F 𝒰 s u t r ∧ r.HasHasseSchmidtDerivationKernel := by
  refine CoreArithmeticNs558.core_arithmetic_prop_of_matrix_lem_104 hs hu ht (fun b a m => (tendstoDef_26 𝒰 fun σ => (CoreArithmeticNs558.log_exp_le_of_norm_lem_12 s u t b a m σ).ex F s).toNNReal)
    fun b a m => ?_
  obtain ⟨B, hB⟩ := CoreArithmeticNs558.abs_eventually_of_matrix_lem hs hu ht hb b a m
  have h := tendsto_eq_lem_214 𝒰 hB
  rwa [Real.coe_toNNReal _ (ge_of_tendsto' h fun _ => CoreArithmeticNs3752.exp_ne_zero_lem_4 ..)]

theorem TensorLiouvilleNs54.mvpoly_poly_eq_lem {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {r : PolynomialRingsNs2058 C R}
    (h : TensorLiouvilleNs54 F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (mvpoly_poly_eq_lem_28 s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.mvpoly_poly_eq_lem ⟨k, 0⟩ ⟨c, 0⟩)) :=
  (h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1).congr fun σ => by simp [tensor_liouville_eq_lem_484, exp_eq_lem_140]

theorem TensorLiouvilleNs54.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {t t' : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)}
    {r : PolynomialRingsNs2058 C R} (h : TensorLiouvilleNs54 F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : TensorLiouvilleNs54 F 𝒰 s u' t' r := by
  have _ := hs
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with σ hσ hσ'
  exact CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F s (tensor_liouville_prop_of_matrix_lem_8 (fun k => (hσ' k).1.up le_rfl) (fun i => (hσ i).1.up le_rfl) m)
    (tensor_liouville_prop_of_matrix_lem_8 (fun k => (hσ' k).2.up le_rfl) (fun i => (hσ i).2.up le_rfl) m)

def Tag.IsTensorLiouvilleEqPred8 {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem TensorLiouvilleNs54.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {r : PolynomialRingsNs2058 C R}
    (h : TensorLiouvilleNs54 F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    TensorLiouvilleNs54 F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.IsTensorLiouvilleEqPred8 f) (Tag.IsTensorLiouvilleEqPred8 g)) :=
  fun b a m => h (Tag.map g ∘ b) (Tag.map f ∘ a) m

theorem TensorLiouvilleNs54.matrix_lt_lem {F F' : Flat} (hm : CombinatoricsGraphNs60 F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)}
    {t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {r : PolynomialRingsNs2058 C R} (h : TensorLiouvilleNs54 F 𝒰 s u t r) :
    TensorLiouvilleNs54 F' 𝒰 s (fun k σ => (t k σ).matrix_lt_lem) (fun c σ => (u c σ).matrix_lt_lem) r.matrix_lt_lem := by
  intro ι κ _ _ b a m
  rw [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642]
  refine (h (Tag.mvpoly_poly_eq_lem_14 ∘ a) (Tag.mvpoly_poly_eq_lem_14 ∘ b) m.transpose).congr fun σ => ?_
  rw [tensor_liouville_eq_of_matrix_lem_12 hm]
  simp only [CoreArithmeticNs1520.core_arithmetic_eq_lem_21816, TensorLiouvilleTellNs.tensor_liouville_eq_lem_16, Function.comp, Tag.mvpoly_poly_eq_lem_14, mul_neg, neg_neg]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
