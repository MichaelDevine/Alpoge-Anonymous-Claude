module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiExpLe656
public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiTendsto8

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs2

variable {A B ι κ : Type} {F F' : Flat} {s G : ℝ}

theorem tensor_liouville_lt_lem_14 (p : EuclideanPlaneR2) : coreArithmeticDef_1164 (coreArithmeticDef_1164 p) = p := by
  ext i
  fin_cases i <;> simp [coreArithmeticDef_1164]

theorem tensor_liouville_lt_lem_12 (t : ℝ) (p : EuclideanPlaneR2) : coreArithmeticDef_1164 (t • p) = t • coreArithmeticDef_1164 p := by
  ext i
  fin_cases i <;> simp [coreArithmeticDef_1164]

theorem tensor_liouville_eq_lem_16 (e : TensorLiouvilleTellNs A) : e.matrix_lt_lem.matrix_lt_lem = e :=
  congrArg (fun d => { e with d := d }) (funext fun l => tensor_liouville_lt_lem_14 (e.d l))

theorem tensor_liouville_eq_lem_140 (e : TensorLiouvilleTellNs A) (t : ℝ) : (e.tensorLiouvilleDef_6 t).matrix_lt_lem = e.matrix_lt_lem.tensorLiouvilleDef_6 t :=
  congrArg (fun d => { e.tensorLiouvilleDef_6 t with d := d }) (funext fun l => tensor_liouville_lt_lem_12 t (e.d l))

theorem tensor_liouville_eq_lem_258 (e : TensorLiouvilleTellNs A) (f : TensorLiouvilleTellNs B) : (e.mul f).matrix_lt_lem = e.matrix_lt_lem.mul f.matrix_lt_lem := by
  have hd : (e.mul f).matrix_lt_lem.d = (e.matrix_lt_lem.mul f.matrix_lt_lem).d := by
    funext l
    rcases l with l | l <;> rfl
  exact congrArg (fun d => { e.mul f with d := d }) hd

theorem tensor_liouville_eq_lem_944 (e : TensorLiouvilleTellNs A) : e.up 0 = e := congrArg (fun w => { e with polynomial_rings_lt_lem_158 := w }) (add_zero e.polynomial_rings_lt_lem_158)

theorem tensor_liouville_eq_lem_746 (e : TensorLiouvilleTellNs A) : e.Eqv e := ⟨TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 e, TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 e⟩

theorem tensor_liouville_eq_lem_148 {e e' : TensorLiouvilleTellNs A} (h : e.Eqv e') : e'.Eqv e := ⟨h.2, h.1⟩

theorem tensor_liouville_eq_lem_122 {e e' e'' : TensorLiouvilleTellNs A} (h : e.Eqv e') (h' : e'.Eqv e'') : e.Eqv e'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

theorem tensor_liouville_eq_lem_288 {e e' : TensorLiouvilleTellNs A} (h : e.Eqv e') (c : ℝ) : (e.up c).Eqv (e'.up c) := ⟨h.1.up le_rfl, h.2.up le_rfl⟩

theorem tensor_liouville_eq_lem_630 {e e' : TensorLiouvilleTellNs A} (h : e.Eqv e') : e.matrix_lt_lem.Eqv e'.matrix_lt_lem := ⟨h.1.matrix_lt_lem, h.2.matrix_lt_lem⟩

theorem tensor_liouville_eq_lem_70 {e e' : TensorLiouvilleTellNs A} {f f' : TensorLiouvilleTellNs B} (h : e.Eqv e') (h' : f.Eqv f') : (e.mul f).Eqv (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem tensor_liouville_lt_lem_8 {e : TensorLiouvilleTellNs A} (h : e.WittSubspaceSystemNs) : e.matrix_lt_lem.WittSubspaceSystemNs := tensor_liouville_eq_lem_122 (tensor_liouville_eq_lem_630 h) TensorLiouvilleTellNs.tensor_liouville_eq_lem_932

theorem tensor_liouville_eq_lem_238 (hG : 0 < G) {t t' u u' : TensorLiouvilleTellNs A} (ht : t.Eqv t') (hu : u.Eqv u') :
    (mvpoly_poly_eq_lem_28 s t u).ex F G = (mvpoly_poly_eq_lem_28 s t' u').ex F G :=
  le_antisymm ((matrix_eq_lem_876 ht.1 hu.1).combinatorics_graph_le_lem_722 F hG) ((matrix_eq_lem_876 ht.2 hu.2).combinatorics_graph_le_lem_722 F hG)

theorem tensor_liouville_eq_of_matrix_lem_34 (hG : 0 < G) {b b' : κ → TensorLiouvilleTellNs A} {a a' : ι → TensorLiouvilleTellNs A} (hb : ∀ k, (b k).Eqv (b' k))
    (ha : ∀ i, (a i).Eqv (a' i)) (m : Matrix κ ι ℚ) : (poly_exists_lem_16 s b a m).ex F G = (poly_exists_lem_16 s b' a' m).ex F G :=
  le_antisymm ((tensor_liouville_prop_of_matrix_lem_8 (fun k => (hb k).1) (fun i => (ha i).1) m).combinatorics_graph_le_lem_722 F hG)
    ((tensor_liouville_prop_of_matrix_lem_8 (fun k => (hb k).2) (fun i => (ha i).2) m).combinatorics_graph_le_lem_722 F hG)

theorem matrix_le_lem_156 (hm : CombinatoricsGraphNs60 F F') (t u : TensorLiouvilleTellNs A) : (mvpoly_poly_eq_lem_28 s t u.matrix_lt_lem).ex F G = (mvpoly_poly_eq_lem_28 s u t.matrix_lt_lem).ex F' G := by
  rw [← tensor_liouville_eq_lem_484, ← tensor_liouville_eq_lem_484, tensor_liouville_eq_of_matrix_lem_12 hm, Matrix.transpose_one]
  simp only [tensor_liouville_eq_lem_16]

theorem tensor_liouville_le_lem_178 (hG : 0 < G) {τ : TensorLiouvilleTellNs A} (hτ : τ.wittSubspaceDef_534 F ≤ 0) (u : TensorLiouvilleTellNs A) :
    (mvpoly_poly_eq_lem_28 s τ u).ex F G ≤ (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).ex F G := by
  have h_eq_hyp_4572 : ((mvpoly_poly_eq_lem_28 0 τ (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).shift !₂[0, s]).ex F G ≤ 1 := by
    unfold CoreArithmeticNs3752.ex
    split_ifs with h
    · exact zero_le_one
    · rw [CoreArithmeticNs3752.combinatorics_graph_eq_lem_92 F (mvpoly_poly_eq_lem_28 0 τ (TensorLiouvilleTellNs.polynomialRingsDef_20 A)) h]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hτ hG.le)
  refine ((core_arithmetic_prop_lem_1980 s τ u).combinatorics_graph_le_lem_722 F hG).trans ?_
  rw [CoreArithmeticNs3752.exp_eq_zero_lem_6]
  exact mul_le_of_le_one_right (CoreArithmeticNs3752.exp_ne_zero_lem_4 F G _) h_eq_hyp_4572

theorem tendsto_prop_lem_6 {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) :
    Tendsto Prod.snd (abs_le_lem_10 𝒟 𝒱 : Filter (D × S)) 𝒱 :=
  fun _ hp => tensor_liouville_iff_lem_48.2 (Eventually.of_forall fun _ => hp)

theorem tensor_liouville_le_lem_106 : (polynomial_rings_prop_lem_16 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

variable {C R : Type} (r : PolynomialRingsNs2058 C R)

theorem matrix_eq_lem_1268 (c : C) (k : R) : r.matrix_lt_lem.mvpoly_poly_eq_lem ⟨c, 0⟩ ⟨k, 0⟩ = r.mvpoly_poly_eq_lem ⟨k, 0⟩ ⟨c, 0⟩ := by
  simp only [CoreArithmeticNs760.mvpoly_poly_eq_lem, CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642, Matrix.transpose_one, Function.comp_def, Tag.mvpoly_poly_eq_lem_14, neg_zero]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs2
