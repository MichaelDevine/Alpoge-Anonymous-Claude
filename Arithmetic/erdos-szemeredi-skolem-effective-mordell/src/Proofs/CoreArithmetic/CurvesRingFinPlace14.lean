module
public import Proofs.CoreArithmetic.CurvesCombinatoricsGraphValues
public import Proofs.ArtinGalois.CurvesAlgebraMatrix802

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

namespace CoreArithmeticRingNs4

section Ring
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)

private def finPlaceDef_14 : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    rw [map_mul]
    nlinarith [w.nonneg a, w.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hw a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [AbsoluteValue.map_neg] using ha

private def IsCoeffIffPred4 : Subring F[X] := (mapRingHom (finPlaceDef_14 w hw).subtype).range

private lemma deriv_coeff_iff_lem {p : F[X]} : p ∈ IsCoeffIffPred4 w hw ↔ ∀ n, w (p.coeff n) ≤ 1 := by
  rw [IsCoeffIffPred4, mem_map_range, Subring.range_subtype]
  rfl

private lemma deriv_coeff_le_lem {p : F[X]} (hp : p ∈ IsCoeffIffPred4 w hw) : derivative p ∈ IsCoeffIffPred4 w hw := by
  rw [deriv_coeff_iff_lem] at *
  intro n
  rw [coeff_derivative]
  exact (finPlaceDef_14 w hw).mul_mem (hp _)
    ((finPlaceDef_14 w hw).add_mem (natCast_mem (finPlaceDef_14 w hw) n) (finPlaceDef_14 w hw).one_mem)

private lemma coeff_le_lem_66 {a : F} (ha : w a ≤ 1) : C a ∈ IsCoeffIffPred4 w hw := by
  rw [deriv_coeff_iff_lem]
  intro n
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

private lemma core_arithmetic_le_lem_10 {p : F[X]} (hp : p ∈ IsCoeffIffPred4 w hw) {c : F} (hc : w c ≤ 1) :
    w (p.eval c) ≤ 1 := by
  obtain ⟨p', rfl⟩ := hp
  have e : (mapRingHom (finPlaceDef_14 w hw).subtype p').eval c =
      (finPlaceDef_14 w hw).subtype (p'.eval ⟨c, hc⟩) := by
    rw [coe_mapRingHom, eval_map, ← eval₂_hom]
    rfl
  rw [e]
  exact (p'.eval ⟨c, hc⟩).2

private lemma det_mem_of_matrix_lem_2 {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X])
    (hM : ∀ i j, M i j ∈ IsCoeffIffPred4 w hw) :
    M.det ∈ IsCoeffIffPred4 w hw ∧ ∀ i j, M.adjugate i j ∈ IsCoeffIffPred4 w hw := by
  choose M' hM' using hM
  have e : M = (mapRingHom (finPlaceDef_14 w hw).subtype).mapMatrix (Matrix.of M') := by
    ext i j : 1
    exact (hM' i j).symm
  refine ⟨⟨(Matrix.of M').det, ?_⟩, fun i j => ⟨(Matrix.of M').adjugate i j, ?_⟩⟩
  · rw [RingHom.map_det, ← e]
  · rw [e, ← RingHom.map_adjugate]
    rfl

variable (m : ℕ) (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X])

private lemma core_arithmetic_mem_lem_894 (hT : ∀ l l' a, T l l' a ∈ IsCoeffIffPred4 w hw)
    (hm : w ((m + 1 : F))⁻¹ ≤ 1) (l : Fin (m + 1)) (k : ℕ) (a : Fin (m + 1)) :
    derivAbsSumDef m T l k a ∈ IsCoeffIffPred4 w hw := by
  have hC := coeff_le_lem_66 w hw hm
  obtain ⟨diff_det_eq_of_matrix_lem_6, hadj⟩ := det_mem_of_matrix_lem_2 w hw (matrixDef_802 m T) fun i j => hT i j 0
  have h_sum_hyp_218 : ∀ l a, matrixDef_246 m T l a ∈ IsCoeffIffPred4 w hw := fun l a => by
    simp only [matrixDef_246, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact (IsCoeffIffPred4 w hw).mul_mem hC (hadj _ _)
  have hderiv : ∀ l a, matrixDerivAbsDef m T l a ∈ IsCoeffIffPred4 w hw := fun l a => by
    simp only [matrixDerivAbsDef, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
    refine (IsCoeffIffPred4 w hw).mul_mem hC (Subring.sum_mem _ fun j _ => (IsCoeffIffPred4 w hw).mul_mem
      (Subring.sum_mem _ fun b _ => Subring.sum_mem _ fun c _ =>
        (IsCoeffIffPred4 w hw).mul_mem (deriv_coeff_le_lem w hw (hT _ _ _)) (hT _ _ _)) (hadj _ _))
  induction k generalizing a with
  | zero => exact h_sum_hyp_218 l a
  | succ k ih =>
    simp only [derivAbsSumDef]
    refine (IsCoeffIffPred4 w hw).add_mem ((IsCoeffIffPred4 w hw).sub_mem
      ((IsCoeffIffPred4 w hw).mul_mem (deriv_coeff_le_lem w hw (ih a)) diff_det_eq_of_matrix_lem_6)
      ((IsCoeffIffPred4 w hw).mul_mem ((IsCoeffIffPred4 w hw).mul_mem (natCast_mem (IsCoeffIffPred4 w hw) _) (ih a))
        (deriv_coeff_le_lem w hw diff_det_eq_of_matrix_lem_6)))
      (Subring.sum_mem _ fun b _ => (IsCoeffIffPred4 w hw).mul_mem (ih b) (hderiv b a))

end Ring


section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem core_arithmetic_eq_lem_17554 (hV : SchemesCurvesNs258) (O : points_2 F K) :
    (∀ x ∈ O.1, ∀ y ∈ O.1, value_2 O (x + y) = value_2 O x + value_2 O y) ∧
    (∀ x ∈ O.1, ∀ y ∈ O.1, value_2 O (x * y) = value_2 O x * value_2 O y) ∧
    ∀ c : F, value_2 O (algebraMap F K c) = c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hc⟩
  · rw [← hφ ⟨x + y, add_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_add]
    rfl
  · rw [← hφ ⟨x * y, mul_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_mul]
    rfl

variable (w : AbsoluteValue F ℝ) (𝓑 : CombinatoricsGraphNs10 F K) (O : points_2 F K)

private def CoreArithmeticRingNs2 (f : K) : Prop := ∀ n : ℕ, 𝓑.D^[n] f ∈ O.1 ∧ w (value_2 O (𝓑.D^[n] f)) ≤ 1

variable {w 𝓑 O}

omit [NumberField F] in
private lemma CoreArithmeticRingNs2.tendsto_exists_lem {f : K} (hf : CoreArithmeticRingNs2 w 𝓑 O f) : CoreArithmeticRingNs2 w 𝓑 O (𝓑.D f) := fun n => by
  rw [← Function.iterate_succ_apply]
  exact hf (n + 1)

omit [NumberField F] in
private lemma CoreArithmeticRingNs2.core_arithmetic_prop_of_abs_lem_34 {f : K} (hf : f ∈ O.1) (core_arithmetic_eq_lem_15176 : w (value_2 O f) ≤ 1)
    (hd : CoreArithmeticRingNs2 w 𝓑 O (𝓑.D f)) : CoreArithmeticRingNs2 w 𝓑 O f
  | 0 => ⟨hf, core_arithmetic_eq_lem_15176⟩
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact hd n

private lemma CoreArithmeticRingNs2.const (hV : SchemesCurvesNs258) {c : F} (hc : w c ≤ 1) :
    CoreArithmeticRingNs2 w 𝓑 O (algebraMap F K c) := by
  refine CoreArithmeticRingNs2.core_arithmetic_prop_of_abs_lem_34 (O.2.1 c) (by rwa [(core_arithmetic_eq_lem_17554 hV O).2.2]) fun n => ?_
  rw [Derivation.map_algebraMap, iterate_map_zero]
  refine ⟨O.1.zero_mem, ?_⟩
  rw [← (algebraMap F K).map_zero, (core_arithmetic_eq_lem_17554 hV O).2.2, map_zero]
  exact zero_le_one

private lemma CoreArithmeticRingNs2.add (hV : SchemesCurvesNs258) (hw : IsNonarchimedean w) {f g : K}
    (hf : CoreArithmeticRingNs2 w 𝓑 O f) (hg : CoreArithmeticRingNs2 w 𝓑 O g) : CoreArithmeticRingNs2 w 𝓑 O (f + g) := fun n => by
  rw [iterate_map_add]
  refine ⟨add_mem (hf n).1 (hg n).1, ?_⟩
  rw [(core_arithmetic_eq_lem_17554 hV O).1 _ (hf n).1 _ (hg n).1]
  exact (hw _ _).trans (max_le (hf n).2 (hg n).2)

private lemma CoreArithmeticRingNs2.mul (hV : SchemesCurvesNs258) (hw : IsNonarchimedean w) {f g : K}
    (hf : CoreArithmeticRingNs2 w 𝓑 O f) (hg : CoreArithmeticRingNs2 w 𝓑 O g) : CoreArithmeticRingNs2 w 𝓑 O (f * g) := by
  intro n
  induction n generalizing f g with
  | zero =>
    have core_arithmetic_eq_zero_lem_46 : f ∈ O.1 ∧ w (value_2 O f) ≤ 1 := hf 0
    have hg0 : g ∈ O.1 ∧ w (value_2 O g) ≤ 1 := hg 0
    refine ⟨mul_mem core_arithmetic_eq_zero_lem_46.1 hg0.1, ?_⟩
    change w (value_2 O (f * g)) ≤ 1
    rw [(core_arithmetic_eq_lem_17554 hV O).2.1 _ core_arithmetic_eq_zero_lem_46.1 _ hg0.1, map_mul]
    nlinarith [core_arithmetic_eq_zero_lem_46.2, hg0.2, w.nonneg (value_2 O f), w.nonneg (value_2 O g)]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 := ih hf hg.tendsto_exists_lem
    have h2 := ih hg hf.tendsto_exists_lem
    rw [iterate_map_add]
    refine ⟨add_mem h1.1 h2.1, ?_⟩
    rw [(core_arithmetic_eq_lem_17554 hV O).1 _ h1.1 _ h2.1]
    exact (hw _ _).trans (max_le h1.2 h2.2)

private lemma CoreArithmeticRingNs2.pow (hV : SchemesCurvesNs258) (hw : IsNonarchimedean w) {f : K}
    (hf : CoreArithmeticRingNs2 w 𝓑 O f) (k : ℕ) : CoreArithmeticRingNs2 w 𝓑 O (f ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, ← (algebraMap F K).map_one]
    exact CoreArithmeticRingNs2.const hV (by simp)
  | succ k ih => rw [pow_succ]; exact ih.mul hV hw hf

end Values

section Dual
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem mvpoly_poly_supp_exists_lem_4 (hV : SchemesCurvesNs258) (O : points_2 F K) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ value_2 O (aeval t p) = p.eval (value_2 O t) := by
  obtain ⟨matrix_linear_le_lem_250, hmul, hc⟩ := core_arithmetic_eq_lem_17554 hV O
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, t ^ n ∈ O.1 ∧ value_2 O (t ^ n) = value_2 O t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact O.1.one_mem, by simpa using hc 1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem ih.1 ht, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ ht, ih.2, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    rw [map_add, matrix_linear_le_lem_250 _ hp.1 _ hq.1, hp.2, hq.2, eval_add]
  | monomial n a =>
    have ha : algebraMap F K a ∈ O.1 := O.2.1 a
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem ha (deriv_coeff_nat_deg_le_lem_6 n).1, by rw [hmul _ ha _ (deriv_coeff_nat_deg_le_lem_6 n).1, hc, (deriv_coeff_nat_deg_le_lem_6 n).2]⟩

private theorem sum_eq_lem_2572 (hV : SchemesCurvesNs258) (O : points_2 F K) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ value_2 O (∑ i ∈ s, f i) = ∑ i ∈ s, value_2 O (f i) := by
  classical
  obtain ⟨matrix_linear_le_lem_250, -, hc⟩ := core_arithmetic_eq_lem_17554 hV O
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact O.1.zero_mem, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [matrix_linear_le_lem_250 _ (hf a) _ ih.1, ih.2]⟩

private theorem sum_eq_lem_2648 (hV : SchemesCurvesNs258) (𝓑 : CombinatoricsGraphNs10 F K) (O : points_2 F K)
    (hD : ∀ f ∈ O.1, 𝓑.D f ∈ O.1) (ht : 𝓑.t ∈ O.1) (hω : ∀ a, 𝓑.ω a ∈ O.1)
    (h_sum_hyp_218 : ∀ a, 𝓑.dual a ∈ O.1)
    (hΔ : (matrixDetDef_80 𝓑.m 𝓑.table).eval (value_2 O 𝓑.t) ≠ 0) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    value_2 O (𝓑.D^[k] (𝓑.dual l)) =
      (∑ a, (derivAbsSumDef 𝓑.m 𝓑.table l k a).eval (value_2 O 𝓑.t) * value_2 O (𝓑.ω a)) /
        (matrixDetDef_80 𝓑.m 𝓑.table).eval (value_2 O 𝓑.t) ^ (k + 1) := by
  obtain ⟨-, hmul, -⟩ := core_arithmetic_eq_lem_17554 hV O
  have h_step_hyp_28920 : ∀ j, 𝓑.D^[j] (𝓑.dual l) ∈ O.1 := by
    intro j
    induction j with
    | zero => exact h_sum_hyp_218 l
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  have h_mem_hyp_3054 : ∀ n : ℕ, aeval 𝓑.t (matrixDetDef_80 𝓑.m 𝓑.table) ^ n ∈ O.1 ∧
      value_2 O (aeval 𝓑.t (matrixDetDef_80 𝓑.m 𝓑.table) ^ n) =
        (matrixDetDef_80 𝓑.m 𝓑.table).eval (value_2 O 𝓑.t) ^ n := by
    intro n
    rw [← map_pow]
    obtain ⟨h1, h2⟩ := mvpoly_poly_supp_exists_lem_4 hV O ht (matrixDetDef_80 𝓑.m 𝓑.table ^ n)
    exact ⟨h1, by rw [h2, eval_pow]⟩
  have h_abs_hyp_36 : ∀ a, aeval 𝓑.t (derivAbsSumDef 𝓑.m 𝓑.table l k a) * 𝓑.ω a ∈ O.1 := fun a =>
    mul_mem (mvpoly_poly_supp_exists_lem_4 hV O ht _).1 (hω a)
  have h := congrArg (value_2 O) (sum_eq_lem_900 𝓑 l k)
  rw [hmul _ (h_mem_hyp_3054 (k + 1)).1 _ (h_step_hyp_28920 k), (h_mem_hyp_3054 (k + 1)).2,
    (sum_eq_lem_2572 hV O Finset.univ _ h_abs_hyp_36).2] at h
  rw [eq_div_iff (pow_ne_zero _ hΔ), mul_comm, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmul _ (mvpoly_poly_supp_exists_lem_4 hV O ht _).1 _ (hω a), (mvpoly_poly_supp_exists_lem_4 hV O ht _).2]

theorem core_arithmetic_le_of_coeff_lem_4 (hV : SchemesCurvesNs258) (𝓑 : CombinatoricsGraphNs10 F K) (y : K) (H : ℝ) (O : points_2 F K)
    (hP : WittSubspaceSystemNs 𝓑 y H O) (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    (hT : ∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ 1) (hm : w ((𝓑.m + 1 : F))⁻¹ ≤ 1)
    (h_step_hyp_57022 : w (value_2 O 𝓑.t) ≤ 1) (h_step_hyp_39014 : ∀ a, w (value_2 O (𝓑.ω a)) ≤ 1)
    (h_step_hyp_5452 : w ((matrixDetDef_80 𝓑.m 𝓑.table).eval (value_2 O 𝓑.t))⁻¹ ≤ 1) (b : 𝓑.WittSubspaceNs16) (n : ℕ) :
    𝓑.D^[n] (𝓑.s b) ∈ O.1 ∧ w (value_2 O (𝓑.D^[n] (𝓑.s b))) ≤ 1 := by
  obtain ⟨prop_fld_2140, hdisc, h_step_hyp_30842⟩ := hP
  have h_mem_hyp_2992 : 𝓑.t ∈ O.1 := (h_step_hyp_30842 𝓑.t (Or.inl rfl)).1
  have hω : ∀ a, 𝓑.ω a ∈ O.1 := fun a => (h_step_hyp_30842 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))).1
  have h_sum_hyp_218 : ∀ a, 𝓑.dual a ∈ O.1 := fun a =>
    (h_step_hyp_30842 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))).1
  have hΔ : (matrixDetDef_80 𝓑.m 𝓑.table).eval (value_2 O 𝓑.t) ≠ 0 := hdisc
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ l k a, derivAbsSumDef 𝓑.m 𝓑.table l k a ∈ IsCoeffIffPred4 w hw := fun l k a =>
    core_arithmetic_mem_lem_894 w hw 𝓑.m 𝓑.table (fun l l' a => (deriv_coeff_iff_lem w hw).2 (hT l l' a)) hm l k a
  have h_step_hyp_22946 : ∀ l, CoreArithmeticRingNs2 w 𝓑 O (𝓑.dual l) := by
    intro l k
    have hk : 𝓑.D^[k] (𝓑.dual l) ∈ O.1 := by
      induction k with
      | zero => exact h_sum_hyp_218 l
      | succ j ih => rw [Function.iterate_succ_apply']; exact prop_fld_2140 _ ih
    refine ⟨hk, ?_⟩
    rw [sum_eq_lem_2648 hV 𝓑 O prop_fld_2140 h_mem_hyp_2992 hω h_sum_hyp_218 hΔ l k, div_eq_mul_inv, map_mul, ← inv_pow,
      map_pow]
    have hnum : w (∑ a, (derivAbsSumDef 𝓑.m 𝓑.table l k a).eval (value_2 O 𝓑.t) *
        value_2 O (𝓑.ω a)) ≤ 1 :=
      (finPlaceDef_14 w hw).sum_mem fun a _ => (finPlaceDef_14 w hw).mul_mem (core_arithmetic_le_lem_10 w hw (matrix_linear_eq_of_mvpoly_poly_lem_444 l k a) h_step_hyp_57022)
        (h_step_hyp_39014 a)
    have deriv_coeff_nat_deg_le_lem_6 : w ((matrixDetDef_80 𝓑.m 𝓑.table).eval (value_2 O 𝓑.t))⁻¹ ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (w.nonneg _) h_step_hyp_5452
    have h0 := pow_nonneg (w.nonneg ((matrixDetDef_80 𝓑.m 𝓑.table).eval (value_2 O 𝓑.t))⁻¹) (k + 1)
    nlinarith [w.nonneg (∑ a, (derivAbsSumDef 𝓑.m 𝓑.table l k a).eval (value_2 O 𝓑.t) *
        value_2 O (𝓑.ω a))]
  have h_step_hyp_36094 : CoreArithmeticRingNs2 w 𝓑 O 𝓑.t := by
    refine CoreArithmeticRingNs2.core_arithmetic_prop_of_abs_lem_34 h_mem_hyp_2992 h_step_hyp_57022 ?_
    rw [𝓑.prop_fld_716, ← (algebraMap F K).map_one]
    exact CoreArithmeticRingNs2.const hV (by simp)
  exact ((h_step_hyp_36094.pow hV hw _).mul hV hw (h_step_hyp_22946 b.1)) n

end Dual

end CoreArithmeticRingNs4

end Corollaries.Curves
