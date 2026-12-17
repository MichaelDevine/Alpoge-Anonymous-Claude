import Proofs.General.AuxModule31
import Proofs.Measure.MeasureMatrixComplexEq2
import Proofs.Derivation.DerivationMvpolyMatrix43
import Proofs.NumberField.NumberFieldMatrixComplexEq
import Proofs.Matrix.MatrixComplexFinsetDefs

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

variable {L : Type} [Field L]

private theorem eval_iff_of_mvpoly_ring_hom_lem_2 {i : L →+* ℂ} {P : MvPolynomial (aux_sym_10374 g M) L} :
    P ∈ mvpolyMatrixIdealDef_10 L i Ω M ↔ ∀ z, eval (aux_sym_3667 M Ω z) (map i P) = 0 := by
  rw [mvpolyMatrixIdealDef_10, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  rw [eval_map]
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

theorem of_ring_hom_complex_lem_56 (i : L →+* ℂ) (h : AuxNs1421 Ω) : (mvpolyMatrixIdealDef_10 L i Ω M).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun e => by simpa using eval_iff_of_mvpoly_ring_hom_lem_2.1 e 0, fun {P Q} e => ?_⟩
  have d (P : MvPolynomial (aux_sym_10374 g M) ℂ) : Differentiable ℂ fun z => eval (aux_sym_3667 M Ω z) P :=
    fun z => (AnalyticOnNhd.eval_mvPolynomial P _ trivial).differentiableAt.comp z
      (differentiable_pi.2 (complex_deriv_lem_25 h) z)
  simp only [eval_iff_of_mvpoly_ring_hom_lem_2, map_mul, mul_eq_zero] at e ⊢
  by_contra o
  rw [not_or] at o
  have n := MeasureTheory.measure_union_null (measure_eq_zero_of_complex_deriv_lem_5 (d (map i P)) fun k => o.1 (congrFun k))
    (measure_eq_zero_of_complex_deriv_lem_5 (d (map i Q)) fun k => o.2 (congrFun k))
  exact isOpen_univ.measure_ne_zero _ Set.univ_nonempty (MeasureTheory.measure_mono_null (fun z _ => e z) n)

theorem of_ring_hom_complex_lem_62 (i : L →+* ℂ) (h : AuxNs1421 Ω) (c : aux_sym_10374 g M) : X c ∉ mvpolyMatrixIdealDef_10 L i Ω M := by
  exact fun e => aux_ne_zero_lem_1154 h c (funext fun z => by simpa using eval_iff_of_mvpoly_ring_hom_lem_2.1 e z)

private theorem aux_eq_lem_4805 (z : AuxNs4635 g (M * k) L) (hM : M ≠ 0) (hk : k ≠ 0) (b : aux_sym_6119 (Fin g) M) :
    ∃ φ, z.i φ = complexDef_561 b := by
  obtain ⟨ζ, e⟩ := z.root
  refine ⟨ζ ^ (k ^ 2 * ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)), ?_⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have k₀ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [map_pow, e, ← zpow_natCast, ← eq_of_complex_lem_414, complexDef_561]
  congr 1
  simp only [dotProduct, aux_sym_822, aux_sym_283]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private theorem eval_of_mvpoly_complex_lem_16 (h : aux_sym_4990 Ω) (h₂ : Even M) {Q : MvPolynomial (aux_sym_6119 (Fin g) M) ℂ}
    (hQ : Q.IsHomogeneous k) : AuxNs6166 M Ω k fun a => eval (fun b => complexDef_561 b * aux_sym_296 M Ω a b) Q :=
  AuxNs6166.eval (w := 1) (fun b => (AuxNs6166.const (complexDef_561 b)).mul (aux_lem_24613 h h₂ b)) hQ

private theorem sum_ne_zero_of_ring_hom_complex_lem (i : L →+* ℂ) {α β : Type} [Fintype α] {v : α → β → L} {w : α → ℂ} {a : α}
    (w₀ : w a ≠ 0) (hw : ∀ l, ∑ a, w a * i (v a l) = 0) : ∃ c : α → L, c a ≠ 0 ∧ ∀ l, ∑ a, c a * v a l = 0 := by
  let := i.toAlgebra
  obtain ⟨f, hf⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff L (w a)).1 w₀)
  refine ⟨fun a => f (w a), hf, fun l => ?_⟩
  rw [← map_zero f, ← hw l, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, mul_comm (w a), ← smul_eq_mul, ← map_smul]
  rfl

theorem sum_ne_zero_of_number_field_mvpoly_lem [NumberField L] (z : AuxNs4635 g (M * k) L) (hM : M ≠ 0) (h₂ : Even M) (hk : k ≠ 0)
    {α : Type} [Fintype α] {G : α → MvPolynomial (aux_sym_10374 g M) L} (hG : ∀ a, (G a).IsHomogeneous k)
    (hc : (k * M ^ 2) ^ g < Fintype.card α) : ∃ c : α → L, c ≠ 0 ∧ ∑ a, c a • G a ∈ mvpolyMatrixIdealDef_10 L z.i z.Ω M := by
  choose φ hφ using aux_eq_lem_4805 z hM hk
  choose x hx _ using aux_lem_23505 g M (M * k) L z (mul_ne_zero hM hk) (dvd_mul_right M k)
  choose κ aux_sym_6518 hx using hx
  have value (l) {P : MvPolynomial (aux_sym_10374 g M) L} (hP : P.IsHomogeneous k) :
      eval (fun b => complexDef_561 b * aux_sym_296 M z.Ω (aux_decl_185 (M * k) l) b) (map z.i P) =
        κ l ^ k * z.i (eval (φ * x l) P) := by
    rw [map_eval, ← eval_eq_lem_43 (hP.map z.i), hx l]
    congr 2
    funext b
    simp only [Pi.smul_apply, Function.comp_apply, Pi.mul_apply, map_mul, hφ, smul_eq_mul]
    ring
  obtain ⟨w, hw, a, w₀⟩ := Fintype.not_linearIndependent_iff.1 fun li => hc.not_ge (by
    simpa using AuxNs6166.aux_lem_451 z.aux_sym_5808 h₂ hM hk (fun a => eval_of_mvpoly_complex_lem_16 z.aux_sym_5808 h₂ ((hG a).map z.i)) li)
  obtain ⟨c, c₀, e⟩ := sum_ne_zero_of_ring_hom_complex_lem z.i (v := fun a l => eval (φ * x l) (G a)) w₀ fun l =>
    mul_left_cancel₀ (pow_ne_zero k (aux_sym_6518 l)) (by
      simpa only [value l (hG _), Finset.mul_sum, mul_left_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, mul_zero] using congrFun hw (aux_decl_185 (M * k) l))
  have hP : (∑ a, c a • G a).IsHomogeneous k := (homogeneousSubmodule _ L k).sum_mem fun a _ =>
    (homogeneousSubmodule _ L k).smul_mem _ (hG a)
  refine ⟨c, fun o => c₀ (congrFun o a), eval_iff_of_mvpoly_ring_hom_lem_2.2 fun w => ?_⟩
  have zero : (fun a => eval (fun b => complexDef_561 b * aux_sym_296 M z.Ω a b) (map z.i (∑ a, c a • G a))) = 0 := by
    by_contra o
    obtain ⟨l, hl⟩ := (eval_of_mvpoly_complex_lem_16 z.aux_sym_5808 h₂ (hP.map z.i)).aux_ne_zero_lem_225 z.aux_sym_5808 h₂
      (mul_ne_zero hM hk) dvd_rfl o
    refine hl ?_
    rw [value l hP, show eval (φ * x l) (∑ a, c a • G a) = 0 by simpa [smul_eval] using e l, map_zero,
      mul_zero]
  obtain ⟨P, hper⟩ := z.aux_sym_5808.aux_lem_29120
  obtain ⟨t, rfl⟩ := P.surjective w
  obtain ⟨d, -, hd⟩ := complex_ne_zero_lem_57 (M := M) z.aux_sym_5808 t
  rw [hper, show aux_sym_3667 M z.Ω (aux_sym_5201 z.Ω t) = d • fun b => complexDef_561 b * aux_sym_296 M z.Ω t b from
    funext fun b => (hd b).trans (mul_assoc ..), eval_eq_lem_43 (hP.map z.i), congrFun zero t,
    Pi.zero_apply, mul_zero]

end AuxNs4304
