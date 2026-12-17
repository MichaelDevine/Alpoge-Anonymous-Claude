import Proofs.NumberField.NumberFieldMvpolyMatrix7
import Proofs.Derivation.DerivationMvpolyMatrix43
import Proofs.NumberField.NumberFieldMatrixComplexEq
import Proofs.MvPolynomial.MvpolyMatrixComplex55

namespace AuxNs4304

open AuxNs2092.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem aux_iff_lem_123 {z : Fin g → ℂ} : z ∈ auxDef_170 Ω ↔ ∃ l, aux_sym_5201 Ω (aux_sym_5846 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      aux_sym_5201 Ω (aux_sym_5846 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [aux_sym_5201, aux_sym_5846, aux_sym_822, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, aux_sym_6589⟩ => ⟨_, (e v).symm.trans aux_sym_6589⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem complex_deriv_lem_171 (h : aux_sym_4990 Ω) : Differentiable ℂ (aux_sym_7047 2 Ω) :=
  differentiableOn_univ.1 (complex_of_matrix_deriv_lem_6 (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn

theorem aux_lem_6342 (h : aux_sym_4990 Ω) : AuxNs1173 (aux_sym_7047 2 Ω) (auxDef_170 Ω) := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  have e : ∀ a, aux_sym_7047 2 Ω (P a) = ex (-((2 : ℕ) ^ 2 * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a))) • aux_sym_317 2 Ω a := fun a => by
    rw [h.aux_eq_lem_3278, smul_smul, ← eq_of_complex_lem_376, neg_add_cancel, aux_eq_lem_5886, one_smul, hP]
  refine ⟨complex_deriv_lem_171 h, fun z => ?_, fun _ _ _ => h.eq_zero_of_complex_deriv_lem_17, fun z w => ?_,
    P '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image P.continuous, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (ne_zero_of_complex_lem_37 _) (h.aux_ne_zero_lem_1108 even_two two_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [aux_iff_lem_123, e, e]
    constructor
    · rintro ⟨c, hc⟩
      rw [← eq_inv_smul_iff₀ (ne_zero_of_complex_lem_37 _), smul_smul, smul_smul] at hc
      obtain ⟨l, rfl⟩ := h.aux_lem_494 hc
      exact ⟨l, by rw [map_add, add_sub_cancel_left, hP]⟩
    · rintro ⟨l, hl⟩
      rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
      rw [← hl, h.aux_eq_lem_8871 even_two, smul_smul]
      exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (ne_zero_of_complex_lem_37 _)]⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    refine ⟨P (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ⟨_, ?_, rfl⟩,
      aux_iff_lem_123.2 ⟨(fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      exact mem_closedBall_zero_iff.2 (max_le (hx _) (hx _))
    · rw [← hP, ← map_sub]
      congr 1
      ext i <;> simp [aux_sym_5846]

theorem complex_ne_zero_lem_67 (h : aux_sym_4990 Ω) (a : V (Fin g)) :
    ∃ c : ℂ, c ≠ 0 ∧ aux_sym_296 2 Ω ((2 : ℝ) • a) = c • aux_sym_7047 2 Ω (aux_sym_5201 Ω a) := by
  refine ⟨_, ne_zero_of_complex_lem_37 _, Eq.trans (funext fun b => ?_) (h.aux_eq_lem_3278 2 a)⟩
  rw [aux_eq_lem_13289 h, AuxNs2092.K.aux_sym_317, Nat.cast_ofNat]

private theorem ne_zero_of_matrix_det_lem_4 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {A : Matrix α β ℂ}
    (h : ∀ I : β → α, (A.submatrix I id).det = 0) : ∃ v ≠ 0, A *ᵥ v = 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v aux_sym_6589 => by_contra fun v0 => hn v v0 aux_sym_6589)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (h I)

private theorem complex_deriv_eq_lem_66 (h : aux_sym_4990 Ω) (a : V (Fin g)) (b : aux_sym_6119 (Fin g) 2) (i : Fin g) :
    2 * Real.pi * Complex.I * aux_sym_288 2 Ω a b (some i) = ex (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a) *
      (2 * Real.pi * Complex.I * a.1 i * aux_sym_7047 2 Ω ((2 : ℂ)⁻¹ • aux_sym_5201 Ω a) b +
        fderiv ℂ (aux_sym_7047 2 Ω) ((2 : ℂ)⁻¹ • aux_sym_5201 Ω a) (Pi.single i 2⁻¹) b) := by
  have d₁ := (complex_deriv_lem_53 h (a + aux_sym_283 b) i).const_mul (ex (sym (aux_sym_283 b) a))
  have d₂ := (AuxNs824.deriv_of_complex_lem_17 ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (a.1 i : ℂ))).const_add
    (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)))).fun_mul
      (hasDerivAt_pi.1 (complex_deriv_of_norm_lem_13 (complex_deriv_lem_171 h) ((2 : ℂ)⁻¹ • aux_sym_5201 Ω a) 0 (Pi.single i 2⁻¹)) b)
  have e := HasDerivAt.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) d₂
  · simp only [id, mul_zero, add_zero, zero_smul, mul_one] at e
    simp only [aux_sym_288, of_apply]
    linear_combination e
  · have e₁ : ((2 : ℕ) : ℂ) • ((2 : ℂ)⁻¹ • aux_sym_5201 Ω a + s • (Pi.single i 2⁻¹ : Fin g → ℂ) + 0) =
        aux_sym_5201 Ω a + Pi.single i s := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have e₂ := aux_eq_lem_1677 h.1 a (aux_sym_283 b)
    simp only [aux_sym_7047, aux_sym_153, id, mul_smul, e₁, ← tsum_mul_left, ← eq_of_complex_lem_376]
    refine tsum_congr fun l => congrArg ex ?_
    rw [aux_lem_9443 h.1 (a + aux_sym_283 b) fun i => l i, aux_eq_lem_11395 a (aux_sym_283 b)]
    simp only [aux_eq_lem_8190, Prod.fst_add, aux_eq_lem_8917, two_smul, dotProduct_add, add_dotProduct, dotProduct_single,
      Pi.add_apply, e₂, aux_sym_822]
    push_cast
    ring

theorem aux_lem_5712 (g : ℕ) : matrixComplexDef_2 g 2 := by
  intro Ω h a h0
  obtain ⟨v, v0, aux_sym_6589⟩ := ne_zero_of_matrix_det_lem_4 (A := aux_sym_288 2 Ω a) (congrFun h0)
  set z : Fin g → ℂ := (2 : ℂ)⁻¹ • aux_sym_5201 Ω a with hz
  set E : ℂ := ex (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a) with hE
  have aux_sym_5432 : E ≠ 0 := ne_zero_of_complex_lem_37 _
  have hn : ∀ b, aux_sym_288 2 Ω a b none = E * aux_sym_7047 2 Ω z b := fun b => by
    have e := congrFun (h.aux_eq_lem_3278 2 ((2 : ℝ)⁻¹ • a)) b
    rw [AuxNs2092.K.aux_sym_317, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, ← aux_eq_lem_13289 h, complex_eq_lem_304, Prod.smul_fst,
      complex_eq_lem_32] at e
    rw [hz, hE]
    refine e.trans ?_
    push_cast
    rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hb : ∀ b, v none * (E * aux_sym_7047 2 Ω z b) + ∑ i, aux_sym_288 2 Ω a b (some i) * v (some i) = 0 := fun b => by
    have e := congrFun aux_sym_6589 b
    rwa [mulVec, dotProduct, Fintype.sum_option, hn, mul_comm] at e
  have ht : (fun i => v (some i) * 2⁻¹) = ∑ i, v (some i) • (Pi.single i 2⁻¹ : Fin g → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun i => v (some i) * 2⁻¹) = 0 := by
    refine h.eq_zero_of_complex_deriv_lem_17 (z := z) (c := -(2 * Real.pi * Complex.I * (v none + ∑ i, v (some i) * a.1 i))) ?_
    funext b
    refine mul_left_cancel₀ aux_sym_5432 ?_
    have e : E * ∑ i, v (some i) * fderiv ℂ (aux_sym_7047 2 Ω) z (Pi.single i 2⁻¹) b =
        2 * Real.pi * Complex.I * ∑ i, aux_sym_288 2 Ω a b (some i) * v (some i) -
          2 * Real.pi * Complex.I * (E * aux_sym_7047 2 Ω z b) * ∑ i, v (some i) * a.1 i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -v (some i) * complex_deriv_eq_lem_66 h a b i
    rw [ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + 2 * Real.pi * Complex.I * hb b
  have h2 : ∀ i, v (some i) = 0 := fun i => by simpa using congrFun h1 i
  obtain ⟨b, aux_sym_3389⟩ := Function.ne_iff.1 ((aux_lem_6342 h).ne_zero z)
  refine v0 (funext fun j => ?_)
  obtain _ | i := j
  · simpa [h2, aux_sym_5432, show aux_sym_7047 2 Ω z b ≠ 0 from aux_sym_3389] using hb b
  · exact h2 i

end AuxNs4304
