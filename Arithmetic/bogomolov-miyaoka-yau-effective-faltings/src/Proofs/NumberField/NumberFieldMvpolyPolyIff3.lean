import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq13
import Proofs.NumberField.NumberFieldMvpolyMatrixLe23
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe34

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem iff_of_complex_lem_17 {z : Fin g → ℂ} :
    z ∈ auxDef_170 Ω ↔ ∃ l, matrixComplexDef_131 Ω (aux_sym_1429 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i =>
    (v i : ℂ)) =
      matrixComplexDef_131 Ω (aux_sym_1429 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [matrixComplexDef_131, aux_sym_1429, complexDef_592, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, aux_sym_6589⟩ => ⟨_, (e v).symm.trans aux_sym_6589⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem complex_deriv_lem_38 (h : AuxNs628 Ω) :
    Differentiable ℂ (matrixComplexDef_132 2 Ω) :=
  differentiableOn_univ.1 (complex_of_matrix_deriv_lem_3 (E := Fin g →
    ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn

theorem aux_lem_27088 (h : AuxNs628 Ω) :
    AuxNs1173 (matrixComplexDef_132 2 Ω) (auxDef_170 Ω) := by
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  have e : ∀ a,
    matrixComplexDef_132 2 Ω (P a) = complexExpDef_7
    (-((2 : ℕ) ^ 2 * (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a))) • auxDef_6720 2 Ω a := fun a => by
    rw [h.aux_eq_lem_5758, smul_smul, ← eq_of_complex_lem_1045, neg_add_cancel,
      aux_eq_lem_15405, one_smul, hP]
  refine ⟨complex_deriv_lem_38 h, fun z => ?_, fun _ _ _ =>
    h.eq_zero_of_complex_deriv_lem_20, fun z w => ?_,
    P '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image P.continuous, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (ne_zero_of_complex_lem_14 _) (h.aux_ne_zero_lem_59 even_two two_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [iff_of_complex_lem_17, e, e]
    constructor
    · rintro ⟨c, hc⟩
      rw [← eq_inv_smul_iff₀ (ne_zero_of_complex_lem_14 _), smul_smul, smul_smul] at hc
      obtain ⟨l, rfl⟩ := h.eq_of_complex_lem_28 hc
      exact ⟨l, by rw [map_add, add_sub_cancel_left, hP]⟩
    · rintro ⟨l, hl⟩
      rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
      rw [← hl, h.aux_eq_lem_14488 even_two, smul_smul]
      exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (ne_zero_of_complex_lem_14 _)]⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    refine ⟨P (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ⟨_, ?_, rfl⟩,
      iff_of_complex_lem_17.2 ⟨(fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      exact mem_closedBall_zero_iff.2 (max_le (hx _) (hx _))
    · rw [← hP, ← map_sub]
      congr 1
      ext i <;> simp [aux_sym_1429]

theorem complex_ne_zero_lem_64 (h : AuxNs628 Ω) (a : auxDef_5114 (Fin g)) :
    ∃ c : ℂ, c ≠ 0 ∧ aux_sym_296 2 Ω ((2 : ℝ) • a) = c • matrixComplexDef_132 2 Ω (matrixComplexDef_131 Ω a) := by
  refine ⟨_, ne_zero_of_complex_lem_14 _, Eq.trans (funext fun b =>
    ?_) (h.aux_eq_lem_5758 2 a)⟩
  rw [aux_eq_lem_15779 h, auxDef_6720, Nat.cast_ofNat]

private theorem ne_zero_of_matrix_det_lem_4 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix α β ℂ}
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

private theorem complex_deriv_eq_lem_66 (h : AuxNs628 Ω) (a : auxDef_5114 (Fin g))
    (b : auxDef_246 (Fin g) 2) (i : Fin g) :
    2 * Real.pi * Complex.I * aux_sym_288 2 Ω a b (some i) = complexExpDef_7 (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a)
      *
      (2 * Real.pi * Complex.I * a.1 i * matrixComplexDef_132 2 Ω ((2 : ℂ)⁻¹ • matrixComplexDef_131 Ω a) b +
        fderiv ℂ (matrixComplexDef_132 2 Ω) ((2 : ℂ)⁻¹ • matrixComplexDef_131 Ω a)
          (Pi.single i 2⁻¹) b) := by
  have d₁ := (complex_deriv_lem_53 h (a + auxDef_9866 b) i).const_mul
    (complexExpDef_7 (auxDef_850 (auxDef_9866 b) a))
  have d₂ := (deriv_of_complex_lem_30
    ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (a.1 i : ℂ))).const_add
    (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a)))).fun_mul
      (hasDerivAt_pi.1 (complex_deriv_of_norm_lem (complex_deriv_lem_38 h)
        ((2 : ℂ)⁻¹ • matrixComplexDef_131 Ω a) 0 (Pi.single i 2⁻¹)) b)
  have e := HasDerivAt.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) d₂
  · simp only [id, mul_zero, add_zero, zero_smul, mul_one] at e
    simp only [aux_sym_288, of_apply]
    linear_combination e
  · have e₁ : ((2 : ℕ) : ℂ) • ((2 : ℂ)⁻¹ • matrixComplexDef_131 Ω a + s • (Pi.single i 2⁻¹ : Fin g →
      ℂ) + 0) =
        matrixComplexDef_131 Ω a + Pi.single i s := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have e₂ := aux_eq_lem_1375 h.1 a (auxDef_9866 b)
    simp only [matrixComplexDef_132, matrixComplexSumDef_18, id, mul_smul, e₁, ← tsum_mul_left, ← eq_of_complex_lem_1045]
    refine tsum_congr fun l => congrArg complexExpDef_7 ?_
    rw [aux_lem_9443 h.1 (a + auxDef_9866 b) fun i => l i,
      aux_eq_lem_3594 a (auxDef_9866 b)]
    simp only [aux_eq_lem_8354, Prod.fst_add, aux_eq_lem_15005, two_smul, dotProduct_add,
      add_dotProduct, dotProduct_single,
      Pi.add_apply, e₂, complexDef_592]
    push_cast
    ring

theorem aux_lem_5712 (g : ℕ) : matrixComplexDef_2 g 2 := by
  intro Ω h a h0
  obtain ⟨v, v0, aux_sym_6589⟩ := ne_zero_of_matrix_det_lem_4 (A := aux_sym_288 2 Ω a) (congrFun h0)
  set z : Fin g → ℂ := (2 : ℂ)⁻¹ • matrixComplexDef_131 Ω a with hz
  set E : ℂ := complexExpDef_7 (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a) with hE
  have aux_sym_5432 : E ≠ 0 := ne_zero_of_complex_lem_14 _
  have hn : ∀ b, aux_sym_288 2 Ω a b none = E * matrixComplexDef_132 2 Ω z b := fun b => by
    have e := congrFun (h.aux_eq_lem_5758 2 ((2 : ℝ)⁻¹ • a)) b
    rw [auxDef_6720, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, ← aux_eq_lem_15779 h,
      complex_eq_lem_556, Prod.smul_fst,
      complex_eq_lem_749] at e
    rw [hz, hE]
    refine e.trans ?_
    push_cast
    rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hb : ∀ b, v none * (E * matrixComplexDef_132 2 Ω z b) + ∑ i,
    aux_sym_288 2 Ω a b (some i) * v (some i) = 0 := fun b => by
    have e := congrFun aux_sym_6589 b
    rwa [mulVec, dotProduct, Fintype.sum_option, hn, mul_comm] at e
  have ht : (fun i => v (some i) * 2⁻¹) = ∑ i, v (some i) • (Pi.single i 2⁻¹ : Fin g → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun i => v (some i) * 2⁻¹) = 0 := by
    refine h.eq_zero_of_complex_deriv_lem_20 (z := z)
      (c := -(2 * Real.pi * Complex.I * (v none + ∑ i, v (some i) * a.1 i))) ?_
    funext b
    refine mul_left_cancel₀ aux_sym_5432 ?_
    have e : E * ∑ i, v (some i) * fderiv ℂ (matrixComplexDef_132 2 Ω) z (Pi.single i 2⁻¹) b =
        2 * Real.pi * Complex.I * ∑ i, aux_sym_288 2 Ω a b (some i) * v (some i) -
          2 * Real.pi * Complex.I * (E * matrixComplexDef_132 2 Ω z b) * ∑ i,
            v (some i) * a.1 i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -v (some i) * complex_deriv_eq_lem_66 h a b i
    rw [ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + 2 * Real.pi * Complex.I * hb b
  have h2 : ∀ i, v (some i) = 0 := fun i => by simpa using congrFun h1 i
  obtain ⟨b, aux_sym_3389⟩ := Function.ne_iff.1 ((aux_lem_27088 h).ne_zero z)
  refine v0 (funext fun j => ?_)
  obtain _ | i := j
  · simpa [h2, aux_sym_5432, show matrixComplexDef_132 2 Ω z b ≠ 0 from aux_sym_3389] using hb b
  · exact h2 i

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem eq_of_complex_lem_319 {N : ℕ} (h : AuxNs628 Ω) (h' : AuxNs628 Ω')
    (M₀ : M ≠ 0) (hN : N ∣ M) {κ : ℂ}
    (k : aux_sym_1156 M Ω = κ • aux_sym_1156 M Ω') (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_sym_296 N Ω (aux_decl_185 M l) = κ • aux_sym_296 N Ω' (aux_decl_185 M l) := by
  have e (W : Matrix (Fin g) (Fin g) ℂ) : auxDef_6720 M W 0 = aux_sym_1156 M W :=
    funext fun b => by simp [auxDef_6720, aux_decl_655, auxDef_850, aux_eq_lem_15405, aux_sym_1156]
  have key := (h.iff_of_complex_lem_105 h' M₀ κ).1 (by rwa [e, e])
  obtain ⟨j, hj⟩ := hN
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  funext b
  obtain ⟨u, hu⟩ : ∃ u, auxDef_9866 b = (M : ℝ)⁻¹ • aux_sym_1429 u :=
    ⟨(j : ℤ) • auxDef_12637 b, by
    rw [aux_eq_lem_14743, aux_eq_lem_14980, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  have sum : aux_decl_185 M l + auxDef_9866 b = (M : ℝ)⁻¹ • aux_sym_1429 (l + u) := by
    rw [aux_decl_185, hu, ← smul_add, ← aux_eq_lem_5877]
  rw [Pi.smul_apply, aux_eq_lem_15779 h, aux_eq_lem_15779 h', aux_decl_655,
    aux_decl_655, sum, key, smul_eq_mul, mul_left_comm]

omit [Fintype ι] in
private theorem aux_ne_zero_lem_225 {N n : ℕ} (h : AuxNs628 Ω) (hN : Even N) (M₀ : M ≠ 0)
    (T : Finset ι)
    (hM : N * (T.card * n).factorial ∣ M) {P : ι → MvPolynomial (auxDef_246 (Fin g) N) ℂ}
    (hP : ∀ b ∈ T, (P b).IsHomogeneous n ∧ ∃ a, eval (aux_sym_296 N Ω a) (P b) ≠ 0) :
    ∃ l, ∀ b ∈ T, eval (aux_sym_296 N Ω (aux_decl_185 M l)) (P b) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ :=
    aux_lem_4284 g N M (T.card * n) 1 Ω (T.image fun b => rename (Prod.mk 0) (P b)) h hN M₀ hM
    ((Finset.sum_image_le_of_nonneg fun _ _ =>
      Nat.zero_le _).trans ((Finset.sum_le_card_nsmul _ _ n fun b hb =>
      (hP b hb).1.rename_isHomogeneous.totalDegree_le).trans_eq (smul_eq_mul ..)))
    fun H hH => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨hom, a, ha⟩ := hP b hb
      refine ⟨⟨fun _ => n, fun d hd => funext fun j => ?_⟩, fun _ => a, by rwa [eval_rename]⟩
      rw [← hom.rename_isHomogeneous hd]
      simp [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply, eq_iff_true_of_subsingleton]
  refine ⟨l 0, fun b hb => ?_⟩
  have := hl _ (Finset.mem_image_of_mem _ hb)
  rwa [eval_rename] at this

private theorem eval_eq_zero_of_mvpoly_complex_lem_10 (h : AuxNs628 Ω) {n : ℕ}
    {Q : MvPolynomial (auxDef_246 (Fin g) 2) ℂ} (hQ : Q.IsHomogeneous n)
    (k : ∀ a, eval (aux_sym_296 2 Ω a) Q = 0) (w : Fin g → ℂ) :
      eval (matrixComplexDef_132 2 Ω w) Q = 0 := by
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
  obtain ⟨c, c₀, hc⟩ := complex_ne_zero_lem_64 h a
  simpa [hc, eval_eq_lem_43 hQ, c₀] using k ((2 : ℝ) • a)

theorem linear_map_complex_iff_of_number_field_lem_2 {L : Type} [Field L] [NumberField L] (z : AuxNs4635 g M L) (M₀ : M ≠ 0)
    (hM : auxDef_8533 g ∣ M)
    (h : AuxNs628 Ω') {κ : ℂ} (k : aux_sym_1156 M z.Ω = κ • aux_sym_1156 M Ω') :
    ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ auxDef_170 Ω' ↔ v ∈ auxDef_170 z.Ω) ∧
      ∀ w, ∃ a : ℂ, matrixComplexDef_132 2 z.Ω w = a • matrixComplexDef_132 2 Ω' (T w) := by
  have h_step_54887 := z.aux_sym_5808
  have level {n : ℕ} (hn : n ≤ (4 ^ g + 1) * auxDef_10764 g 2) : 2 * n.factorial ∣ M :=
    (mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hn)).trans hM
  have aux_sym_1626 := eq_of_complex_lem_319 h_step_54887 h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) k
  have aux_sym_6518 : κ ≠ 0 := fun q => aux_ne_zero_lem_1156 h_step_54887 even_two two_ne_zero _ (by rw [aux_sym_1626 0, q, zero_smul])
  have aux_sym_8482 (l) :
    ∃ a, (2 : ℝ) • a = aux_decl_185 M l ∧ ∃ c : ℂ,
    matrixComplexDef_132 2 z.Ω (matrixComplexDef_131 z.Ω a) = c • matrixComplexDef_132 2 Ω'
    (matrixComplexDef_131 Ω' a) ∧
      (l = 0 → a = 0) := by
    obtain ⟨c, c₀, hc⟩ := complex_ne_zero_lem_64 h_step_54887 ((2 : ℝ)⁻¹ • aux_decl_185 M l)
    obtain ⟨c', -, hc'⟩ := complex_ne_zero_lem_64 h ((2 : ℝ)⁻¹ • aux_decl_185 M l)
    rw [smul_inv_smul₀ two_ne_zero] at hc hc'
    refine ⟨_, smul_inv_smul₀ two_ne_zero _, c⁻¹ * (κ * c'), ?_, fun q => by
      simp [q, aux_decl_185, aux_eq_zero_lem_1519]⟩
    rw [mul_smul, mul_smul, ← hc', ← aux_sym_1626, hc, inv_smul_smul₀ c₀]
  obtain ⟨e, d, ρ, hd, free, -, hρ⟩ :=
    aux_lem_12973 aux_lem_20555 aux_lem_23505 aux_lem_4284 g 2 M L z even_two
    (aux_lem_5712 g) M₀ (level (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : Function.Injective e := fun s t q => X_injective (R := ℂ) (sub_eq_zero.1
    (free _ 1 ((isHomogeneous_X ℂ s).sub (isHomogeneous_X ℂ t)) fun a => by simp [q]))
  let Q (b : auxDef_246 (Fin g) 2) : MvPolynomial (auxDef_246 (Fin g) 2) ℂ :=
    ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b e)
  have hom (b) : (Q b).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
      isHomogeneous_X ℂ ((m j).elim b e)) _
  classical
  obtain ⟨l, hl⟩ := aux_ne_zero_lem_225 (n := d - 1) h_step_54887 even_two M₀ {b | b ∉ Set.range e}
    (level (Nat.mul_le_mul ((Finset.card_le_univ _).trans (by
      simp [← mul_pow])) (d.sub_le 1 |>.trans hd)))
    (P := fun b => pderiv b (Q b)) fun b hb => ⟨(hom b).pderiv, (hρ b (Finset.mem_filter.1 hb).2).2⟩
  obtain ⟨a, ha, c, hc, -⟩ := aux_sym_8482 l
  obtain ⟨a₀, -, c₀, hc₀, zero⟩ := aux_sym_8482 0
  have aux_sym_3679 := (aux_lem_27088 h_step_54887).complex_eventually_eq_of_mvpoly_lem_2
    (aux_lem_27088 h) he (d := d) (Q := Q) hc fun b hb => by
    refine ⟨hom b, fun i hi => ?_, eval_eq_zero_of_mvpoly_complex_lem_10 h_step_54887 (hom b) (hρ b hb).1,
      eval_eq_zero_of_mvpoly_complex_lem_10 h (hom b) fun a => ?_, ?_⟩
    · rw [show Q b = rename (·.elim b e) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) by simp [Q]] at hi
      obtain ⟨_ | o, -, rfl⟩ := mem_vars_rename _ _ hi
      exacts [Or.inl rfl, Or.inr ⟨o, rfl⟩]
    · have := AuxNs401.sum_prod_eq_zero_of_complex_lem aux_lem_4284 h even_two M₀
        (level (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (fun o =>
          o.elim b e) (fun m => z.i (ρ b m))
        (fun l => by
          have q : eval _ (Q b) = 0 := (hρ b hb).1 (aux_decl_185 M l)
          rw [aux_sym_1626, eval_eq_lem_43 (hom b),
            mul_eq_zero_iff_left (pow_ne_zero _ aux_sym_6518)] at q
          simpa [Q] using q) a
      simpa [Q] using this
    · obtain ⟨t, -, ht⟩ := complex_ne_zero_lem_64 h_step_54887 a
      have := hl b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      rw [← ha, ht, eval_eq_lem_43 (hom b).pderiv] at this
      exact right_ne_zero_of_mul this
  exact (aux_lem_27088 h_step_54887).aux_lem_8023 (aux_lem_27088 h)
    ((aux_lem_27088 h_step_54887).aux_sym_10355 (aux_lem_27088 h) aux_sym_3679) ⟨c₀, by
      have origin (W : Matrix (Fin g) (Fin g) ℂ) : matrixComplexDef_131 W 0 = 0 := by
        funext i
        simp [matrixComplexDef_131, complexDef_592, mulVec, dotProduct]
      rwa [zero rfl, origin, origin] at hc₀⟩

theorem aux_lem_21714 {L : Type} [Field L] [NumberField L] (z : AuxNs4635 g M L) (M₀ : M ≠ 0)
    (hM : auxDef_8533 g ∣ M)
    (h : AuxNs628 Ω') {κ : ℂ} (k : aux_sym_1156 M z.Ω = κ • aux_sym_1156 M Ω') :
      linearMapComplexDef_27 (auxDef_170 z.Ω) (auxDef_170 Ω') :=
  (linear_map_complex_iff_of_number_field_lem_2 z M₀ hM h k).imp fun _ hT => hT.1

end AuxNs4304

end

section

open aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Module Height

variable {g M H k : ℕ} {Λ Λ' h_step_23841 : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}

open Polynomial in
theorem finset_sum_lem_13 (R : List (List ℤ)) : ∃ Z : Finset ℂ, Z.card ≤ (R.map List.length).sum ∧
    ∀ x : ℂ, ∀ l ∈ R, (∃ a ∈ l, a ≠ 0) → l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0 → x ∈ Z := by
  classical
  have one (l : List ℤ) : ∃ P : ℂ[X], P.natDegree ≤ l.length ∧ (P = 0 → ∀ a ∈ l, a = 0) ∧
      ∀ x, P.eval x = l.foldr (fun (a : ℤ) s => a + x * s) 0 := by
    induction l with
    | nil => exact ⟨0, le_rfl, by simp, by simp⟩
    | cons a l ih =>
      obtain ⟨P, d, z, e⟩ := ih
      refine ⟨C (a : ℂ) + X * P, ?_, fun o => ?_, fun x => by simp [e]⟩
      · rw [natDegree_C_add, List.length_cons, add_comm]
        exact natDegree_mul_le.trans (add_le_add natDegree_X_le d)
      · obtain rfl : a = 0 := by simpa using congrArg (eval 0) o
        exact List.forall_mem_cons.2 ⟨rfl, z (by simpa using o)⟩
  induction R with
  | nil => exact ⟨∅, le_rfl, by simp⟩
  | cons l R ih =>
    obtain ⟨Z, c, m⟩ := ih
    obtain ⟨P, d, z, e⟩ := one l
    refine ⟨P.roots.toFinset ∪ Z, (Finset.card_union_le _ _).trans (add_le_add
      ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans d)) c), fun x =>
        List.forall_mem_cons.2
        ⟨fun ⟨a, h, o⟩ r => ?_, fun l h o r => Finset.mem_union_right _ (m x l h o r)⟩⟩
    exact Finset.mem_union_left _ (Multiset.mem_toFinset.2 ((mem_roots fun q =>
      o (z q a h)).2 ((e x).trans r)))

theorem number_field_matrix_le_lem_8 (M₀ : M ≠ 0) (h_step_21241 : 8 ∣ M) (level : auxDef_8533 g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ),
      S.card ≤ ((listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map
      List.length).sum ^ (M ^ g * M ^ g * (M ^ g * M ^ g)) ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : AuxNs4635 g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S,
        linearMapComplexDef_27 (auxDef_170 z.Ω) (auxDef_170 Ω) := by
  classical
  obtain ⟨Z, c, m⟩ := finset_sum_lem_13 (listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  let code (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // AuxNs628 Ω})
    (b : auxDef_246 (Fin g) M × auxDef_246 (Fin g) M) :=
    aux_sym_1156 M Ω.1 b.1 / aux_sym_1156 M Ω.1 b.2
  refine ⟨(Fintype.piFinset fun _ => Z).image fun x => if h : ∃ Ω,
    code Ω = x then h.choose.1 else 0,
    Finset.card_image_le.trans ?_, fun L _ _ z hd hy => ?_⟩
  · simpa using Nat.pow_le_pow_left c _
  have h : ∃ Ω, code Ω = code ⟨_, z.aux_sym_5808⟩ := ⟨_, rfl⟩
  refine ⟨h.choose.1, Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun b => ?_, dite_eq_left h⟩,
    ?_⟩
  · obtain ⟨κ, aux_sym_6518, e⟩ := z.aux_sym_8965
    obtain ⟨l, a, o, r⟩ := ne_zero_of_finrank_ring_hom_lem z.i hd ((aux_le_lem_8101 z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [code, e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ aux_sym_6518,
      Function.comp_apply] using r
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (aux_ne_zero_lem_1156 z.aux_sym_5808 (even_iff_two_dvd.2 (.trans (by decide) h_step_21241)) M₀ 0)
  replace hb : aux_sym_1156 M z.Ω b ≠ 0 := fun q => hb (by
    rw [aux_eq_lem_15779 z.aux_sym_5808, aux_decl_655, zero_add, show matrixComplexDef_110 _ _ = 0 from q,
      mul_zero, Pi.zero_apply])
  refine aux_lem_21714 z M₀ level h.choose.2 (κ := aux_sym_1156 M z.Ω b / aux_sym_1156 M h.choose.1 b) (funext fun a =>
    ?_)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun h.choose_spec (a,
    b),
    div_mul_cancel₀ _ hb]

end AuxNs4304

end
