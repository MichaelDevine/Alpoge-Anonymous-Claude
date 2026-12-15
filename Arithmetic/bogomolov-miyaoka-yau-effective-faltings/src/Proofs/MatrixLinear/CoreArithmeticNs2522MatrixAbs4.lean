import Proofs.CoreArithmetic.CoreArithmeticNs2522Matrix804Part2
import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixStruct36

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ}

def matrixAbsDef_4 (e : Bool) (x : Fin g → ℂ) : PolynomialRingsStruct196 g → ℂ
  | .inl (.inl e') => if e' = e then 1 else 0
  | .inl (.inr j) => if e then x j else 0
  | .inr p => x p.1.1 * x p.1.2

noncomputable def matrixDef_430 (e : Bool) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g →
    ℂ) (b : MatrixStruct42 (Fin g))
    (t : PolynomialRingsStruct196 g) : ℂ :=
  ∑' l, matrixAbsDef_4 e (IsIdealCardAbsExistsPred b l) t * (wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ z)) * term Ω b l)

def CoreArithmeticNs3920 (c : ℂ) (B : Matrix (PolynomialRingsStruct196 g) (PolynomialRingsStruct196 g) ℂ) : Prop :=
  ∃ X A Y Z, B = fromBlocks (fromBlocks 1 X 0 A) Y 0 Z ∧ A.det ^ 4 = c ^ 8 ∧
    Z.det ^ 4 = c ^ (8 * (g + 1))

@[ext] structure CoreArithmeticNs1942 (g M : ℕ) where
  left : CoreArithmeticStruct10 (Fin g) M → CoreArithmeticStruct10 (Fin g) M
  right : CoreArithmeticStruct10 (Fin g) M → CoreArithmeticStruct10 (Fin g) M
  phase : PolynomialRingsStruct48 g M → ℂ
  surj_fld : Function.Surjective left
  surj_fld_2 : Function.Surjective right
  combinatorics_graph_eq_lem_258 : ∀ r, phase r ^ (4 * M ^ 2) = 1
  IsAbsExistsPred210 : ∀ χ, PolynomialRingsNs452 χ → PolynomialRingsNs452 (left ∘ χ)

namespace CoreArithmeticNs1942

variable (s : CoreArithmeticNs1942 g M)

noncomputable def polynomial_rings_eq_lem_4394 (P : MatrixStruct36 g) (r : PolynomialRingsStruct48 g M) : PolynomialRingsStruct196 g → ℂ :=
  s.phase r • derivAbsDef_20 M P (r.map s.left s.right)

def CoreArithmeticNs3430 (c d : ℂ) (P Q : MatrixStruct36 g) : Prop := ∃ B, CoreArithmeticNs3920 c B ∧
  ∀ r, derivAbsDef_20 M P r = (if r.isRight then d else c) • s.polynomial_rings_eq_lem_4394 Q r ᵥ* B

def CoreArithmeticNs3616 (P Q : MatrixStruct36 g) : Prop := ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ s.CoreArithmeticNs3430 c d P Q

def CoreArithmeticNs44 : Prop :=
  (∀ P, ComplexAnalyticNs12 P.1 → ∃ Q, ComplexAnalyticNs12 Q.1 ∧ s.CoreArithmeticNs3616 P Q) ∧ ∀ Q, ComplexAnalyticNs12 Q.1 →
    ∃ P, ComplexAnalyticNs12 P.1 ∧ s.CoreArithmeticNs3616 P Q

end CoreArithmeticNs1942

noncomputable def sumDef_88 (P : MatrixStruct36 g) (x : Fin g → ℝ) : ℝ :=
  matrixMatrixDef_162 P.1 x + 2 * ∑ i, x i * (P.2 i).im

structure CoreArithmeticNs3140 (M : ℕ) (P : MatrixStruct36 g) : Prop where
  reduced : CombinatoricsGraphNs10 P.1
  abs_le_fld_4 : ∀ i, |(P.2 i).re| ≤ 1
  nonneg : ∀ l : Fin g → ℤ, 0 ≤ sumDef_88 P fun i => l i / M

structure MatrixLinearNs1794 (M R : ℕ) (P : MatrixStruct36 g) : Prop where
  val_fld_1818 : MatrixLinearNs242 (1 / R) P.1
  le : ∀ l : Fin g → ℤ, (∑ i, ((l i : ℝ) / M) ^ 2) / R - R ≤ sumDef_88 P fun i => l i / M

noncomputable def coreArithmeticDef_1602 (M : ℕ) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : MatrixStruct36 g :=
  (matrixSumDef M (ξ ∘ .inl) + diagonal fun i => M ^ 2 * ξ (.inr i), fun i => M ^ 2 * ξ (.inr i))

noncomputable def coreArithmeticDef_618 (g M : ℕ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim 0 fun _ => M ^ 2)

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ}

theorem matrix_linear_eq_lem_13794 (ξ v : Sym2 (Fin g) ⊕ Fin g → ℂ) (t : ℂ) :
    coreArithmeticDef_1602 M (ξ + t • v) = coreArithmeticDef_1602 M ξ + t • coreArithmeticDef_1602 M v := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change matrixSumDef M (ξ ∘ .inl + t • v ∘ .inl) + _ = _
    rw [matrix_lt_lem_158]
    ext i j
    simp only [coreArithmeticDef_1602, Prod.fst_add, Prod.smul_fst, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp only [coreArithmeticDef_1602, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem matrix_linear_eq_lem_6302 (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : (coreArithmeticDef_1602 M ξ).1.IsSymm := by
  exact (matrix_linear_eq_lem_8514 _).add (isSymm_diagonal _)

private noncomputable def matrixLinearDef_1118 (g M : ℕ) :
    (Sym2 (Fin g) ⊕ Fin g → ℂ) →ₗ[ℂ] MatrixStruct36 g where
  toFun := coreArithmeticDef_1602 M
  map_add' ξ v := by simpa using matrix_linear_eq_lem_13794 ξ v 1
  map_smul' t v := by
    have h0 : coreArithmeticDef_1602 M (0 : Sym2 (Fin g) ⊕ Fin g → ℂ) = 0 := by
      ext <;> simp [coreArithmeticDef_1602, matrixSumDef]
    simpa [h0] using matrix_linear_eq_lem_13794 (M := M) 0 v t

private theorem matrix_linear_ne_zero_lem_698 :
    ComplexAnalyticNs12 (coreArithmeticDef_1602 M ξ).1 ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < matrixMatrixDef_162 (coreArithmeticDef_1602 M ξ).1 x := by
  refine ⟨fun h x hx => by
    simpa [matrixMatrixDef_162] using h.2.dotProduct_mulVec_pos hx, fun h => ⟨matrix_linear_eq_lem_6302 ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa [matrixMatrixDef_162] using h x hx
  exact isHermitian_iff_isSymm.2 ((matrix_linear_eq_lem_6302 ξ).map _)

private theorem sum_eq_lem_1356 (t : ℂ) (x : Fin g → ℝ) :
    matrixMatrixDef_162 (coreArithmeticDef_1602 M fun j => ξ j + t).1 x = matrixMatrixDef_162 (coreArithmeticDef_1602 M ξ).1 x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x))) := by
  have e : (coreArithmeticDef_1602 M fun j => ξ j + t).1.map Complex.im = (coreArithmeticDef_1602 M ξ).1.map Complex.im
    +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 3) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [coreArithmeticDef_1602, matrixSumDef, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply,
      diagonal_apply, Function.comp_apply, smul_eq_mul, hM, Complex.add_im, Complex.im_ofReal_mul,
      Finset.sum_add_distrib]
    split_ifs
    · rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [matrixMatrixDef_162, matrixMatrixDef_162, e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add,
    dotProduct_smul, dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

private theorem sum_eq_lem_1306 (t : ℂ) (x : Fin g → ℝ) :
    sumDef_88 (coreArithmeticDef_1602 M fun j => ξ j + t) x = sumDef_88 (coreArithmeticDef_1602 M ξ) x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i)) := by
  have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [sumDef_88, sumDef_88, sum_eq_lem_1356]
  simp only [coreArithmeticDef_1602, hM, Complex.im_ofReal_mul, Complex.add_im, mul_add,
    Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

theorem matrix_linear_eq_zero_lem_52 (hM : M ≠ 0) (h : coreArithmeticDef_1602 M ξ = 0) : ξ = 0 := by
  have h2 : ∀ i, ξ (.inr i) = 0 :=
    fun i => by simpa [coreArithmeticDef_1602, hM] using congrFun (congrArg Prod.snd h) i
  have h1 : matrixSumDef M (ξ ∘ .inl) = 0 := by simpa [coreArithmeticDef_1602, h2] using congrArg Prod.fst h
  funext j
  rcases j with j | i
  · exact congrFun (matrix_linear_ne_zero_lem_468 hM h1) j
  · exact h2 i

theorem matrix_linear_exists_lem_762 (hM : M ≠ 0) {P : MatrixStruct36 g} (h : P.1.IsSymm) :
    ∃ ξ, coreArithmeticDef_1602 M ξ = P := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  obtain ⟨η, hη⟩ := matrix_linear_exists_of_matrix_lem_44 hM (h.sub (isSymm_diagonal P.2))
  refine ⟨Sum.elim η fun i => P.2 i / M ^ 2, ?_⟩
  simp only [coreArithmeticDef_1602, Sum.elim_comp_inl, Sum.elim_inr, mul_div_cancel₀ _ hM', hη,
    sub_add_cancel]

theorem cont_abs_eq_lem_10 :
    IsOpen {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | ComplexAnalyticNs12 (coreArithmeticDef_1602 M ξ).1} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) =>
    matrixMatrixDef_162 (coreArithmeticDef_1602 M z.1).1 z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) =>
      (coreArithmeticDef_1602 M z.1).1 :=
      ((matrixLinearDef_1118 g M).continuous_of_finiteDimensional.comp continuous_fst).fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec
      continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < matrixMatrixDef_162 (coreArithmeticDef_1602 M η).1 x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (matrix_linear_ne_zero_lem_698.1 h x (by
        rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine matrix_linear_ne_zero_lem_698.2 fun x hx => ?_
  have abelianHeightsDef_526 : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [matrixMatrixDef_162, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left abelianHeightsDef_526).1 ((mul_pos_iff_of_pos_left abelianHeightsDef_526).1 h3)

theorem convex_abs_eq_lem :
    IsPreconnected {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | ComplexAnalyticNs12 (coreArithmeticDef_1602 M ξ).1} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => matrix_linear_ne_zero_lem_698.2 fun x hx => ?_
  have e : (coreArithmeticDef_1602 M (a • ξ + b • η)).1.map Complex.im =
      a • (coreArithmeticDef_1602 M ξ).1.map Complex.im + b • (coreArithmeticDef_1602 M η).1.map Complex.im := by
    have e1 : coreArithmeticDef_1602 M (a • ξ + b • η) = (a : ℂ) • coreArithmeticDef_1602 M ξ +
      (b : ℂ) • coreArithmeticDef_1602 M η := by
      have := (matrixLinearDef_1118 g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [matrixMatrixDef_162, e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (matrix_linear_ne_zero_lem_698.1 hξ x hx) (matrix_linear_ne_zero_lem_698.1 hη x hx) ha hb
    hab

theorem compact_abs_mem_lem (hM : M ≠ 0) {K : Set (MatrixStruct36 g)} (hK : IsCompact K) :
    IsCompact {ξ | coreArithmeticDef_1602 M ξ ∈ K} := by
  exact ((matrixLinearDef_1118 g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => matrix_linear_eq_zero_lem_52 hM h)).isCompact_preimage hK

theorem matrix_linear_eq_lem_12110 (h : ComplexAnalyticNs12 (coreArithmeticDef_1602 M ξ).1) {t : ℂ} (ht : 0 ≤ t.im) :
    ComplexAnalyticNs12 (coreArithmeticDef_1602 M fun j => ξ j + t).1 := by
  refine matrix_linear_ne_zero_lem_698.2 fun x hx => ?_
  rw [sum_eq_lem_1356]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (matrix_linear_ne_zero_lem_698.1 h x hx) (by positivity)

theorem MatrixLinearNs1794.sumDef_8 {R : ℕ} (hR : R ≠ 0) (h : MatrixLinearNs1794 M R (coreArithmeticDef_1602 M ξ)) :
    ComplexAnalyticNs12 (coreArithmeticDef_1602 M ξ).1 := by
  have hR' : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hR))
  refine matrix_linear_ne_zero_lem_698.2 fun x hx => lt_of_lt_of_le (mul_pos hR' ?_) (h.val_fld_1818 x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem MatrixLinearNs1794.convex_measure_eventually_lem_2 {R : ℕ} (hR : R ≠ 0) {P : MatrixStruct36 g} (h : MatrixLinearNs1794 M R P) :
    MatrixLinearNs1794 M (2 * R) P := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  refine ⟨fun x => le_trans ?_ (h.val_fld_1818 x), fun l => le_trans ?_ (h.le l)⟩
  · have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    push_cast
    gcongr
    linarith
  · push_cast
    gcongr <;> linarith

theorem MatrixLinearNs1794.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (4 * g + 8) * R ≤ B)
    (h : MatrixLinearNs1794 M R (coreArithmeticDef_1602 M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : MatrixLinearNs1794 M (2 * R) (coreArithmeticDef_1602 M fun j => ξ j + t) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hR)
  have hR' : (0 : ℝ) < R := one_pos.trans_le hR1
  have h3 : (M : ℝ) ^ 2 / B ≤ 1 / ((4 * g + 8) * R) := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp only [Nat.cast_zero, div_zero]
      positivity
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) (by positivity), one_mul, ← mul_assoc]
      exact_mod_cast hB
  have h4 : ∀ {s q c : ℝ}, 0 ≤ s → 0 ≤ c → q ≤ (2 * g + 4) * (s + c) →
      -((s + c) / (2 * R)) ≤ t.im * (M ^ 2 * q) := fun {s q c} hs hc hq => by
    have h5 : (M : ℝ) ^ 2 / B * q ≤ (s + c) / (2 * R) :=
      calc _ ≤ (M : ℝ) ^ 2 / B * ((2 * g + 4) * (s + c)) := by gcongr
        _ ≤ 1 / ((4 * g + 8) * R) * ((2 * g + 4) * (s + c)) := by gcongr
        _ = _ := by
          field_simp
          ring
    rw [ht]
    calc _ ≤ -((M : ℝ) ^ 2 / B * q) := neg_le_neg h5
      _ = _ := by ring
  have h1 : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ x :=
    fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : ∀ x : Fin g → ℝ, (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := fun x => by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h_le_hyp_1738 : ∀ s : ℝ, s / R = s / (2 * R) + s / (2 * R) := fun s => by
    field_simp
    ring
  refine ⟨fun x => ?_, fun l => ?_⟩
  · have core_arithmetic_eq_lem_23628 := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x)) (h1 x) le_rfl (by
      linarith [h1 x, h2 x])
    have h7 : 1 / (R : ℝ) * (x ⬝ᵥ x) ≤ matrixMatrixDef_162 (coreArithmeticDef_1602 M ξ).1 x := h.val_fld_1818 x
    change _ ≤ matrixMatrixDef_162 _ x
    rw [sum_eq_lem_1356]
    rw [one_div_mul_eq_div, h_le_hyp_1738] at h7
    rw [add_zero] at core_arithmetic_eq_lem_23628
    rw [one_div_mul_eq_div]
    push_cast
    linarith
  · have h7 := h.le l
    generalize hx : (fun i => (l i : ℝ) / M) = x at h7 ⊢
    have e : ∑ i, ((l i : ℝ) / M) ^ 2 = x ⬝ᵥ x := by simp [← hx, dotProduct, sq]
    have h_dvd_hyp_98 : 2 * ∑ i, x i ≤ x ⬝ᵥ x + g := by
      have : ∑ i, 2 * x i ≤ ∑ i, (x i * x i + 1) := Finset.sum_le_sum fun i _ => by
        nlinarith [sq_nonneg (x i - 1)]
      simpa [← Finset.mul_sum, Finset.sum_add_distrib, dotProduct] using this
    have core_arithmetic_eq_lem_23628 := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i) (h1 x) zero_le_one
      (by linarith [h2 x, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
    have h_eq_hyp_32 : 1 / (2 * (R : ℝ)) ≤ R := (div_le_one (by positivity)).2 (by linarith) |>.trans hR1
    rw [e, h_le_hyp_1738] at h7
    rw [add_div] at core_arithmetic_eq_lem_23628
    rw [e, sum_eq_lem_1306]
    push_cast
    linarith

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixStruct36 g} {s : CoreArithmeticNs1942 g M}
    {c d : ℂ}

private theorem det_eq_of_matrix_lem_136 (X : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (of fun j k : Option (Fin g) => j.elim (k.elim 1 X) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} (Fin g))]
  convert det_fromBlocks_zero₁₂ A (of fun (_ : PUnit.{1}) k => X k) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem CoreArithmeticNs1942.CoreArithmeticNs3430.value_2 (h : s.CoreArithmeticNs3430 c d P Q) (r : PolynomialRingsStruct48 g M)
    (e : Bool) :
    derivAbsDef_20 M P r (.inl (.inl e)) = (if r.isRight then d else c) * s.polynomial_rings_eq_lem_4394 Q r (.inl (.inl e)) := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, -, -⟩, h⟩ := h
  rw [h r, Pi.smul_apply, smul_eq_mul]
  congr 1
  cases e <;> simp [vecMul, dotProduct, Fintype.sum_sum_type]

theorem CoreArithmeticNs1942.CoreArithmeticNs3430.abs_le_lem_6 (h : s.CoreArithmeticNs3430 c d P Q) (f : Option (Fin g) →
    CoreArithmeticStruct10 (Fin g) M) :
    detDef_32 M f P ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) *
      (of fun i t : Option (Fin g) =>
        s.polynomial_rings_eq_lem_4394 Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det ^ 4 := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, hA, -⟩, h⟩ := h
  have e : (of fun i t : Option (Fin g) =>
    derivAbsDef_20 M P (.inr (f i)) (.inl (t.elim (.inl true) .inr))) =
      d • ((of fun i t : Option (Fin g) => s.polynomial_rings_eq_lem_4394 Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))) *
        of fun j k : Option (Fin g) => j.elim (k.elim 1 (X true)) fun j => k.elim 0 (A j)) := by
    ext i t
    have zero : s.polynomial_rings_eq_lem_4394 Q (.inr (f i)) (.inl (.inl false)) = 0 := by
      simp [CoreArithmeticNs1942.polynomial_rings_eq_lem_4394, derivAbsDef_20]
    rw [of_apply, h]
    cases t <;> simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply,
      Fintype.sum_option, zero]
  rw [detDef_32, e, det_smul, det_mul, det_eq_of_matrix_lem_136, mul_pow, mul_pow, hA,
    Fintype.card_option, Fintype.card_fin]
  ring

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixStruct36 g}

private theorem sum_eq_lem_2024 (h : Ω.IsSymm) (v x : Fin g → ℝ) :
    matrixMatrixDef_162 Ω (v + x) = matrixMatrixDef_162 Ω v + 2 * ∑ j, x j * (Ω.map im *ᵥ v) j + matrixMatrixDef_162 Ω x := by
  have hs : v ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [matrixMatrixDef_162, mulVec_add, add_dotProduct, dotProduct_add, hs]
  rw [two_mul, dotProduct.eq_1 x (Ω.map im *ᵥ v)]
  ring

private theorem CombinatoricsGraphNs10.abs_le_lem_714 (h : CombinatoricsGraphNs10 Ω) {v : Fin g → ℝ} {r : ℝ} (core_arithmetic_eq_lem_15176 : ∀ i,
    |v i| ≤ r) (j : Fin g) :
    |(Ω.map im *ᵥ v) j| ≤ g ^ 2 * r * (Ω j j).im := by
  rw [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (g * (Ω j j).im * r) fun i _ => ?_).trans_eq ?_)
  · have h₁ : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    rw [abs_mul, map_apply, ← h.symm.apply j i]
    exact mul_le_mul h₁ (core_arithmetic_eq_lem_15176 i) (abs_nonneg _) ((abs_nonneg _).trans h₁)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

private theorem combinatorics_graph_exists_lem_92 {L : ℝ} (hL : 1 ≤ L) (u : Fin g → ℝ) :
    ∃ k ≤ g, ∀ i, L ^ k < u i → L ^ (k + 1) < u i := by
  by_contra! n
  choose f h₁ h₂ using fun k : Fin (g + 1) => n k (Nat.lt_succ_iff.1 k.2)
  have key (k k' : Fin (g + 1)) (e : f k = f k') : k ≤ k' := not_lt.1 fun l =>
    ((h₁ k).trans_le (e ▸ h₂ k')).not_ge (pow_le_pow_right₀ hL l)
  simpa using Fintype.card_le_of_injective f fun k k' e =>
    le_antisymm (key k k' e) (key k' k e.symm)

theorem abs_sum_le_of_matrix_lem_20 (g : ℕ) : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs10 Ω → ∀ u : Fin g → ℝ,
    ∃ n : Fin g → ℤ,
    (∀ i, |u i - n i| ≤ (4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ∧
      (matrixMatrixDef_162 Ω fun i => u i - n i) + (∑ i,
        (n i : ℝ) ^ 2) / (4 * (g + 1).factorial) ≤ matrixMatrixDef_162 Ω u := by
  let K : ℝ := (g + 1).factorial
  have K₀ : 0 < K := Nat.cast_pos.2 (g + 1).factorial_pos
  have L₁ : 1 ≤ 4 * K * g ^ 2 + 1 := le_add_of_nonneg_left (by positivity)
  intro Ω h u
  obtain ⟨k, hk, hu⟩ := combinatorics_graph_exists_lem_92 L₁ fun i => |u i|
  have r₁ := one_le_pow₀ (n := k) L₁
  have r₂ := pow_le_pow_right₀ L₁ hk
  simp only [pow_succ _ k] at hu
  generalize (4 * K * g ^ 2 + 1) ^ k = r at hu r₁ r₂
  let n : Fin g → ℤ := fun i => if r < |u i| then ⌊u i⌋ else 0
  have hn (i) : |u i - n i| ≤ r ∧ 4 * K * g ^ 2 * r * |(n i : ℝ)| ≤ (n i : ℝ) ^ 2 := by
    simp only [n]
    split_ifs with c
    · have e : |u i - ⌊u i⌋| ≤ 1 := Int.abs_fract.trans_le (Int.fract_lt_one _).le
      have e' := (abs_sub_abs_le_abs_sub _ _).trans e
      refine ⟨e.trans r₁, ?_⟩
      rw [← sq_abs (⌊u i⌋ : ℝ), sq |_|]
      exact mul_le_mul_of_nonneg_right (by linarith [hu i c]) (abs_nonneg _)
    · simpa using c
  refine ⟨n, fun i => (hn i).1.trans r₂, ?_⟩
  have e := sum_eq_lem_2024 h.symm (fun i => u i - n i) fun i => n i
  rw [show ((fun i => u i - n i) + fun i => (n i : ℝ)) = u from funext fun i =>
    sub_add_cancel _ _] at e
  have form : ∑ i, (Ω i i).im * (n i : ℝ) ^ 2 ≤ K * matrixMatrixDef_162 Ω fun i => n i := h.hermite.form _
  have det_eq_lem_278 : ∑ i, (n i : ℝ) ^ 2 ≤ 2 * ∑ i, (Ω i i).im * (n i : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [h.core_arithmetic_ne_zero_lem_442 i, sq_nonneg (n i : ℝ)]
  have cross : -∑ i, (Ω i i).im * (n i : ℝ) ^ 2 ≤ 4 * K * ∑ j, n j * (Ω.map im *ᵥ fun i =>
    u i - n i) j := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have a := mul_le_mul_of_nonneg_left (h.abs_le_lem_714 (fun i => (hn i).1) j)
      (abs_nonneg (n j : ℝ))
    have b := mul_le_mul_of_nonneg_left (hn j).2 (le_trans (by norm_num) (h.core_arithmetic_ne_zero_lem_442 j))
    rw [← abs_mul] at a
    have c := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans a) (show 0 ≤ 4 * K by positivity)
    linarith
  rw [e, add_assoc, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  change _ ≤ _ * (4 * K)
  linarith

theorem combinatorics_graph_prop_lem_648 (g : ℕ) : IsCombinatoricsGraphNeZeroPred8 g ≠ 0 ∧
    ∀ M ≠ 0, ∀ P : MatrixStruct36 g, CoreArithmeticNs3140 M P → MatrixLinearNs1794 M (IsCombinatoricsGraphNeZeroPred8 g) P := by
  have hρ := abs_sum_le_of_matrix_lem_20 g
  have hR : 8 * ((g + 1).factorial : ℝ) + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2 ≤
    IsCombinatoricsGraphNeZeroPred8 g := by
    exact_mod_cast le_rfl
  generalize ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g : ℝ) = ρ at hρ hR
  generalize IsCombinatoricsGraphNeZeroPred8 g = R at hR ⊢
  let K : ℝ := (g + 1).factorial
  have K₁ : 1 ≤ K := Nat.one_le_cast.2 (g + 1).factorial_pos
  change 8 * K + _ ≤ _ at hR
  have ρ₀ : 0 ≤ 8 * g * ρ ^ 2 := by positivity
  have R₀ : (0 : ℝ) < R := by linarith
  refine ⟨(Nat.cast_pos.1 R₀).ne', fun M hM P h => ⟨fun x => ?_, fun l => ?_⟩⟩
  · have a := h.reduced.InjSurjStruct x
    have b : 0 ≤ matrixMatrixDef_162 P.1 x := h.reduced.absDef_314.2.posSemidef.dotProduct_mulVec_nonneg x
    push_cast at a
    rw [one_div, inv_mul_le_iff₀ R₀, dotProduct]
    simp only [← sq]
    exact a.trans (mul_le_mul_of_nonneg_right (by linarith) b)
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨a, ha⟩ := mulVec_surjective_iff_isUnit.2 h.reduced.absDef_314.2.isUnit fun i => (P.2 i).im
  have form (x) : sumDef_88 P x = matrixMatrixDef_162 P.1 (a + x) - matrixMatrixDef_162 P.1 a := by
    rw [sum_eq_lem_2024 h.reduced.symm, ha, sumDef_88]
    ring
  have abelian_heights_eq_lem_3072 (l : Fin g → ℤ) : ∃ n : Fin g → ℤ, (∀ i, |a i + l i / M - n i| ≤ ρ) ∧
      (∑ i, (n i : ℝ) ^ 2) / (4 * K) ≤ sumDef_88 P fun i => l i / M := by
    obtain ⟨n, h₁, h₂⟩ := hρ P.1 h.reduced (a + fun i => (l i : ℝ) / M)
    have h₃ := h.nonneg fun i => l i - M * n i
    rw [form, show (a + fun i => ((l i - M * n i : ℤ) : ℝ) / M) = fun i =>
      (a + fun i => (l i : ℝ) / M) i - n i by
      funext i
      simp only [Pi.add_apply]
      push_cast
      field_simp
      ring] at h₃
    exact ⟨n, h₁, by rw [form]; linarith⟩
  have small (i) : |a i| ≤ ρ := by
    obtain ⟨n, h₁, h₂⟩ := abelian_heights_eq_lem_3072 0
    have z : (n i : ℝ) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (by
        simpa [sumDef_88, matrixMatrixDef_162, dotProduct, div_le_iff₀ (show 0 < 4 * K by positivity)] using h₂)
    simpa [eq_zero_of_pow_eq_zero (le_antisymm z (sq_nonneg _))] using h₁ i
  obtain ⟨n, h₁, h₂⟩ := abelian_heights_eq_lem_3072 l
  have sum : ∑ i, ((l i : ℝ) / M) ^ 2 ≤ 2 * ∑ i, (n i : ℝ) ^ 2 + 8 * g * ρ ^ 2 := by
    calc _ ≤ ∑ i, (2 * (n i : ℝ) ^ 2 + 8 * ρ ^ 2) := Finset.sum_le_sum fun i _ => by
          have u := abs_le.1 (h₁ i)
          have v := abs_le.1 (small i)
          have w : ((l i : ℝ) / M - n i) ^ 2 ≤ (2 * ρ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          nlinarith [sq_nonneg ((l i : ℝ) / M - 2 * n i)]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin,
            nsmul_eq_mul]
          ring
  refine le_trans ?_ h₂
  have n₀ : 0 ≤ (∑ i, (n i : ℝ) ^ 2) / (4 * K) := by positivity
  have n₁ := div_mul_cancel₀ (∑ i, (n i : ℝ) ^ 2) (show 4 * K ≠ 0 by positivity)
  rw [sub_le_iff_le_add, div_le_iff₀ R₀]
  generalize (∑ i, (n i : ℝ) ^ 2) / (4 * K) = q at n₀ n₁
  nlinarith [mul_le_mul_of_nonneg_left (show 8 * K ≤ R by linarith) n₀]

theorem compact_le_lem (hM : M ≠ 0) (r : ℝ) : ∃ K : Set (MatrixStruct36 g), IsCompact K ∧
    (∀ P ∈ K, ComplexAnalyticNs12 P.1) ∧ ∀ P, CoreArithmeticNs3140 M P → matrixSumMatrixDef_2 P.1 ≤ r → P ∈ K := by
  refine ⟨_, (compact_abs_le_lem_2 g r).prod (isCompact_closedBall (0 : Fin g → ℂ) (1 + |r|)),
    fun P hP => hP.1.1.absDef_314, fun P h hr => ⟨⟨h.reduced, hr⟩, ?_⟩⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have key (ε : ℤ) : 0 ≤ ε * (P.1 i i).im * ε + 2 * (ε * (P.2 i).im) := by
    have e := h.nonneg (Pi.single i (ε * M))
    rw [show (fun j => ((Pi.single i (ε * M) : Fin g → ℤ) j : ℝ) / M) = Pi.single i (ε : ℝ) by
      funext j
      by_cases c : j = i <;> simp [c, M₀]] at e
    simpa [sumDef_88, matrixMatrixDef_162, Pi.single_apply] using e
  have h₁ := key 1
  have h₂ := key (-1)
  have h₃ : (P.1 i i).im ≤ r := (Finset.single_le_sum (f := fun i => (P.1 i i).im)
    (fun i _ => le_trans (by norm_num) (h.reduced.core_arithmetic_ne_zero_lem_442 i)) (Finset.mem_univ i)).trans hr
  have h₄ := h.reduced.core_arithmetic_ne_zero_lem_442 i
  have h₅ := le_abs_self r
  push_cast at h₁ h₂
  exact (norm_le_abs_re_add_abs_im _).trans (add_le_add (h.abs_le_fld_4 i) (abs_le.2 ⟨by
    linarith, by linarith⟩))

end CoreArithmeticNs2522

end
