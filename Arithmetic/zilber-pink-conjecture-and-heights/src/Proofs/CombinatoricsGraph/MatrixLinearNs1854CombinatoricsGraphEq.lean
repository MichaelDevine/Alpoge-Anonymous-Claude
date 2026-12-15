import Proofs.ArtinGalois.MatrixLinearNs1854AlgClosureLoc10
import Proofs.MatrixLinear.CoreArithmeticNs4000Term

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854
open Matrix Complex MatrixLinearNs2372.CoreArithmeticNs4000
variable {g : ℕ}

theorem combinatorics_graph_eq_lem_2566 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) : IsArtinGaloisLePred46 τ y = artinGaloisDef_1422 τ (sumDef y) := by
  unfold IsArtinGaloisLePred46 artinGaloisDef_1422 term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, complex_analytic_eq_lem_268, sumDef, sub_eq_add_neg, neg_div]

theorem combinatorics_graph_eq_lem_6308 (x y : artinGaloisDef_1040 g → ℝ) : (MatrixLinearNs790.artinGaloisDef_26 (-J (Fin g) ℤ) x y : ℂ) = -artinGaloisDef_26 (J (Fin g) ℤ) (sumDef x) (sumDef y) := by
  simp [MatrixLinearNs790.artinGaloisDef_26, artinGaloisDef_26, dotProduct, mulVec, matrix_eq_lem_2764, sumDef, -Fintype.sum_sum_type]

theorem combinatorics_graph_eq_lem_3138 (x y : artinGaloisDef_1040 g → ℝ) : sumDef (x + y) = sumDef x + sumDef y := funext fun _ => ofReal_add _ _

theorem card_exists_lem_116 (τ : ArtinGaloisNs1088 g) (q p : artinGaloisDef_1040 g → ℝ) : MatrixLinearNs790.SchemesCurvesNs116 (-J (Fin g) ℤ) q (IsArtinGaloisLePred46 τ) p =
    ex (-artinGaloisDef_26 (J (Fin g) ℤ) (sumDef q) (sumDef p) / 2) * artinGaloisDef_1422 τ (sumDef p + sumDef q) := by
  rw [MatrixLinearNs790.SchemesCurvesNs116, combinatorics_graph_eq_lem_2566, combinatorics_graph_eq_lem_3138, ← combinatorics_graph_eq_lem_6308, MatrixLinearNs790.complexAnalyticDef_42, ex, ofReal_div, ofReal_ofNat]

theorem convexMeasureDef_34 (l1 : coefficientNorm) : MatrixLinearNs96 := by
  refine fun g τ h => ⟨?_, fun q w => ?_⟩
  · rw [funext (combinatorics_graph_eq_lem_2566 τ)]
    exact (matrix_linear_eq_lem_9872 h).1.comp (by unfold sumDef; fun_prop)
  have sq : ∀ v, matrixMatrixDef_14 (artinGaloisDef_132 τ) *ᵥ matrixMatrixDef_14 (artinGaloisDef_132 τ) *ᵥ v = -v := fun v => by
    rw [mulVec_mulVec, ← map_mul, ((l1 g).1 τ h).1, map_neg, map_one, neg_mulVec, one_mulVec]
  have e1 : (MatrixLinearNs790.matrixNormSumDef (-J (Fin g) ℤ) (-artinGaloisDef_132 τ) w : ℂ) = artinGaloisDef_26 (J (Fin g) ℤ) (matrixMatrixDef_14 (artinGaloisDef_132 τ) *ᵥ sumDef w) (sumDef w) := by
    rw [MatrixLinearNs790.matrixNormSumDef, combinatorics_graph_eq_lem_6308, ← complex_analytic_eq_of_matrix_lem_26, map_neg, neg_mulVec, ← neg_one_smul ℂ, ← neg_one_smul ℂ (_ *ᵥ _), complex_analytic_eq_lem_218]
    simp
  have e2 : ∀ t : ℂ, sumDef (MatrixLinearNs790.core_arithmetic_le_lem (-artinGaloisDef_132 τ) t w) = t • ((1 / 2 : ℂ) • sumDef w + (I / 2) • matrixMatrixDef_14 (artinGaloisDef_132 τ) *ᵥ sumDef w) +
      (starRingEnd ℂ t) • ((1 / 2 : ℂ) • sumDef w + (-I / 2) • matrixMatrixDef_14 (artinGaloisDef_132 τ) *ᵥ sumDef w) := fun t => by
    rw [complex_analytic_eq_of_matrix_lem_26, MatrixLinearNs790.core_arithmetic_le_lem, neg_mulVec]
    ext i
    apply Complex.ext <;> simp [sumDef] <;> ring
  have matrix_linear_eq_lem_9940 : ∀ s : ℂ, CoreArithmeticNs4000.ConvexMeasureConeNs2 (J (Fin g) ℤ) (artinGaloisDef_1422 τ) (s • ((1 / 2 : ℂ) • sumDef w + (-I / 2) • matrixMatrixDef_14 (artinGaloisDef_132 τ) *ᵥ sumDef w)) := by
    intro s
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (matrix_linear_iff_lem_160 l1 h (s • ((1 / 2 : ℂ) • sumDef w + (-I / 2) • matrixMatrixDef_14 (artinGaloisDef_132 τ) *ᵥ sumDef w))).1 (by
      simp only [mulVec_smul, mulVec_add, sq]
      match_scalars
      · linear_combination s / 2 * I_mul_I
      · ring)
    exact core_arithmetic_eq_lem_15176 ▸ matrix_linear_eq_lem_9960 h.1 v
  generalize matrixMatrixDef_14 (artinGaloisDef_132 τ) *ᵥ sumDef w = v at e1 e2 matrix_linear_eq_lem_9940
  convert (show Differentiable ℂ fun t : ℂ => ex (t * (-artinGaloisDef_26 (J (Fin g) ℤ) (sumDef q) ((1 / 2 : ℂ) • sumDef w + (I / 2) • v) / 2))
    by fun_prop).mul ((matrix_linear_eq_lem_9872 h).2 (sumDef q) ((1 / 2 : ℂ) • sumDef w + (I / 2) • v)) using 2
  rename_i t
  rw [card_exists_lem_116, e2, add_comm _ (sumDef q), ← add_assoc, matrix_linear_eq_lem_9940, ← mul_assoc, mul_right_comm, Pi.mul_apply, ex, ex, ex, ← exp_add,
    ← exp_add]
  congr 2
  push_cast
  simp only [complex_analytic_eq_lem_564, complex_analytic_eq_lem_866, complex_analytic_eq_lem_218, complex_analytic_eq_zero_lem_10, e1, ← mul_conj']
  have a := matrix_linear_eq_lem_12874.matrix_linear_mem_lem_14 v v
  have b := matrix_linear_eq_lem_12874.matrix_linear_mem_lem_14 (sumDef w) (sumDef w)
  have c := matrix_linear_eq_lem_12874.matrix_linear_mem_lem_14 v (sumDef w)
  linear_combination -(Real.pi * t * starRingEnd ℂ t) * (I / 8 * b - I ^ 3 / 8 * a + I ^ 2 / 4 * c -
    artinGaloisDef_26 (J (Fin g) ℤ) v (sumDef w) / 2 * I_mul_I) - Real.pi * I * starRingEnd ℂ t / 2 *
    (matrix_linear_eq_lem_12874.matrix_linear_mem_lem_14 (sumDef q) (sumDef w) - I * matrix_linear_eq_lem_12874.matrix_linear_mem_lem_14 (sumDef q) v)

theorem sum_eq_lem_842 (n : ℤ) : ex (n / 2) = 1 ∨ ex (n / 2) = -1 :=
  mul_self_eq_one_iff.1 (by rw [← artin_galois_eq_lem_10166, add_halves, artin_galois_ne_zero_lem_124])

theorem abs_lt_lem_182 (l1 : coefficientNorm) (base : IsConvexMeasureEqPred2) (d1 : MatrixLinearNs96) : IsArtinGaloisMemPred32 := by
  refine fun g => ⟨⟨by simp [J_squared], ?_⟩, fun τ h => ?_⟩
  · rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have val : ∀ y : artinGaloisDef_1040 g → ℚ, IsArtinGaloisLePred46 τ (fun i => (y i : ℝ)) = mvpolyPolyDef_720 τ y := fun y => by simp [IsArtinGaloisLePred46, mvpolyPolyDef_720]
  obtain ⟨sq, sp, p, -⟩ := (l1 g).1 τ h
  have e : ∀ x y, MatrixLinearNs790.artinGaloisDef_26 (-J (Fin g) ℤ) ((-artinGaloisDef_132 τ) *ᵥ x) y = x ⬝ᵥ matrixMatrixDef_250 τ *ᵥ y := fun x y => by
    rw [matrixMatrixDef_250, ← eq_neg_of_add_eq_zero_left sp, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, MatrixLinearNs790.artinGaloisDef_26,
      show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = artin_galois_iff_lem_86 (-J (Fin g) ℤ) from rfl, map_neg, abs_lt_lem_494, neg_mulVec, neg_mulVec,
      neg_dotProduct_neg]
  refine ⟨⟨⟨by simp, isUnit_det_of_left_inverse (B := J _ ℤ) (by simp [J_squared]), by simpa using sq, fun x y => ?_,
    fun x hx => (p.dotProduct_mulVec_pos hx).trans_eq (e x x).symm⟩, d1 g τ h, fun a => ?_, fun x => ?_, fun h0 => ?_⟩, val⟩
  · rw [e, e, dotProduct_mulVec, ← mulVec_transpose, show (matrixMatrixDef_250 τ)ᵀ = matrixMatrixDef_250 τ from p.1, dotProduct_comm]
  · have : MatrixLinearNs790.SchemesCurvesNs116 (-J (Fin g) ℤ) (MatrixLinearNs790.artinGaloisDef_98 a) (IsArtinGaloisLePred46 τ) = polynomial_rings_prop_of_mvpoly_poly_lem_412 a • IsArtinGaloisLePred46 τ := funext fun p => by
      rw [card_exists_lem_116, show sumDef (MatrixLinearNs790.artinGaloisDef_98 a) = submoduleDef_248 a from funext fun i => ofReal_intCast _, matrix_linear_eq_lem_2644, ← mul_assoc,
        mul_left_comm, ← artin_galois_eq_lem_10166, neg_div, neg_add_cancel, torus_fourier_ne_zero_lem, mul_one, Pi.smul_apply, combinatorics_graph_eq_lem_2566, smul_eq_mul]
    rw [this, polynomial_rings_prop_of_mvpoly_poly_lem_412, matrix_linear_eq_lem_13424]
    exact (sum_eq_lem_842 _).imp (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · rw [combinatorics_graph_eq_lem_2566, combinatorics_graph_eq_lem_2566, artinGaloisDef_1422, artinGaloisDef_1422, ← (Equiv.neg _).tsum_eq, show sumDef (-x) = -sumDef x from funext fun _ => ofReal_neg _]
    congr 1; ext n
    simp only [term, Equiv.neg_apply, map_neg, Pi.neg_comp, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
  · obtain ⟨M, M0, b⟩ := base g 1 one_pos
    obtain ⟨-, 𝒯, B⟩ := b M M0 dvd_rfl
    obtain ⟨T, hT, MatrixLinearNs2180⟩ := B.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ h
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
    exact Finset.prod_ne_zero_iff.1 MatrixLinearNs2180 c hc ((val _).symm.trans (congrFun h0 _))

def polynomial_rings_eq_lem_48 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℂ) (m : Fin g → ℂ) : ℂ :=
  ex ((m - y ∘ .inr) ⬝ᵥ τ *ᵥ (m - y ∘ .inr) / 2 + (m - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)

theorem combinatorics_graph_eq_lem_3892 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℂ) (a b : Fin g → ℂ) (k : Fin g → ℤ) :
    ex (-artinGaloisDef_26 (J (Fin g) ℤ) (Sum.elim b a) y / 2) * term τ (y + Sum.elim b a) k =
      ex (b ⬝ᵥ submoduleDef_248 k - b ⬝ᵥ a / 2) * polynomial_rings_eq_lem_48 τ y (submoduleDef_248 k - a) := by
  have e1 : (y + Sum.elim b a) ∘ .inl = y ∘ .inl + b := rfl
  have e2 : (y + Sum.elim b a) ∘ .inr = a + y ∘ .inr := add_comm (y ∘ .inr) a
  simp only [term, polynomial_rings_eq_lem_48, ← artin_galois_eq_lem_10166, e1, e2, matrix_linear_eq_lem_11714, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  congr 1
  generalize _ ⬝ᵥ τ *ᵥ _ = s
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm b]
  ring

theorem combinatorics_graph_eq_lem_1460 (τ : ArtinGaloisNs1088 g) (x y z w : artinGaloisDef_1040 g → ℂ) (a b c d : Fin g → ℂ) :
    polynomial_rings_eq_lem_48 τ ((1 / 2 : ℂ) • (x + y + z + w)) ((1 / 2 : ℂ) • (a + b + c + d)) *
      polynomial_rings_eq_lem_48 τ ((1 / 2 : ℂ) • (x + y - z - w)) ((1 / 2 : ℂ) • (a + b - c - d)) *
      (polynomial_rings_eq_lem_48 τ ((1 / 2 : ℂ) • (x - y + z - w)) ((1 / 2 : ℂ) • (a - b + c - d)) *
      polynomial_rings_eq_lem_48 τ ((1 / 2 : ℂ) • (x - y - z + w)) ((1 / 2 : ℂ) • (a - b - c + d))) =
    polynomial_rings_eq_lem_48 τ x a * polynomial_rings_eq_lem_48 τ y b * (polynomial_rings_eq_lem_48 τ z c * polynomial_rings_eq_lem_48 τ w d) := by
  simp only [polynomial_rings_eq_lem_48, ← artin_galois_eq_lem_10166]
  congr 1
  simp only [dotProduct, mulVec_sub, mulVec_add, mulVec_smul, Pi.smul_comp, Pi.add_comp, Pi.sub_comp, Finset.sum_div,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_mem_lem_1938 {κ : Type} {a b c d : κ → ℂ} (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (hc : Summable fun n => ‖c n‖) (hd : Summable fun n => ‖d n‖) :
    HasSum (fun n : (κ × κ) × κ × κ => a n.1.1 * b n.1.2 * (c n.2.1 * d n.2.2))
      ((∑' n, a n) * (∑' n, b n) * (∑' n, c n) * ∑' n, d n) := by
  have h1 := ha.mul_norm hb
  have h2 := hc.mul_norm hd
  rw [mul_assoc, tsum_mul_tsum_of_summable_norm ha hb, tsum_mul_tsum_of_summable_norm hc hd,
    tsum_mul_tsum_of_summable_norm h1 h2]
  exact (summable_mul_of_summable_norm h1 h2).hasSum

def combinatoricsGraphDef_40 (c : Fin g → Fin 2) : Fin g → ℤ := fun i => (c i : ℕ)

abbrev hb (c : Fin g → Fin 2) : Fin g → ℂ := (1 / 2 : ℂ) • submoduleDef_248 (combinatoricsGraphDef_40 c)

theorem combinatorics_graph_eq_zero_of_sum_lem (m : Fin g → ℤ) {j : Fin g} (h : Odd (m j)) :
    ∑ β : Fin g → Fin 2, ex (hb β ⬝ᵥ submoduleDef_248 m) = 0 := by
  obtain ⟨k, hk⟩ := h
  have := Fintype.prod_sum (fun i (b : Fin 2) => ex (1 / 2 * (b : ℕ) * m i))
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [Fin.sum_univ_two, complex_analytic_exists_lem_2 (a := _ * (_ : Fin 2).1 * _) (b := 0) 0 (by simp), torus_fourier_ne_zero_lem,
      complex_analytic_exists_lem_2 (b := 1 / 2) k (by simp [hk]; ring), ex, show 2 * Real.pi * I * (1 / 2) = Real.pi * I by ring,
      exp_pi_mul_I, add_neg_cancel])] at this
  rw [this]
  simp [ex, dotProduct, Finset.mul_sum, exp_sum, complex_analytic_eq_lem_268, combinatoricsGraphDef_40]

theorem deriv_eq_lem_18 : MatrixLinearNs90 := by
  intro g τ h
  refine ⟨fun c => ex ((combinatoricsGraphDef_40 (c ∘ .inl) ⬝ᵥ combinatoricsGraphDef_40 (c ∘ .inr) : ℤ) / 2), fun c => sum_eq_lem_842 _, fun x y z w => ?_⟩
  let φ : (Fin g → Fin 2) × ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.2.1.1 - combinatoricsGraphDef_40 p.1, p.2.1.1 - p.2.2.1 - p.2.2.2), p.2.1.1 - p.2.1.2 - p.2.2.2, p.2.1.1 - p.2.1.2 - p.2.2.1)
  have hφ : φ.Bijective := by
    constructor
    · rintro ⟨α, ⟨a, b⟩, c, d⟩ ⟨α', ⟨a', b'⟩, c', d'⟩ h
      simp only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, combinatoricsGraphDef_40, ← forall_and, Fin.ext_iff] at h ⊢
      intro i
      have := h i
      have := (α i).2
      have := (α' i).2
      omega
    · rintro ⟨⟨a, b⟩, c, d⟩
      have : ∀ i, ∃ (α : Fin 2) (p q r s : ℤ), (p - (α : ℕ) = a i ∧ p - r - s = b i) ∧ p - q - s = c i ∧ p - q - r = d i := by
        intro i
        obtain ⟨k, h | h⟩ := Int.even_or_odd' (a i + b i + c i + d i)
        · exact ⟨0, a i, k - c i - d i, k - b i - d i, k - b i - c i, by simp; omega⟩
        · exact ⟨1, a i + 1, k + 1 - c i - d i, k + 1 - b i - d i, k + 1 - b i - c i, by simp; omega⟩
      choose α p q r s h using this
      refine ⟨⟨α, ⟨p, q⟩, r, s⟩, ?_⟩
      simpa only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, combinatoricsGraphDef_40, ← forall_and] using h
  have S := diff_norm_eq_lem_6 h
  have L := (Equiv.ofBijective φ hφ).hasSum_iff.2 ((sum_mem_lem_1938 (S (sumDef x)) (S (sumDef y)) (S (sumDef z)) (S (sumDef w))).mul_left (2 ^ g))
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [combinatorics_graph_eq_lem_2566]
  refine (L.prod_fiberwise fun α => ?_).unique (hasSum_fintype _)
  clear L
  have c1 : ∀ v : artinGaloisDef_1040 g → ℝ, sumDef ((1 / 2 : ℝ) • v) = (1 / 2 : ℂ) • sumDef v := fun v => funext fun i => by simp [sumDef]
  have c2 : ∀ u v : artinGaloisDef_1040 g → ℝ, sumDef (u - v) = sumDef u - sumDef v := fun u v => funext fun _ => ofReal_sub _ _
  have matrix_linear_eq_lem_12938 : ∀ β p, MatrixLinearNs790.SchemesCurvesNs116 (-J (Fin g) ℤ) (MatrixLinearNs790.det_eq_lem_278 ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) (IsArtinGaloisLePred46 τ) p =
      ∑' k, ex (hb β ⬝ᵥ submoduleDef_248 k - hb β ⬝ᵥ hb α / 2) * polynomial_rings_eq_lem_48 τ (sumDef p) (submoduleDef_248 k - hb α) := fun β p => by
    rw [card_exists_lem_116, show sumDef (MatrixLinearNs790.det_eq_lem_278 ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) = Sum.elim (hb β) (hb α) by
      ext (i | i) <;> simp [sumDef, MatrixLinearNs790.det_eq_lem_278, combinatoricsGraphDef_40, complex_analytic_eq_lem_268, div_eq_inv_mul], artinGaloisDef_1422, ← tsum_mul_left]
    simp only [combinatorics_graph_eq_lem_3892]
  have S' : ∀ β y, Summable fun k => ‖ex (hb β ⬝ᵥ submoduleDef_248 k - hb β ⬝ᵥ hb α / 2) * polynomial_rings_eq_lem_48 τ y (submoduleDef_248 k - hb α)‖ := fun β y => by
    simp only [← combinatorics_graph_eq_lem_3892]
    simpa only [norm_mul] using (S _).mul_left _
  have combinatoricsGraphDef_634 : ∀ β (a b c d : Fin g → ℤ) (A B C D : ℂ), ex ((combinatoricsGraphDef_40 β ⬝ᵥ combinatoricsGraphDef_40 α : ℤ) / 2) *
      (ex (hb β ⬝ᵥ submoduleDef_248 a - hb β ⬝ᵥ hb α / 2) * A * (ex (hb β ⬝ᵥ submoduleDef_248 b - hb β ⬝ᵥ hb α / 2) * B) *
      (ex (hb β ⬝ᵥ submoduleDef_248 c - hb β ⬝ᵥ hb α / 2) * C * (ex (hb β ⬝ᵥ submoduleDef_248 d - hb β ⬝ᵥ hb α / 2) * D))) =
      ex (hb β ⬝ᵥ submoduleDef_248 (a + b + c + d)) * (A * B * (C * D)) := by
    intro β a b c d A B C D
    rw [mul_mul_mul_comm _ A, mul_mul_mul_comm _ C, mul_mul_mul_comm _ (A * B), ← mul_assoc, ← matrix_linear_eq_lem_13424]
    simp only [← artin_galois_eq_lem_10166, map_add, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 2
    ring
  simp only [matrix_linear_eq_lem_12938, c1, c2, combinatorics_graph_eq_lem_3138]
  let ψ : ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.1.1 + p.1.1 - p.1.2 - p.2.1 - p.2.2, p.1.2), p.2)
  have hψ : ψ.Injective := by
    rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
    simp only [ψ, Prod.mk.injEq, funext_iff, Pi.sub_apply, Pi.add_apply, ← forall_and] at h ⊢
    exact fun i => by have := h i; omega
  refine HasSum.congr_fun ((hψ.hasSum_iff fun ⟨⟨a, b⟩, c, d⟩ hk => ?_).2 (hasSum_sum fun β _ =>
    (sum_mem_lem_1938 (S' β _) (S' β _) (S' β _) (S' β _)).mul_left _)) fun ⟨⟨a, b⟩, c, d⟩ => ?_
  · obtain ⟨j, hj⟩ : ∃ j, Odd ((a + b + c + d) j) := by
      by_contra! H
      choose m hm using fun j => Int.not_odd_iff_even.1 (H j)
      exact hk ⟨((m, b), c, d), by simp [ψ, show m + m = a + b + c + d from (funext hm).symm]; abel⟩
    refine (Finset.sum_congr rfl fun β _ => combinatoricsGraphDef_634 β _ _ _ _ _ _ _ _).trans ?_
    rw [← Finset.sum_mul, combinatorics_graph_eq_zero_of_sum_lem _ hj, zero_mul]
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun β _ => combinatoricsGraphDef_634 β _ _ _ _ _ _ _ _).symm
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun β _ => (complex_analytic_exists_lem_2 (b := 0) (combinatoricsGraphDef_40 β ⬝ᵥ a) (by
      simp only [ψ, ← matrix_linear_eq_lem_13424, map_add, map_sub, dotProduct_add, dotProduct_sub, smul_dotProduct, smul_eq_mul]
      ring)).trans torus_fourier_ne_zero_lem]
    refine congrArg₂ _ (by simp) ((combinatorics_graph_eq_lem_1460 τ _ _ _ _ _ _ _ _).symm.trans ?_)
    congr 3 <;> simp only [Equiv.ofBijective_apply, φ, ψ, hb, map_add, map_sub] <;> module

end MatrixLinearNs2372.MatrixLinearNs1854
