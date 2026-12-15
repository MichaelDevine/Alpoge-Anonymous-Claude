import Proofs.AbelianHeights.HeightTransferPolynomialRingsNs966
import Proofs.CoreArithmetic.HeightTransferPolynomialRingsLe
import Proofs.PolynomialRings.HeightTransferSchemesCurvesEq
import Proofs.MatrixLinear.HeightTransferMatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs2974ArtinGalois14

noncomputable section

open Set

namespace Arithmetic2.HeightTransfer

open MvPolynomial V.SchemeSetting MilnorWood MilnorWood.Cone MilnorWood.MatrixLinearNs110 ArtinGaloisNs784
open Hyperbolic (Dominates)

theorem matrix_linear_exists_lem_916 {K ι : Type} [Field K] [CharZero K] [Finite ι] {n : ℕ} (h : PolynomialRingsStruct260) (A : WittSubspaceSystemNs ℚ K n)
    (model : Nonempty (ArtinGaloisNs80 ℚ K)) (t : ι → K) : ∃ (R : Subalgebra ℚ K) (U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n),
      PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D ∧ A.MatrixLinearNs364 R ∧ ∀ i, t i ∈ R ∧ (t i)⁻¹ ∈ R := by
  let g : Fin A.M ⊕ (Fin 2 × Fin 2) ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ ι → K := Sum.elim A.w
    (Sum.elim (fun p => ![0, 1] p.1 - ![0, 1] p.2) (Sum.elim A.convex_measure_eq_lem_7024 (Sum.elim (fun p => A.z p.1 p.2) t)))
  obtain ⟨R, U, real, hg⟩ := h ℚ K _ n A.polynomialRingsDef_44 A.D (Sum.elim g fun i => (g i)⁻¹) model A.basis A.dual
  refine ⟨R, U, real, ⟨fun i => hg (.inl (.inl i)), fun i => ⟨?_, fun j => hg (.inr (.inr (.inl (i, j))))⟩, fun b =>
    ⟨hg (.inr (.inl (A.s b))), hg (.inl (.inr (.inr (.inl b)))), hg (.inr (.inr (.inr (.inl b)))),
      fun i => hg (.inr (.inr (.inr (.inr (.inl (b, i))))))⟩⟩,
    fun i => ⟨hg (.inl (.inr (.inr (.inr (.inr i))))), hg (.inr (.inr (.inr (.inr (.inr i)))))⟩⟩
  fin_cases i
  exacts [R.zero_mem, R.one_mem]

theorem matrix_linear_prop_lem_1578 (h : PolynomialRingsStruct232) (atlas : CoreArithmeticStruct274) (cocycles : CoreArithmeticStruct202) (frame : ValProdStruct)
    (principal : IsContExistsPred16) (primeDef_50 : IsProdExistsPred22) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsContLogExistsPred) (form : IsValExistsPred102) (matrix_linear_mem_of_val_lem : ValStruct42) :
    IsContExistsPred2 := by
  rintro M r N m k B e X v hB ⟨j₀, ne⟩ ⟨s, q, s₀, q₀, sec⟩
  by_cases all : ∀ i, v i = 0
  · exact ⟨1, one_ne_zero, fun i O b a c d => (sec i O b a c d).imp fun u hu => ⟨hu.1, by simp [all], hu.2.2⟩⟩
  obtain ⟨i₀, hi₀⟩ := not_forall.1 all
  obtain ⟨L, ε, combinatorics_graph_eq_lem_462⟩ : ∃ (L : ℕ) (ε : Fin L → Fin N × Fin r × Fin (M + 1)), Function.Surjective ε :=
    ⟨_, (Fintype.equivFin _).symm, Equiv.surjective _⟩
  choose η hη using combinatorics_graph_eq_lem_462
  let P : ConvexMeasureNs12 X.K := ⟨L, ![fun l => v (ε l).1, fun _ => 1, fun l => X.x (ε l).2.2 ^ ∑ j, e j,
    fun l => X.IsMatrixLinearLtPred32 B e (ε l).2.1 (ε l).2.2, fun l => X.x (ε l).2.2], 1⟩
  have w₀ : ∀ z, P.w 0 (η z) = v z.1 := fun z => show v (ε (η z)).1 = _ by rw [hη]
  have w₂ : ∀ z, P.w 2 (η z) = X.x z.2.2 ^ ∑ j, e j := fun z => show X.x (ε (η z)).2.2 ^ ∑ j, e j = _ by rw [hη]
  have w₃ : ∀ z, P.w 3 (η z) = X.IsMatrixLinearLtPred32 B e z.2.1 z.2.2 := fun z =>
    show X.IsMatrixLinearLtPred32 B e (ε (η z)).2.1 (ε (η z)).2.2 = _ by rw [hη]
  have w₄ : ∀ z, P.w 4 (η z) = X.x z.2.2 := fun z => show X.x (ε (η z)).2.2 = _ by rw [hη]
  have model : Nonempty (ArtinGaloisNs80 ℚ X.K) :=
    let Y := ArtinGaloisNs2974.mvpoly_poly_eq_lem_28 X.one X.top X.D hB ⟨j₀, ne⟩
    ⟨⟨M, Y.x, Y.x_zero, Y.x_ne, Y.adjoin_x⟩⟩
  have trdeg : HasTrdeg ℚ X.K X.n := ⟨_, X.basis⟩
  obtain ⟨A, a, l, submoduleDef_50⟩ := atlas ℚ X.K X.n P model trdeg (fun i => ⟨η (i₀, j₀, 0), by
    fin_cases i
    exacts [(w₀ _).trans_ne hi₀, one_ne_zero, (w₂ _).trans_ne (by simp [X.one]),
      (w₃ _).trans_ne (by simpa [ConvexMeasureIncNs.IsMatrixLinearLtPred32, X.one] using ne), (w₄ _).trans_ne (by simp [X.one])]⟩) fun l O _ => by
    obtain ⟨b, hb, hx⟩ := X.convex_measure_exists_lem_112 O
    exact ⟨η (i₀, j₀, b), (X.val_sum_le_lem_18 hB O hb hx _ _).trans ((mul_le_of_le_one_left'
      ((O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 O hx _))).trans_eq (congrArg _ (w₂ (i₀, j₀, b)).symm))⟩
  obtain ⟨c, glue, convex_measure_eq_lem_7024, lead⟩ := cocycles ℚ X.K X.n P A a l submoduleDef_50
  obtain ⟨γ, γ₀, hγ⟩ := ((h.deriv_sum_eq_of_coeff_lem ℚ X.K X.n).2 A.D).2.2 X.D
  have hz := fun b i => (A.artin_galois_eq_lem_7100 b).2.mem i
  have regular : ∀ b i, v i ^ s * q / (P.w 4 (l b 4) ^ (k * s) * (γ * coreArithmeticDef_1754 A a b) ^ (m * s)) ∈ A.ring b := by
    intro b i
    obtain ⟨D, dual⟩ := (h.deriv_sum_eq_of_coeff_lem ℚ X.K X.n).1 (A.z b) (glue.2 b).2.1
    obtain ⟨δ, -, hδ⟩ := ((h.deriv_sum_eq_of_coeff_lem ℚ X.K X.n).2 D).2.2 A.D
    have eq : δ = A.convex_measure_eq_lem_7024 b := by
      have h₁ := matrix_det_prod_eq_lem_74 A.D fun i => (hz b i).2
      rw [hδ, mul_left_comm, matrix_det_prod_eq_lem_74 D fun i => (hz b i).2,
        show (Matrix.of fun i j => D j (A.z b i)) = 1 from Matrix.ext fun i j => dual i j, Matrix.det_one, mul_one] at h₁
      exact h₁
    have mono := mul_mem (show _ ∈ A.ring b from (submoduleDef_50 b).2.2.2)
      (show _ ∈ A.ring b from ((submoduleDef_50 b).1 2).2 (η (i₀, j₀, (ε (l b 4)).2.2)))
    rw [w₂, div_div_eq_mul_div, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ ((submoduleDef_50 b).1 2).1] at mono
    rw [coreArithmeticDef_1754, ← mul_div_assoc]
    exact (sec i).convex_measure_mem_lem_12 matrix_linear_mem_of_val_lem hB (A.ring b) (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩) (A.artin_galois_eq_lem_7100 b).1
      (glue.2 b).2.2.1 (glue.2 b).2.1 (fun i => (hz b i).1) (A.artin_galois_eq_lem_7100 b).2.span D dual
      (fun u => by rw [← matrix_det_val_iff_lem_2, hγ, hδ, eq, mul_assoc]) (a b) ((submoduleDef_50 b).1 4).1
      (fun i => w₄ (i₀, j₀, i) ▸ ((submoduleDef_50 b).1 4).2 _) ((submoduleDef_50 b).1 3).1 mono
  let T : Fin X.n → Fin L := fun i => η (i₀, j₀, X.T i)
  have h_step_hyp_50250 : matrix_linear_eq_lem_128 A.D (P.w 4 ∘ T) ≠ 0 := (((h.deriv_sum_eq_of_coeff_lem ℚ X.K X.n).2 A.D).2.1 trdeg _).1
    ((funext fun i => w₄ (i₀, j₀, X.T i) : P.w 4 ∘ T = X.x ∘ X.T) ▸ X.basis)
  obtain ⟨R, U, real, convex_measure_eq_zero_lem_160, ht⟩ := matrix_linear_exists_lem_916 h.core_arithmetic_eq_lem_5708 A model (ι := (Fin 5 × Fin L) ⊕ Fin A.N ⊕ Fin 2)
    (Sum.elim (fun p => P.w p.1 p.2) (Sum.elim (fun b => A.σ b ^ c * coreArithmeticDef_1754 A a b)
      ![q / γ ^ (m * s), matrix_linear_eq_lem_128 A.D (P.w 4 ∘ T)]))
  have hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R := fun i l => ht (.inl (i, l))
  obtain ⟨b₀, -⟩ := glue.1 ⊤ fun _ => trivial
  have artin_galois_eq_lem_2630 : U.EffectiveForm (target A P a U c m 1 0 k) := by
    refine ⟨s, s₀, ?_⟩
    have eq : (s : ℝ) • target A P a U c m 1 0 k = target A P a U c (m * s) s 0 (k * s) := by
      funext φ
      simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [eq]
    refine convex_measure_exists_of_cont_lem_6 A P a c _ s _ real convex_measure_eq_zero_lem_160.1 hw (fun b => (ht (.inr (.inl b))).1) b₀ (ht (.inr (.inl b₀))).2
      (mul_ne_zero (pow_ne_zero _ (A.ne b₀)) (convex_measure_eq_lem_7024 b₀).1) ((w₀ (i₀, j₀, 0)).trans_ne hi₀) rfl (q := q / γ ^ (m * s))
      (ht (.inr (.inr 0))).1 (ht (.inr (.inr 0))).2 (div_ne_zero q₀ (pow_ne_zero _ γ₀)) fun z O hO => ?_
    obtain ⟨b, hb⟩ := glue.1 O hO
    have σ₀ : A.σ b ≠ 0 := A.ne b
    have h_step_hyp_41136 := (convex_measure_eq_lem_7024 b).1
    have x₀ := ((submoduleDef_50 b).1 4).1
    refine ⟨(b, l b 4), (val_iff_lem_202 O (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ σ₀) h_step_hyp_41136))
      (pow_ne_zero _ x₀))).1 ?_⟩
    convert mul_mem (hb _ (regular b (ε z.1).1))
      (pow_mem (hb (A.w (A.o z.2) / A.σ b) (Algebra.subset_adjoin ⟨A.o z.2, rfl⟩)) (c * (m * s))) using 1
    rw [show P.w 0 z.1 = v (ε z.1).1 from rfl]
    simp only [mul_pow, div_pow, ← pow_mul]
    field_simp
  have polynomial_rings_prop_of_finrank_lem := cont_subset_lem_2 h principal primeDef_50 ℚ X.K X.n c P A a l R U submoduleDef_50 glue convex_measure_eq_lem_7024 lead convex_measure_eq_zero_lem_160 hw real one_pos
  obtain ⟨g, hg, g₀⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 X.n L (PolynomialRingsNs1702 R) U (fun i => PolynomialRingsNs1702.val (P.w 4 i)) T _ real.core_arithmetic_prop_lem_162
    (fun i => real.matrix_linear_prop_of_norm_lem_16 _ (hw 4 i).1) (h.projection ℚ X.K X.n R U A.polynomialRingsDef_44 (P.w 4 ∘ T) A.D real (fun i => (hw 4 _).1)
      h_step_hyp_50250 (ht (.inr (.inr 1))).2).1 (polynomial_rings_prop_of_finrank_lem m 1 k).1 artin_galois_eq_lem_2630
  have eq : target A P a U c m 1 0 k + ((X.n : ℝ) + 1) • (fun φ => Real.log (1 + cont_measurable_norm_eq_lem (fun i => PolynomialRingsNs1702.val (P.w 4 i)) φ)) =
      target A P a U c m 1 0 (k + (X.n + 1)) := by
    funext φ
    have core_arithmetic_eq_lem_15176 : (fun i => PolynomialRingsNs1702.val (P.w 4 i) φ) = PolynomialRingsNs1702.suppCoeffDef (P.w 4) φ := rfl
    simp only [target, ConvexMeasureNs12.matrix_linear_mem_of_mvpoly_poly_lem_134, MilnorWood.cont_measurable_norm_eq_lem, core_arithmetic_eq_lem_15176, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [eq] at hg
  obtain ⟨f, f₀, hf⟩ := form ℚ X.K X.n c P A a l R U submoduleDef_50 glue convex_measure_eq_lem_7024 lead convex_measure_eq_zero_lem_160 hw real one_pos (m + 1) 1 0 _
    ⟨g, (polynomial_rings_prop_of_finrank_lem m 1 _).2 hg, g₀⟩
  refine ⟨f * γ ^ (m + 1), mul_ne_zero f₀ (pow_ne_zero _ γ₀), fun i O b hO hb hx => ?_⟩
  obtain ⟨d, hd⟩ := glue.1 O hO.1
  obtain ⟨u, units, hu⟩ := frame ℚ X.K X.n (A.z d) (a d) A.D O fun i => ⟨hd _ (hz d i).1, (hz d i).2⟩
  replace hu : O.valuation (X.combinatorics_graph_le_lem_16 u) = O.valuation γ * O.valuation (coreArithmeticDef_1754 A a d) := by
    rw [← matrix_det_val_iff_lem_2, hγ, map_mul, hu]
    rfl
  have u₀ : X.combinatorics_graph_le_lem_16 u ≠ 0 := (map_ne_zero O.valuation).1
    (hu ▸ mul_ne_zero ((map_ne_zero _).2 γ₀) ((map_ne_zero _).2 (convex_measure_eq_lem_7024 d).1))
  have le := fun i => (val_iff_lem_202 O hb).1 (hx i)
  refine ⟨u, u₀, (val_iff_lem_202 O (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ u₀))).2 ?_, fun ⟨j, hj⟩ => units ?_⟩
  · obtain ⟨l', hl'⟩ := hf O d hd _ (by simpa [X.one] using le 0) (fun p => le _) (η (i, j₀, 0)) (η (i, j₀, 0))
    rw [w₀, pow_one, pow_zero, mul_one, show P.w 1 l' = 1 from rfl, map_one, one_pow, one_mul] at hl'
    rw [← mul_assoc, map_mul, map_mul O.valuation (_ ^ _), map_pow, map_pow, map_pow, hu, mul_pow,
      mul_comm (O.valuation γ ^ _), ← mul_assoc]
    exact mul_le_mul' hl' le_rfl
  · have h₃ := (val_iff_lem_202 O ((submoduleDef_50 d).1 3).1).1 (hd _ (((submoduleDef_50 d).1 3).2 (η (i, j, b))))
    rw [w₃, X.val_sum_eq_lem hB O hb, hj, div_self hb, map_one, one_pow, one_mul, one_mul, map_pow] at h₃
    refine le_trans ?_ ((val_iff_lem_202 O (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz d i).2)).1
      (hd _ (submoduleDef_50 d).2.2.1))
    rw [map_div₀, one_le_div₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((submoduleDef_50 d).1 2).1))]
    exact ((map_pow _ _ _).trans_le (pow_le_pow_left' (le _) _)).trans h₃

end Arithmetic2.HeightTransfer
