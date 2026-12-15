import Proofs.MatrixLinear.MatrixLinearNs812NormExists136

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs812
open Matrix MatrixLinearNs642.B
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 IsMultiplicativeSpectrumPoint PolynomialRingsNs660 absDef_314 artinGaloisDef_132 combinatoricsGraphDef_32 toR TensorLiouvilleNs68 coefficientNorm ArtinGaloisNs94 ConvexMeasureNs386)
variable {g n : ℕ} {b : Fin n → AbelianHeightsNs14 g ℤ}
theorem sum_exists_of_inj_lem_4 (inj : Function.Injective (core_arithmetic_le_lem_14 ℤ b)) (sp : ∀ i, PolynomialRingsNs660 (b i)) (artin_galois_eq_of_matrix_lem : ∀ A, PolynomialRingsNs660 A → ∃ a, core_arithmetic_le_lem_14 ℤ b a = A) : ∃ L, ArtinGaloisFramesNs L b := by
  choose c hc using fun i j => artin_galois_eq_of_matrix_lem (b i * b j - b j * b i) (matrix_linear_eq_lem_2094 (sp i) (sp j))
  have z : ∀ x, core_arithmetic_le_lem_14 ℤ b x = ∑ i, x i • b i := fun _ => rfl
  have k : ∀ i x, core_arithmetic_le_lem_14 ℤ b ((of fun k j => c i j k) *ᵥ x) = b i * core_arithmetic_le_lem_14 ℤ b x - core_arithmetic_le_lem_14 ℤ b x * b i := fun i x => by
    rw [show (of fun k j => c i j k) *ᵥ x = ∑ j, x j • c i j from funext fun k => by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, z x, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc, smul_sub, mul_smul_comm, smul_mul_assoc]
  refine ⟨⟨fun i => of fun k j => c i j k, fun i j k => congrFun (inj (a₁ := c i j) (a₂ := -c j i) (by
    rw [map_neg, hc, hc, neg_sub])) k, fun i j => norm_exists_lem_136 fun x => inj ?_⟩, inj, sp, artin_galois_eq_of_matrix_lem, fun i j => (hc i j).symm⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, k, k, k, k, sum_mulVec, map_sum]
  simp only [smul_mulVec, map_smul, k, smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← Finset.sum_mul, of_apply]
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  rw [← z (c i j), hc]
  noncomm_ring
theorem core_arithmetic_exists_lem_530 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (pt : MatrixLinearNs642.IsPolynomialRingsExistsPred100) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) {L : MatrixMatrixSumStruct n} (h : ArtinGaloisFramesNs L b) : ∃ y m π, IsInjSumIffPred ⟨n, L, y, m⟩ (core_arithmetic_le_lem_14 ℚ b) π := by
  have p0 : ∀ τ, ∃ x, τ ∈ absDef_314 g → artinGaloisDef_132 τ = (2 : ℝ) • core_arithmetic_le_lem_14 ℝ b x := fun τ => by
    by_cases t : τ ∈ absDef_314 g
    · obtain ⟨x, hx⟩ := h.matrix_linear_exists_lem_398 ((l1 g).1 τ t).2.1
      exact ⟨(2 : ℝ)⁻¹ • x, fun _ => by rw [map_smul, hx, smul_inv_smul₀ two_ne_zero]⟩
    · exact ⟨0, fun u => absurd u t⟩
  choose π hπ using p0
  obtain ⟨τ₀, t₀⟩ := (l1 g).2.2.2
  let c : MatrixLinearNs642.CombinatoricsGraphNs30 L (π τ₀) g 0 := ⟨fun i => combinatoricsGraphDef_32 (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.lin_indep_inj_eq_lem_2 (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => mvpoly_poly_coeff_lt_lem_20 (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀, (((l1 g).1 _ t₀).2.2.2.2 _).2 (by
      rw [Fin.sum_univ_zero, add_zero, hπ _ t₀, witt_subspace_eq_lem_3044]; simp only [matrix_eq_lem_2968])⟩
  have io : ∀ x, c.matrixLinearDef_28 x = (2 : ℝ) • core_arithmetic_le_lem_14 ℝ b x := fun x => by
    rw [abs_exists_lem_170, sum_eq_lem_630, Fin.sum_univ_zero, add_zero, complex_analytic_eq_lem_734, witt_subspace_eq_lem_3044]; simp only [c, matrix_eq_lem_2968]
  have matrix_linear_eventually_lem_124 : ∀ τ ∈ absDef_314 g, c.ArtinGaloisNs2824 τ (π τ) := fun τ t => matrix_linear_eq_lem_10624 c l1 t ((hπ τ t).trans (io _).symm)
  have o := matrix_linear_eventually_lem_124 _ t₀
  have m : π τ₀ ∈ matrix_linear_nonempty_lem_12 L := open MatrixLinearNs642.MatrixLinearNs2894 in
    ⟨convexMeasureDef_696 c (matrix_linear_eq_lem_7038 l1 o), .of_dotProduct_mulVec_pos (core_arithmetic_eq_lem_19180 matrix_eq_zero_lem_248 (matrix_eq_zero_lem_202 _)) fun y sumDef_200 => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, matrix_linear_eq_lem_12614, ← trace_neg, ← mul_neg]
      refine matrix_linear_lt_of_matrix_lem_10 (matrix_linear_mem_lem_498 l1 core_arithmetic_le_lem_2090 o) ?_ fun e => sumDef_200 (h.lin_indep_inj_eq_lem_2 ((matrix_linear_eq_zero_lem_170 (h.complexAnalyticDef_30 y) fun u _ => ?_).trans (map_zero _).symm))
      · have a := matrix_linear_eq_zero_lem_984 c y
        have b := matrix_linear_eq_lem_4870 c (matrix_linear_eq_lem_7038 l1 o) y
        change _ = _ * -ad L ℝ (mvpolyPolyDef_720 L _ *ᵥ y)
        generalize ad L ℝ (mvpolyPolyDef_720 L _ *ᵥ y) = E at *
        generalize mvpolyPolyDef_720 L _ = θ at *
        linear_combination (norm := noncomm_ring) matrix_linear_eq_zero_of_norm_lem_2 c ℝ * b - a * θ
      · obtain ⟨x, hx⟩ := h.matrix_linear_exists_lem_398 (matrix_linear_eq_lem_13444 u u)
        rw [← hx, ← h.matrix_linear_le_of_matrix_lem_2, e, zero_mulVec, map_zero]⟩
  refine ⟨_, m, π, h.lin_indep_inj_eq_lem_2, fun A => ⟨h.matrix_linear_exists_lem_398, fun ⟨x, e⟩ => e ▸ h.complexAnalyticDef_30 x⟩,
    fun a => ⟨fun ⟨c, e⟩ => ⟨_, e ▸ (matrix_linear_eq_lem_8846 c).symm⟩, fun ⟨B, e⟩ => ?_⟩, h.matrix_linear_le_of_matrix_lem_2,
    ⟨fun τ t => MatrixLinearNs642.MatrixLinearNs2894.matrix_linear_mem_lem_904 pt m (matrix_linear_eventually_lem_124 τ t), fun τ t τ' t' e => (l1 g).2.1 t t' (by rw [hπ τ t, hπ τ' t', e]), fun x hx => ?_⟩,
    fun τ t => (hπ τ t).trans (by simp only [matrix_linear_eq_lem_12418, toR, matrix_eq_lem_2968]; rfl)⟩
  · obtain ⟨c, rfl⟩ := h.artin_galois_eq_of_matrix_lem B (coprime_exists_of_ideal_lem (e ▸ h.complexAnalyticDef_30 a))
    exact ⟨c, h.lin_indep_inj_eq_lem_2 (e.trans (matrix_linear_eq_lem_8846 c))⟩
  · obtain ⟨τ, o⟩ := on g n 0 L _ c m x hx
    exact ⟨τ, o.1.1, inj_eq_lem_454 c ((matrix_linear_eventually_lem_124 τ o.1.1).2.symm.trans o.2)⟩
theorem core_arithmetic_le_lem_5454 {A B : AbelianHeightsNs14 g ℤ} {a c : ℕ} (h : ∀ p q, (A p q).natAbs ≤ a) (k : ∀ p q, (B p q).natAbs ≤ c) (p q) :
    ((A * B) p q).natAbs ≤ (g + g) * (a * c) := by
  rw [mul_apply]
  exact (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun r _ =>
    (Int.natAbs_mul _ _).trans_le (Nat.mul_le_mul (h p r) (k r q))).trans_eq (by simp))
theorem core_arithmetic_exists_lem_686 (g : ℕ) : ∃ n ≤ (g + g) * (g + g), ∃ (L : MatrixMatrixSumStruct n) (b : Fin n → AbelianHeightsNs14 g ℤ), ArtinGaloisFramesNs L b ∧ (∀ i p q, (b i p q).natAbs ≤ g + g) ∧
    ∀ i k j, (L.c i k j).natAbs ≤ 2 * (g + g) ^ 4 := by
  classical
  have j := J_squared (Fin g) ℤ
  let e := Fintype.equivFin (Sym2 (artinGaloisDef_1040 g))
  let S := fun x : Fin _ → ℤ => (of fun p q => x (e s(p, q)) : AbelianHeightsNs14 g ℤ)
  let b := fun i => -(S (Pi.single i 1) * J (Fin g) ℤ)
  have r : ∀ x, core_arithmetic_le_lem_14 ℤ b x = -(S x * J (Fin g) ℤ) := fun x => by
    rw [show S x = ∑ i, x i • S (Pi.single i 1) from Matrix.ext fun p q => by simp [S, Matrix.sum_apply, Pi.single_apply],
      Finset.sum_mul, ← Finset.sum_neg_distrib, show core_arithmetic_le_lem_14 ℤ b x = ∑ i, x i • b i from rfl]
    simp only [b, smul_mul_assoc, smul_neg]
  have k : ∀ i, ∃ p q, ∀ x, x i = (core_arithmetic_le_lem_14 ℤ b x * J (Fin g) ℤ) p q := e.surjective.forall.2 (Sym2.ind fun p q => ⟨p, q, fun x => by
    rw [r, neg_mul, mul_assoc, j, mul_neg, neg_neg, mul_one]; rfl⟩)
  obtain ⟨L, h⟩ := sum_exists_of_inj_lem_4 (b := b) (fun x y u => funext fun i => let ⟨_, _, k⟩ := k i; by rw [k x, k y, u]) (fun i => by
    have s : (S (Pi.single i 1))ᵀ = S (Pi.single i 1) := Matrix.ext fun p q => congrArg (fun k => (Pi.single i 1 : _ → ℤ) (e k)) Sym2.eq_swap
    simp [b, PolynomialRingsNs660, s, J_transpose, mul_assoc]) fun A a => by
      have s : (A * J (Fin g) ℤ)ᵀ = A * J (Fin g) ℤ := by
        rw [transpose_mul, J_transpose]
        rw [PolynomialRingsNs660] at a
        linear_combination (norm := noncomm_ring) J (Fin g) ℤ * a * J (Fin g) ℤ - J (Fin g) ℤ * Aᵀ * j - j * (A * J (Fin g) ℤ)
      obtain ⟨x, u⟩ : ∃ x, S x = A * J (Fin g) ℤ := ⟨fun i => Sym2.lift ⟨A * J (Fin g) ℤ, fun p q => congrFun₂ s q p⟩ (e.symm i),
        Matrix.ext fun p q => congrArg (Sym2.lift _) (e.symm_apply_apply s(p, q))⟩
      exact ⟨x, by rw [r, u, mul_assoc, j, mul_neg, neg_neg, mul_one]⟩
  have u : ∀ p q, (J (Fin g) ℤ p q).natAbs ≤ 1 := by rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have v : ∀ i p q, (b i p q).natAbs ≤ g + g := fun i p q => (Int.natAbs_neg _).trans_le ((core_arithmetic_le_lem_5454 (a := 1) (fun p q => by
    simp only [S, of_apply, Pi.single_apply]; split_ifs <;> simp) u p q).trans_eq (mul_one _))
  refine ⟨_, (Fintype.card_le_of_surjective (fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => s(p.1, p.2)) (Sym2.ind fun p q => ⟨(p, q), rfl⟩)).trans_eq (by simp),
    L, b, h, v, fun i l j => ?_⟩
  obtain ⟨p, q, k⟩ := k l
  rw [k fun l => L.c i l j, show core_arithmetic_le_lem_14 ℤ b _ = _ from (h.lie i j).symm]
  exact (core_arithmetic_le_lem_5454 (fun p q => (Int.natAbs_sub_le _ _).trans (add_le_add (core_arithmetic_le_lem_5454 (v i) (v j) p q) (core_arithmetic_le_lem_5454 (v j) (v i) p q))) u p q).trans_eq (by ring)
end PureShimura.MatrixLinearNs806.MatrixLinearNs812
