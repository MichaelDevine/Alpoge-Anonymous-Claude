module
public import Proofs.MatrixLinear.SharpFormSize
public import Proofs.PolynomialRings.ArtinGaloisNs2960CoeffSumMemPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Matrix Arithmetic2.V Arithmetic2.V.MatrixLinearNs1664
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Fintype (card)

namespace MatrixLinearNs908

theorem matrix_linear_le_lem_2212 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : sumDef_256 a k ≤ sumDef_256 a k' :=
  Nat.pow_le_pow_right (by positivity) h

theorem matrix_linear_le_lem_820 (a : ℕ) : 2 * sumDef_256 a 2 + 2 * sumDef_256 a 1 ≤ sumDef_256 a 3 := by
  unfold sumDef_256
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h
  have h1 : 2 * c ≤ c ^ 2 := by nlinarith
  have h2 : 2 * c ^ 2 ≤ c ^ 3 := by nlinarith [pow_pos (show 0 < c by omega) 2]
  nlinarith

theorem polynomial_rings_le_lem_1326 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem abelian_heights_le_lem_18 (L : ℕ) : 2 ≤ size L ∧ L ≤ size L := by
  unfold size
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : L < 2 ^ L := Nat.lt_two_pow_self
  have h3 : 2 ^ L < 2 ^ 2 ^ L := Nat.lt_two_pow_self
  have h4 : 2 ^ 1 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos h1
  omega

theorem abs_le_lem_356 (a : ℕ) : 2 * a ≤ 2 ^ a := by
  rcases a with _ | a
  · simp
  · have : a < 2 ^ a := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem core_arithmetic_le_lem_6308 {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : ConvexMeasurePermNs X b P) :
    ConvexMeasurePermNs X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

theorem matrix_linear_prop_of_mvpoly_poly_lem_526 {σ : Type} {X N : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (hd : P.totalDegree ≤ 2)
    (hl : mvpolyPolySuppDef_48 P ≤ N) : ConvexMeasurePermNs X (size N) P := by
  obtain ⟨h2, hN⟩ := abelian_heights_le_lem_18 N
  refine ⟨hd.trans h2, hl.trans (hN.trans ?_)⟩
  calc size N ≤ 2 ^ size N := Nat.lt_two_pow_self.le
    _ ≤ X ^ size N := Nat.pow_le_pow_left hX _

theorem mvpoly_poly_tot_deg_le_lem_258 {σ : Type} (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 ∧ mvpolyPolySuppDef_48 (X i * X j : MvPolynomial σ ℤ) ≤ 1 := by
  constructor
  · calc (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ (X i : MvPolynomial σ ℤ).totalDegree + (X j).totalDegree :=
          totalDegree_mul _ _
      _ = 2 := by simp [totalDegree_X]
  · calc mvpolyPolySuppDef_48 (X i * X j : MvPolynomial σ ℤ) ≤ mvpolyPolySuppDef_48 (X i : MvPolynomial σ ℤ) * mvpolyPolySuppDef_48 (X j : MvPolynomial σ ℤ) :=
          Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.mvpoly_poly_le_lem_272 _ _
      _ = 1 := by simp [X, Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.mvpoly_poly_supp_eq_zero_lem_6]

section
variable {F : Type} [Field F] (𝒢 : Germ F)

theorem matrix_linear_prop_lem_1478 {a X L k L' k' : ℕ} (h : 𝒢.SchemesCurvesNs180 a X L k) (ha : a ≤ L') (hL : L' + sumDef_256 a k' ≤ L + sumDef_256 a k) :
    𝒢.SchemesCurvesNs180 a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  exact ⟨hs, ha, hX, fun H h_ne_zero_hyp_280 hS => hH H h_ne_zero_hyp_280 (core_arithmetic_le_lem_6308 (by omega) (polynomial_rings_le_lem_1326 hL) hS)⟩

end

section
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

theorem matrix_linear_eq_lem_10 (x : z.A) : z.val x = z.φ x := by
  simp [CoreArithmeticNs62.val]

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  simpa using matrix_linear_eq_lem_10 z 0

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  simpa using matrix_linear_eq_lem_10 z 1

theorem artin_galois_mem_lem_24 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := matrix_linear_eq_lem_10 z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul] at this
  simpa [matrix_linear_eq_lem_10 z ⟨x, hx⟩, matrix_linear_eq_lem_10 z ⟨y, hy⟩] using this

theorem abs_ne_zero_lem {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := artin_galois_mem_lem_24 z hx hx'
  rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem matrix_linear_eq_of_matrix_lem_472 {μ ν ρ : Type} [Fintype ν] (M : Matrix μ ν K) (N : Matrix ν ρ K) (hM : ∀ i j, M i j ∈ z.A)
    (hN : ∀ i j, N i j ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  let M' : Matrix μ ν z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  let N' : Matrix ν ρ z.A := Matrix.of fun i j => ⟨N i j, hN i j⟩
  have hM' : M = M'.map z.A.subtype := by ext; rfl
  have hN' : N = N'.map z.A.subtype := by ext; rfl
  have core_arithmetic_eq_lem_15176 : ∀ (α β : Type) (Q : Matrix α β z.A), (Q.map z.A.subtype).map z.val = Q.map z.φ := by
    intro α β Q; ext i j; exact matrix_linear_eq_lem_10 z (Q i j)
  rw [hM', hN', ← Matrix.map_mul, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, Matrix.map_mul]

end

theorem sum_mem_lem_590 {K κ : Type} [Field K] [CharZero K] [Fintype κ] (c : κ → K) (v : κ → Derivation ℚ K K)
    (x : K) : (∑ b, c b • v b) x = ∑ b, c b * v b x := by
  simp

end MatrixLinearNs908

open MatrixLinearNs908 in
theorem matrix_linear_eq_lem_11662 : MatrixLinearNs908 := by
  intro hR h_step_hyp_9506 F _ _ 𝒢 a X L κ _ _ t v h_step_hyp_58844 hU h_step_hyp_46974 matrix_eq_zero_lem_168
  obtain ⟨hs, h_lt_hyp_154, hX, -⟩ := id h_step_hyp_58844
  obtain ⟨hcard, ht⟩ := hU
  have hX1 : 1 ≤ X := by omega
  have hc := matrix_linear_le_lem_820 a
  have h_le_hyp_9020 := matrix_linear_le_lem_2212 a (show 2 ≤ 3 by omega)
  have h_le_hyp_2810 := matrix_linear_le_lem_2212 a (show 0 ≤ 3 by omega)
  have h_le_hyp_5458 : 1 ≤ sumDef_256 a 2 := Nat.one_le_pow _ _ (by positivity)
  have h_step_hyp_14732 : 𝒢.SchemesCurvesNs180 a X L 2 := matrix_linear_prop_lem_1478 𝒢 h_step_hyp_58844 h_lt_hyp_154 (by omega)
  have h_step_hyp_16610 : 𝒢.SchemesCurvesNs180 a X L 0 := matrix_linear_prop_lem_1478 𝒢 h_step_hyp_58844 h_lt_hyp_154 (by omega)
  have mono : ∀ {L₀ L₀' : ℕ} {f : 𝒢.K}, L₀ ≤ L₀' → 𝒢.MatrixLinearNs2330 X L₀ f → 𝒢.MatrixLinearNs2330 X L₀' f :=
    fun {L₀ L₀' f} h hf => (hR F 𝒢 a X L₀).1 X L₀' f hX1 le_rfl h hf
  have matrix_linear_exists_lem_1318 : ∀ k, t k ≠ 0 := fun k h => (ht k).2 (by rw [h, artin_galois_eq_zero_lem_6])
  have h_step_hyp_8450 : ∀ k, 𝒢.MatrixLinearNs2330 X (L + 1) (t k)⁻¹ := fun k => ((hR F 𝒢 a X L).2.2.2.2.1 (t k) h_step_hyp_16610 (ht k).1).2
  have hvt : ∀ b k, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (v b (t k)) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 (t k) (v b) h_step_hyp_14732 (ht k).1 (fun i => h_step_hyp_46974.2 b i)
  set M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (t k) / t k with h_step_hyp_22732
  have h_step_hyp_1040 : ∀ b k, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2 + sumDef_256 a 1) (M b k) := by
    intro b k
    have polynomial_rings_lt_lem_106 : 1 ≤ a := le_trans (Fintype.card_pos_iff.mpr ⟨b⟩) hcard
    have h := (hR F 𝒢 a X (L + sumDef_256 a 2)).2.2.2.1 (Fin 2) ![v b (t k), (t k)⁻¹] (MvPolynomial.X 0 * MvPolynomial.X 1) hs (by omega) hX
      (by rw [Fintype.card_fin]; exact (Nat.pow_le_pow_right two_pos polynomial_rings_lt_lem_106 : 2 ^ 1 ≤ 2 ^ a))
      (by intro l; fin_cases l; exacts [hvt b k, mono (by omega) (h_step_hyp_8450 k)])
      (matrix_linear_prop_of_mvpoly_poly_lem_526 hX (mvpoly_poly_tot_deg_le_lem_258 0 1).1 ((mvpoly_poly_tot_deg_le_lem_258 0 1).2.trans (by omega)))
    simpa [M, div_eq_mul_inv] using h
  have h_step_hyp_56486 : 𝒢.SchemesCurvesNs180 a X (L + sumDef_256 a 2 + sumDef_256 a 1) 2 := matrix_linear_prop_lem_1478 𝒢 h_step_hyp_58844 (by omega) (by omega)
  obtain ⟨-, h_step_hyp_16968, h_step_hyp_5184⟩ := (h_step_hyp_9506 F 𝒢 a X _ h_step_hyp_56486).2.1 κ M hcard h_step_hyp_1040
  have h_det_hyp_64 : IsUnit M.det := isUnit_iff_ne_zero.mpr matrix_eq_zero_lem_168
  have h_step_hyp_36680 : M.map 𝒢.z.val = abelianHeightsDef_496 (𝒢.z.val ∘ t) (𝒢.polynomial_rings_eq_lem_4394 v t) id := by
    ext b k
    simp only [Matrix.map_apply, M, Matrix.of_apply, abelianHeightsDef_496, Germ.polynomial_rings_eq_lem_4394, Function.comp, id, div_eq_mul_inv]
    rw [artin_galois_mem_lem_24 _ (hvt b k).1 (h_step_hyp_8450 k).1, abs_ne_zero_lem _ (ht k).1.1 (h_step_hyp_8450 k).1 (matrix_linear_exists_lem_1318 k)]
  have matrix_linear_le_lem_796 : M.map 𝒢.z.val * M⁻¹.map 𝒢.z.val = 1 := by
    rw [← matrix_linear_eq_of_matrix_lem_472 _ _ _ (fun i j => (h_step_hyp_1040 i j).1) (fun i j => (h_step_hyp_16968 i j).1), Matrix.mul_nonsing_inv _ h_det_hyp_64]
    exact Matrix.map_one _ (artin_galois_eq_zero_lem_6 _) (tensor_liouville_eq_zero_lem_2 _)
  have h_det_ne_zero_hyp_36 : (M.map 𝒢.z.val).det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det matrix_linear_le_lem_796
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  refine ⟨M⁻¹, ?_⟩
  intro v'
  have hv' : ∀ i, v' i = ∑ b, M⁻¹ i b • v b := fun i => rfl
  have h_sum_hyp_218 : ∀ i k, v' i (t k) = if i = k then t k else 0 := by
    intro i k
    have h_eq_hyp_2232 : ∀ b, v b (t k) = M b k * t k := fun b => by simp [M, div_mul_cancel₀ _ (matrix_linear_exists_lem_1318 k)]
    rw [hv', sum_mem_lem_590]
    calc ∑ b, M⁻¹ i b * v b (t k) = (M⁻¹ * M) i k * t k := by
          rw [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by rw [h_eq_hyp_2232 b, mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ h_det_hyp_64, Matrix.one_apply]; split_ifs <;> simp
  refine ⟨fun i b => mono (by omega) (h_step_hyp_16968 i b), by rw [h_step_hyp_5184, h_step_hyp_36680], by rwa [← h_step_hyp_36680], ⟨?_, fun i j => ?_⟩,
    h_sum_hyp_218, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h := congrArg (fun d : Derivation ℚ 𝒢.K 𝒢.K => d (t k)) hg
    simp only [sum_mem_lem_590, h_sum_hyp_218, Derivation.zero_apply] at h
    simpa [matrix_linear_exists_lem_1318 k] using h
  · let y : κ ⊕ κ → 𝒢.K := Sum.elim (M⁻¹ i) fun b => v b (𝒢.T j)
    let Q : MvPolynomial (κ ⊕ κ) ℤ := ∑ b, MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inr b)
    have hQ : ConvexMeasurePermNs X (size (L + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 2)) Q := by
      refine matrix_linear_prop_of_mvpoly_poly_lem_526 hX ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => (mvpoly_poly_tot_deg_le_lem_258 _ _).1))
        ((Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.sum_le_of_mvpoly_poly_lem_54 _ _).trans
          ((Finset.sum_le_sum fun b _ => (mvpoly_poly_tot_deg_le_lem_258 _ _).2).trans ?_))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      omega
    have h := (hR F 𝒢 a X (L + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 2)).2.2.2.1 (κ ⊕ κ) y Q hs (by omega) hX
      (by rw [Fintype.card_sum]; have := abs_le_lem_356 a; omega)
      (by rintro (b | b); exacts [h_step_hyp_16968 i b, mono (by omega) (h_step_hyp_46974.2 b j)]) hQ
    have he : aeval y Q = v' i (𝒢.T j) := by simp [Q, y, hv']
    rw [← he]
    exact mono (by omega) h
  · intro hI i k
    have hmem : ∀ i, v' i ∈ Submodule.span 𝒢.K (Set.range v) := fun i =>
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (hI _ (hmem i) _ (hmem k))
    have h_step_hyp_14332 : ∀ j, ⁅v' i, v' k⁆ (t j) = 0 := by
      intro j
      rw [Derivation.commutator_apply, h_sum_hyp_218 k j, h_sum_hyp_218 i j]
      by_cases hkj : k = j <;> by_cases hij : i = j <;> simp [hkj, hij, h_sum_hyp_218]
    have hcM : Matrix.vecMul c M = 0 := by
      funext j
      have h1 := h_step_hyp_14332 j
      rw [← hc, sum_mem_lem_590] at h1
      simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply, ← mul_div_assoc]
      rw [← Finset.sum_div, h1, zero_div]
    have hc0 : c = 0 := by
      have h := congrArg (fun w => Matrix.vecMul w M⁻¹) hcM
      simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h_det_hyp_64, Matrix.vecMul_one,
        Matrix.zero_vecMul] using h
    rw [← hc, hc0]
    simp

end Arithmetic2.V.SharpForm
