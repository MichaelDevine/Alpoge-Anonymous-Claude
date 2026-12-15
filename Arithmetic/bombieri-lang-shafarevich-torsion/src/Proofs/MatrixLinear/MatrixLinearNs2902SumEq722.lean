module
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe
public import Proofs.MatrixLinear.SharpFormMatrixLinearPred110

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.MatrixLinearNs2902
open Matrix Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm
open Fintype (card)
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs)

theorem sum_eq_lem_722 {A : Type} [Field A] [CharZero A] {ι : Type} [Fintype ι]
    (c : ι → A)
    (d : ι → Derivation ℚ A A) (x : A) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := A) (M := A))
    (fun i => c i • d i) Finset.univ) x
  simpa only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply,
    smul_eq_mul] using h

def valDef_12 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (n : ℕ)
    (log_height_abs_le_lem : ∀ j : ℕ, 0 < j → j ≤ n → O.valuation (j : Ω) = 1) : CoreArithmeticNs88 O n where
  H := {x | x ≠ 0}
  ch := fun _ => 0
  ne_zero := fun h => h rfl
  unit := fun y hy => ⟨fun h => by simp [show y = 0 from h] at hy, by simp⟩
  mul := fun y hy y' hy' => ⟨mul_ne_zero hy hy', by simp⟩
  inv := fun y hy => inv_ne_zero hy
  root := fun y j hj _ hy h => hy (by simp [h, zero_pow hj.ne'])
  integral := fun _ _ => O.zero_mem
  nat := log_height_abs_le_lem

theorem matrix_linear_prop_of_sum_lem_64 {F : Type} [Field F] (𝒢 : Germ F) {b r N : ℕ} {γ ι : Type}
    {y : γ → 𝒢.K} {t : Fin r → 𝒢.K} {ξ : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K}
    {f : Fin N → 𝒢.K} (h_exists_hyp_278 : 𝒢.IsMatrixLinearPropPred52 b y t ξ v f) (hξ : ∀ l, ξ l ≠ 0)
    (hlift : CoreArithmeticNs144.ArtinGaloisStruct676) (D : Derivation ℚ 𝒢.K 𝒢.K) (I' : Fin r → ι)
    (W : Fin r → ι → 𝒢.K) (hW : ∀ i l, v i (ξ l) / ξ l = ∑ k, v i (ξ (I' k)) / ξ (I' k) * W k l)
    (O : ValuationSubring (AlgebraicClosure 𝒢.K))
    (log_height_abs_le_lem : ∀ j : ℕ, 0 < j → j ≤ b → O.valuation (j : AlgebraicClosure 𝒢.K) = 1)
    (hf : ∀ m, algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (D (f m) / f m) ∈ O)
    (h_det_mem_hyp_6 : ∀ k l, algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (W k l) ∈ O) (l : ι) :
    algebraMap 𝒢.K (AlgebraicClosure 𝒢.K)
      (D (ξ l) / ξ l - ∑ k, D (ξ (I' k)) / ξ (I' k) * W k l) ∈ O := by
  classical
  set φ := algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) with hφ
  obtain ⟨D', hD'⟩ := hlift 𝒢.K D
  choose v' hv' using fun i => hlift 𝒢.K (v i)
  simp only [← hφ] at hD' hv'
  by_contra hg
  set g := φ (D (ξ l) / ξ l - ∑ k, D (ξ (I' k)) / ξ (I' k) * W k l) with h_step_hyp_50890
  have hg0 : g ≠ 0 := fun h => hg (h ▸ O.zero_mem)
  have hπ : O.valuation g⁻¹ < 1 := by
    have h1 : ¬ O.valuation g ≤ 1 := fun h => hg ((O.valuation_le_one_iff g).mp h)
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge h1)
  have zmodDef_48 : ∀ x : 𝒢.K, φ x ∈ O → O.valuation (g⁻¹ * φ x) < 1 := fun x hx => by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hπ ((O.valuation_le_one_iff _).mpr hx)
  obtain ⟨c, hc⟩ := h_exists_hyp_278 v' (fun i x => hv' i x) O (valDef_12 O b log_height_abs_le_lem) (g⁻¹ • D')
    (fun P _ => eq_or_ne _ _) (fun m => by
      by_cases h0 : f m = 0
      · left; simp [h0]
      · right
        refine ⟨(map_ne_zero φ).mpr h0, ?_⟩
        have e : (g⁻¹ • D') (φ (f m)) / φ (f m) - (valDef_12 O b log_height_abs_le_lem).ch (φ (f m)) =
            g⁻¹ * φ (D (f m) / f m) := by
          simp [valDef_12, hD', map_div₀, mul_div_assoc]
        rw [e]
        exact zmodDef_48 _ (hf m))
  set e : ι → AlgebraicClosure 𝒢.K := fun l' =>
    g⁻¹ * φ (D (ξ l') / ξ l') + ∑ i, c i * φ (v i (ξ l') / ξ l') with h_step_hyp_48986
  have he : ∀ l', O.valuation (e l') < 1 := fun l' => by
    rcases hc l' with h | ⟨_, h⟩
    · exact absurd ((map_eq_zero φ).mp h) (hξ l')
    · convert h using 2
      simp only [h_step_hyp_48986, valDef_12, sub_zero, ← hφ, Derivation.add_apply, Derivation.smul_apply,
        sum_eq_lem_722, smul_eq_mul, hD', hv', map_div₀, add_div,
        Finset.sum_div, mul_div_assoc]
  have key : g⁻¹ * g = e l - ∑ k, e (I' k) * φ (W k l) := by
    have h_step_hyp_15368 : ∀ i, φ (v i (ξ l) / ξ l) = ∑ k, φ (v i (ξ (I' k)) / ξ (I' k)) * φ (W k l) :=
      fun i => by rw [hW i l]; simp [map_sum, map_mul]
    simp only [h_step_hyp_50890, h_step_hyp_48986, map_sub, map_sum, map_mul, h_step_hyp_15368, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_sub]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k i => c i * φ (v i (ξ (I' k)) / ξ (I' k)) * φ (W k l))]
    simp only [mul_assoc]
    ring
  have h1 : O.valuation (g⁻¹ * g) < 1 := by
    rw [key]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (he l) ?_)
    refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le (he _) ((O.valuation_le_one_iff _).mpr (h_det_mem_hyp_6 k l))
  rw [inv_mul_cancel₀ hg0, map_one] at h1
  exact lt_irrefl _ h1

theorem matrix_linear_prop_lem_2544 {K : Type} [Field K] [CharZero K] {μ : Type}
    (y : μ → K) (h : K)
    (H : ∀ O : ValuationSubring (AlgebraicClosure K), (∀ q : ℚ, (q : AlgebraicClosure K) ∈ O) →
      (∀ m, algebraMap K (AlgebraicClosure K) (y m) ∈ O) →
        algebraMap K (AlgebraicClosure K) h ∈ O) :
    IsIntegral (Algebra.adjoin ℚ (Set.range y)) h := by
  set R := Algebra.adjoin ℚ (Set.range y)
  let φ : K →ₐ[ℚ] AlgebraicClosure K := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have hφ : Function.Injective φ := φ.toRingHom.injective
  let s : Set (AlgebraicClosure K) :=
    Set.range (fun m => algebraMap K (AlgebraicClosure K) (y m)) ∪
      Set.range (fun q : ℚ => (q : AlgebraicClosure K))
  have h1 : algebraMap K (AlgebraicClosure K) h ∈
      (integralClosure (Subring.closure s) (AlgebraicClosure K)).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro V
    apply H V.1
    · intro q; exact V.2 (Or.inr ⟨q, rfl⟩)
    · intro m; exact V.2 (Or.inl ⟨m, rfl⟩)
  have h2 : IsIntegral (Subring.closure s) (algebraMap K (AlgebraicClosure K) h) := h1
  have hle : Subring.closure s ≤ (R.map φ).toSubring := by
    rw [Subring.closure_le]
    rintro x (⟨m, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨y m, Algebra.subset_adjoin ⟨m, rfl⟩, rfl⟩
    · have := (R.map φ).algebraMap_mem q
      simpa using this
  let e := Subalgebra.equivMapOfInjective R φ hφ
  let g : Subring.closure s →+* R :=
    { toFun := fun x => e.symm ⟨x.1, hle x.2⟩
      map_one' := by
        rw [← map_one e.symm]; rfl
      map_mul' := fun x x' => by
        rw [← map_mul e.symm]; rfl
      map_zero' := by
        rw [← map_zero e.symm]; rfl
      map_add' := fun x x' => by
        rw [← map_add e.symm]; rfl }
  have hg : ∀ x : Subring.closure s, φ (g x : K) = x := by
    intro x
    calc φ (g x : K) = ((e (g x) : R.map φ) : AlgebraicClosure K) := rfl
      _ = x := congrArg Subtype.val (e.apply_symm_apply ⟨x.1, hle x.2⟩)
  obtain ⟨p, hp, he⟩ := h2
  refine ⟨p.map g, hp.map g, ?_⟩
  apply hφ
  rw [map_zero, Polynomial.eval₂_map]
  have key : (φ : K →+* AlgebraicClosure K).comp ((algebraMap R K).comp g) =
      algebraMap (Subring.closure s) (AlgebraicClosure K) := by
    ext x; exact hg x
  have := Polynomial.hom_eval₂ p ((algebraMap R K).comp g) (φ : K →+* AlgebraicClosure K) h
  rw [key] at this
  rw [show φ (Polynomial.eval₂ ((algebraMap R K).comp g) h p) =
    (φ : K →+* AlgebraicClosure K) (Polynomial.eval₂ ((algebraMap R K).comp g) h p) from rfl, this]
  exact he

theorem sum_eq_of_matrix_det_lem_14 {F β ι μ κ : Type} [Field F] [Fintype β] [DecidableEq β] [Fintype κ]
    [DecidableEq κ] (IsSchemesCurvesNeZeroPred6 : μ → F) (h_step_hyp_32354 : ι → F) (matrixLinearDef_644 : Matrix β μ F) (h_matrix_hyp_6 : Matrix β ι F)
    (MatrixLinearNs2518 : Matrix κ ι F) (If : β → μ) (h_step_hyp_36496 : κ → ι) (hu : (abelianHeightsDef_496 IsSchemesCurvesNeZeroPred6 matrixLinearDef_644 If).det ≠ 0) (C : β → F)
    (l : ι) :
    ((-((fun k => (C ᵥ* h_matrix_hyp_6) (h_step_hyp_36496 k) / h_step_hyp_32354 (h_step_hyp_36496 k)) ᵥ* (abelianHeightsDef_496 h_step_hyp_32354 MatrixLinearNs2518 h_step_hyp_36496)⁻¹)) ᵥ* MatrixLinearNs2518 + C ᵥ* h_matrix_hyp_6) l /
        h_step_hyp_32354 l =
      ∑ a, (C ᵥ* matrixLinearDef_644) (If a) / IsSchemesCurvesNeZeroPred6 (If a) * (((abelianHeightsDef_496 IsSchemesCurvesNeZeroPred6 matrixLinearDef_644 If)⁻¹ * h_matrix_hyp_6) a l / h_step_hyp_32354 l -
        ∑ k, ((abelianHeightsDef_496 IsSchemesCurvesNeZeroPred6 matrixLinearDef_644 If)⁻¹ * h_matrix_hyp_6) a (h_step_hyp_36496 k) / h_step_hyp_32354 (h_step_hyp_36496 k) *
          (((abelianHeightsDef_496 h_step_hyp_32354 MatrixLinearNs2518 h_step_hyp_36496)⁻¹ * MatrixLinearNs2518) k l / h_step_hyp_32354 l)) := by
  set PolynomialRingsNs654 := abelianHeightsDef_496 IsSchemesCurvesNeZeroPred6 matrixLinearDef_644 If
  set CombinatoricsGraphNs820 := abelianHeightsDef_496 h_step_hyp_32354 MatrixLinearNs2518 h_step_hyp_36496
  set c : β → F := fun a => (C ᵥ* matrixLinearDef_644) (If a) / IsSchemesCurvesNeZeroPred6 (If a) with h_step_hyp_53444
  have hc : C ᵥ* PolynomialRingsNs654 = c := by
    ext a
    simp only [PolynomialRingsNs654, c, abelianHeightsDef_496, Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_div,
      mul_div_assoc]
  have hC : C = c ᵥ* PolynomialRingsNs654⁻¹ := by
    rw [← hc, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),
      Matrix.vecMul_one]
  have h_step_hyp_10990 : C ᵥ* h_matrix_hyp_6 = c ᵥ* (PolynomialRingsNs654⁻¹ * h_matrix_hyp_6) := by rw [← Matrix.vecMul_vecMul, ← hC]
  change _ = ∑ a, c a * _
  rw [Matrix.neg_vecMul, Matrix.vecMul_vecMul, h_step_hyp_10990]
  simp only [Pi.add_apply, Pi.neg_apply, Matrix.vecMul, dotProduct]
  rw [neg_add_eq_sub, sub_div, Finset.sum_div, Finset.sum_div]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_div, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring


theorem polynomial_rings_mem_lem_6 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)
    (hz : Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs82 z) {g x : K} (hg : g ∈ z.A) (hx : x ∈ z.A)
    (hx0 : z.val x ≠ 0) : g / x ∈ z.A ∧ z.val (g / x) = z.val g / z.val x := by
  have hxi : x⁻¹ ∈ z.A := hz x hx hx0
  have hx' : x ≠ 0 := fun h => hx0 (by rw [h]; exact artin_galois_eq_zero_lem_6 z)
  have hinv : z.val x⁻¹ = (z.val x)⁻¹ := by
    have h1 := artin_galois_mem_lem_24 z hx hxi
    rw [mul_inv_cancel₀ hx', tensor_liouville_eq_zero_lem_2] at h1
    exact (inv_eq_of_mul_eq_one_right h1.symm).symm
  rw [div_eq_mul_inv]
  exact ⟨z.A.mul_mem hg hxi, by rw [artin_galois_mem_lem_24 z hg hxi, hinv, div_eq_mul_inv]⟩

theorem matrix_linear_ne_zero_of_det_lem_4 {F : Type} [Field F] (𝒢 : Germ F) {κ ι : Type} [Fintype κ]
    [DecidableEq κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (x : ι → 𝒢.K) (I : κ → ι)
    (hx : ∀ l, x l ∈ 𝒢.z.A ∧ 𝒢.z.val (x l) ≠ 0) (hvx : ∀ a l, v a (x l) ∈ 𝒢.z.A)
    (h : (abelianHeightsDef_496 (𝒢.z.val ∘ x) (𝒢.polynomial_rings_eq_lem_4394 v x) I).det ≠ 0) : abelianHeightsDef_608 v (x ∘ I) ≠ 0 := by
  intro h0
  have hd := det_mem_of_matrix_lem_30 𝒢.z (Matrix.of fun a i => v a ((x ∘ I) i) / (x ∘ I) i)
    (fun a i => (polynomial_rings_mem_lem_6 𝒢.z 𝒢.isLocal (hvx a (I i)) (hx (I i)).1 (hx (I i)).2).1)
  have hm : (Matrix.of fun a i => v a ((x ∘ I) i) / (x ∘ I) i).map 𝒢.z.val =
      abelianHeightsDef_496 (𝒢.z.val ∘ x) (𝒢.polynomial_rings_eq_lem_4394 v x) I := by
    ext a i
    simp only [Matrix.map_apply, Matrix.of_apply, Function.comp_apply, abelianHeightsDef_496, Germ.polynomial_rings_eq_lem_4394]
    exact (polynomial_rings_mem_lem_6 𝒢.z 𝒢.isLocal (hvx a (I i)) (hx (I i)).1 (hx (I i)).2).2
  apply h
  rw [← hm, ← hd.2]
  unfold abelianHeightsDef_608 at h0
  rw [h0, artin_galois_eq_zero_lem_6]

theorem lin_indep_prop_of_submodule_lem_4 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F)
    (h_step_hyp_9506 : IsWittTeichmullerMvpolyEqPred) {a X L r : ℕ} (h_le_hyp_4028 : 𝒢.SchemesCurvesNs180 a X L 2) {ι : Type} [Fintype ι]
    (hι : card ι ≤ a) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (ξ : ι → 𝒢.K) (I : Fin r → ι)
    (hreg : ∀ i l, 𝒢.MatrixLinearNs2330 X L (v i (ξ l))) (h_step_hyp_5298 : abelianHeightsDef_608 v (ξ ∘ I) ≠ 0) :
    LinearIndependent F (𝒢.polynomial_rings_eq_lem_4394 v ξ).row := by
  classical
  set M : Matrix (Fin r) ι 𝒢.K := Matrix.of fun i l => v i (ξ l) with hM
  have h_lin_indep_hyp_86 : LinearIndependent 𝒢.K M.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have core_arithmetic_eq_lem_15176 : g ᵥ* (Matrix.of fun a i => v a ((ξ ∘ I) i) / (ξ ∘ I) i) = 0 := by
      ext j
      have := congrFun hg (I j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, hM, Matrix.of_apply,
        Pi.zero_apply] at this
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply,
        ← mul_div_assoc, ← Finset.sum_div, this, zero_div]
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero h_step_hyp_5298 core_arithmetic_eq_lem_15176)
  have h1 := (h_step_hyp_9506 F 𝒢 a X L h_le_hyp_4028).1 (Fin r) ι M hι fun i j => hreg i j
  have h2 : M.map 𝒢.z.val = 𝒢.polynomial_rings_eq_lem_4394 v ξ := by ext i l; rfl
  rw [h2, h_lin_indep_hyp_86.rank_matrix, Matrix.rank_eq_finrank_span_row] at h1
  exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank]; exact h1.symm)


theorem matrix_linear_le_lem_86 (r a : ℕ) : a * a ≤ polynomialRingsDef_442 r a := by
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h2 : 2 * (Nat.log 2 a + 1) ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    Nat.mul_le_mul ((by norm_num : 2 ≤ 32).trans (Nat.le_self_pow (by omega) 32)) (by omega)
  calc a * a ≤ 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 a + 1) := Nat.mul_le_mul h1.le h1.le
    _ = 2 ^ (2 * (Nat.log 2 a + 1)) := by rw [← pow_add]; ring_nf
    _ ≤ polynomialRingsDef_442 r a := Nat.pow_le_pow_right (by norm_num) h2

theorem matrix_linear_le_lem_834 (r a : ℕ) : 4 ≤ polynomialRingsDef_442 r a := by
  have h2 : 2 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    (by omega : 2 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ polynomialRingsDef_442 r a     := Nat.pow_le_pow_right (by norm_num) h2

theorem polynomial_rings_le_lem_1210 (r a : ℕ) : a ≤ polynomialRingsDef_442 r a := by
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h2 : Nat.log 2 a + 1 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) := by
    have : 1 ≤ 32 ^ (r + 2) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2)

theorem matrix_linear_le_lem_992 {r a a' : ℕ} (ha' : polynomialRingsDef_442 r a ^ 2 ≤ a') :
    polynomialRingsDef_442 r a ≤ a' := by
  have := matrix_linear_le_lem_834 r a
  nlinarith

theorem matrix_linear_le_lem_52 {r a a' : ℕ} (ha' : polynomialRingsDef_442 r a ^ 2 ≤ a') : 1 ≤ a' := by
  have := matrix_linear_le_lem_834 r a
  have := matrix_linear_le_lem_992 ha'
  omega

theorem matrix_linear_le_lem_1814 {a a' r N n : ℕ} (hN : N ≤ 2 * polynomialRingsDef_442 r a)
    (hn : n ≤ a) (hr : r ≤ a) (ha' : polynomialRingsDef_442 r a ^ 2 ≤ a') : N + r * n ≤ a' := by
  have h1 := matrix_linear_le_lem_86 r a
  have h2 := matrix_linear_le_lem_834 r a
  have h3 : r * n ≤ a * a := Nat.mul_le_mul hr hn
  have h4 : 3 * polynomialRingsDef_442 r a ≤ polynomialRingsDef_442 r a ^ 2 := by nlinarith
  omega

theorem matrix_linear_le_lem_1588 (a' L r : ℕ) (hr : r ≤ a') :
    L + sumDef_256 a' 1 + sumDef_256 a' 3 + sumDef_256 a' 2 + (r + 6) * sumDef_256 a' 1 + sumDef_256 a' 4 + 1 ≤
      L + sumDef_256 a' 6 := by
  simp only [sumDef_256, pow_one]
  set c := 1000 * (a' + 1) with hc
  have hc1 : 1000 ≤ c := by omega
  have hrc : r + 6 ≤ c := by omega
  have hc0 : 0 < c := by omega
  have e1 : c ≤ c ^ 5 := by
    calc c = c ^ 1 := (pow_one c).symm
      _ ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have e2 : c ^ 2 ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have matrix_linear_eq_lem_9940 : c ^ 3 ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have matrix_linear_eq_lem_662 : c ^ 4 ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have e0 : 1 ≤ c ^ 5 := Nat.one_le_pow _ _ hc0
  have coreArithmeticDef_1504 : (r + 6) * c ≤ c ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right c hrc
  have core_arithmetic_eq_lem_18972 : 6 * c ^ 5 ≤ c ^ 6 := by
    rw [pow_succ, mul_comm 6]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem matrix_linear_le_lem_1226 (L : ℕ) : 2 * size L ≤ size (L + 1) := by
  have h := polynomial_rings_le_lem_734 L
  have e : size (L + 1) = size L * size L := by
    unfold size
    rw [pow_succ, pow_mul, sq]
  rw [e]
  exact Nat.mul_le_mul_right _ h

theorem matrix_linear_le_lem_1544 {n X L : ℕ} (hX : 2 ≤ X) (h : n ≤ L) : n ≤ X ^ size L :=
  calc n ≤ L := h
    _ ≤ size L := abelian_heights_le_lem_18 L
    _ ≤ 2 ^ size L := Nat.lt_two_pow_self.le
    _ ≤ X ^ size L := Nat.pow_le_pow_left hX _


theorem sum_eq_of_matrix_lem_68 {K : Type} [Field K] [CharZero K] {r : ℕ} {ι : Type}
    (v : Fin r → Derivation ℚ K K) (P : Matrix (Fin r) (Fin r) K) (ξ : ι → K) (I : Fin r → ι)
    (hξ : ∀ l, ξ l ≠ 0)
    (h_sum_hyp_218 : ∀ i k, (∑ b, P i b • v b) (ξ (I k)) = if i = k then ξ (I k) else 0) (i : Fin r)
    (l : ι) :
    v i (ξ l) / ξ l = ∑ k, v i (ξ (I k)) / ξ (I k) * ((∑ b, P k b • v b) (ξ l) / ξ l) := by
  set G : Matrix (Fin r) (Fin r) K := Matrix.of fun i k => v i (ξ (I k)) / ξ (I k) with hG
  have hPG : P * G = 1 := by
    ext i k
    have h := h_sum_hyp_218 i k
    rw [sum_eq_lem_722] at h
    simp only [Matrix.mul_apply, hG, Matrix.of_apply, Matrix.one_apply, ← mul_div_assoc,
      ← Finset.sum_div, h]
    split_ifs <;> simp [hξ]
  have h_eq_hyp_2758 : G * P = 1 := mul_eq_one_comm.mp hPG
  have e : ∀ b, ∑ k, G i k * P k b = if i = b then 1 else 0 := fun b => by
    have h := congrFun (congrFun h_eq_hyp_2758 i) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc v i (ξ l) / ξ l = ∑ b, (∑ k, G i k * P k b) * (v b (ξ l) / ξ l) := by
        simp [e]
    _ = ∑ k, ∑ b, G i k * P k b * (v b (ξ l) / ξ l) := by
        rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ k, v i (ξ (I k)) / ξ (I k) * ((∑ b, P k b • v b) (ξ l) / ξ l) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sum_eq_lem_722, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hG, Matrix.of_apply]
        ring

theorem sum_le_lem_154 {F : Type} [Field F] {κ : Type}
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (s : Finset κ) (x : κ → F)
    (hx : ∀ i ∈ s, w (x i) ≤ 1) : w (∑ i ∈ s, x i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hw _ _).trans (max_le (hx i (Finset.mem_insert_self i s))
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj)))


theorem matrix_linear_le_of_mvpoly_poly_lem_52 {F : Type} [Field F] (𝒢 : Germ F) {a X : ℕ}
    (matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ L : ℕ, ∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a →
      a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a → (∀ l, 𝒢.MatrixLinearNs2330 X L (y l)) → ConvexMeasurePermNs X (size L) P →
        𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) (MvPolynomial.aeval y P))
    (hs : 𝒢.s ≤ a) (ha : 0 < a) (hX : 2 ≤ X) {κ : Type} (g : κ → 𝒢.K) (t : Finset κ) :
    ∀ L : ℕ, a ≤ L → (∀ k ∈ t, 𝒢.MatrixLinearNs2330 X L (g k)) →
      𝒢.MatrixLinearNs2330 X (L + (t.card + 1) * sumDef_256 a 1) (∑ k ∈ t, g k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro L h_lt_hyp_154 _
    have h := matrix_linear_eq_of_mvpoly_poly_lem_444 L (Fin 0) Fin.elim0 (MvPolynomial.C 0) hs h_lt_hyp_154 hX (by simp)
      (fun l => l.elim0) (mvpoly_poly_prop_lem_94 (mvpoly_poly_le_lem_124 L) 0 (by simp))
    simpa using h
  | insert i t hi ih =>
    intro L h_lt_hyp_154 hg
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h1 := ih L h_lt_hyp_154 fun k hk => hg k (Finset.mem_insert_of_mem hk)
    have h2 : 𝒢.MatrixLinearNs2330 X (L + (t.card + 1) * sumDef_256 a 1) (g i) :=
      𝒢.polynomial_rings_le_lem_1544 (by omega) le_rfl (by omega) (hg i (Finset.mem_insert_self i t))
    have h3 := matrix_linear_prop_lem_726 𝒢 (matrix_linear_eq_of_mvpoly_poly_lem_444 _) hs ha (by omega) hX h2 h1
    rw [show L + (t.card + 1 + 1) * sumDef_256 a 1 = L + (t.card + 1) * sumDef_256 a 1 + sumDef_256 a 1 by ring]
    exact h3


end Arithmetic2.V.SharpForm.MatrixLinearNs2902
