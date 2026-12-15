module
public import Proofs.ComplexAnalytic.EDetZmodNe
public import Proofs.MatrixLinear.EPolynomialRingsExists
import all Proofs.MatrixLinear.CorollariesCoreArithmeticLe
import all Proofs.ComplexAnalytic.CorollariesComplexAnalyticEqPart2
import all Proofs.CoreArithmetic.CorollariesDiscrDetCard
import all Proofs.ComplexAnalytic.CorollariesConvexMeasureExistsPart2

@[expose] public section

namespace AbelianHeightsNs304.E
open Corollaries hiding primeDef_196 CoreArithmeticNs3226 injDegDef prodZmodDef sumZmodDef_16 sumZmodDef_18 sumZmodDef combinatoricsGraphDef_172 combinatoricsGraphDef_58
  sumDef_356 discrDef_4 combinatoricsGraphDef_222 combinatoricsGraphDef_288 combinatoricsGraphDef_574 sumZmodDef_20 mvpolyPolyMvpolyDef_148 detSumZmodDef ComplexAnalyticNs148
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : primeDef_196 p} {F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : CoreArithmeticNs30 p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p}
  {m : CoreArithmeticNs30 p → Fin r → Fin r → matrixZmodPrimeDef p} {R : CoreArithmeticNs30 p → ℍ → ℍ → ℂ}

variable {ι : Type} [Fintype ι] {V : ι → CoreArithmeticNs30 p}

def AbsVariant (V : ι → CoreArithmeticNs30 p) (t : ℕ × ℕ) : Prop :=
  (∀ z, (V z).ArtinGaloisNs846 t) ∧ ∀ g h : SL(2, ZMod p), ∃ e : ι ≃ ι, ∀ z, V (e z) = g.1 * V z * h.1
def polynomialRingsDef_500 (V : ι → CoreArithmeticNs30 p) (c : primeDef_196 p) (a : ℕ) (b : ZMod p) (d : ℕ) : ℕ := ∑ ψ, 24 * (injDegDef c (V ψ) a b d).toNat
noncomputable def sumDef_384 (c : primeDef_196 p) (V : ι → CoreArithmeticNs30 p) (Y : MatrixLinearNs2774) : ℤ := ∑ ψ, mvpolyPolyMvpolyDef_148 c (V ψ) Y.adjugate
noncomputable def matrixLinearDef_338 (c : primeDef_196 p) (N₀ : ℕ) (ψ : CoreArithmeticNs30 p) (τ : ℍ) : ℂ := (p : ℂ) ^ (12 * IsAbelianHeightsLePred24 0 c ψ none) * matrixLinearDef_374 1 c ψ N₀ τ
def MatrixZmodStruct16 (t : ℕ × ℕ) (c : primeDef_196 p) (N₀ : ℕ) : Prop := ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ (g : SL(2, ℤ)) τ,
  matrixLinearDef_338 c N₀ (g.1.map ((↑) : ℤ → ZMod p) * ψ) (g • τ) = matrixLinearDef_338 c N₀ ψ τ

theorem prod_eq_lem_298 (O : AbsVariant V t) {L₁ : ι → ℂ} (hu₁ : ∀ ψ, ConvexMeasureAlgebraNs p (matrixLinearDef_338 c N₀ (V ψ)) (L₁ ψ)) (hU : MatrixZmodStruct16 t c N₀) {σ : ℍ}
    (hσ : 1 / 3 < σ.im) : ∏ ψ, matrixLinearDef_338 c N₀ (V ψ) σ = ∏ ψ, L₁ ψ := by
  refine (ConvexMeasureAlgebraNs.sum_prod_mem_of_mvpoly_poly_lem fun ψ _ => hu₁ ψ).complex_analytic_eq_lem_574 (M := 1) (fun g τ => ?_) (fun _ _ => rfl) mdifferentiable_const
    one_ne_zero (fun τ _ => (mul_one _).symm) hσ
  obtain ⟨e, he⟩ := O.2 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1
  refine (Fintype.prod_equiv e _ _ fun ψ => ?_).symm
  rw [he, Matrix.SpecialLinearGroup.coe_one, CoreArithmeticNs30.matrix_linear_eq_lem_152]
  exact (hU _ (O.1 ψ) g τ).symm

theorem det_le_lem_28 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t) {X : MatrixLinearNs2774} (hX : 0 < X.det) :
    0 ≤ mvpolyPolyMvpolyDef_148 c ψ X ∧ mvpolyPolyMvpolyDef_148 c ψ X ≤ 2 * N₀ * wt t.1 t.2 ψ (zmodZmodDef p X) X.det := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hX.le
  have := H.complex_analytic_le_lem_56 hψ (k := k) (by omega) (zmodZmodDef p X)
  rw [mvpolyPolyMvpolyDef_148, hk]
  split_ifs
  exacts [⟨le_rfl, (Int.cast_le.2 this.1).trans this.2⟩, this]

private theorem det_sum_mem_of_zmod_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (O : AbsVariant V t) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ZMod p) : (polynomialRingsDef_500 V c a b d : ℤ) = 24 *
      ∑ ψ, injDegDef c (V ψ) a b d := by
  rw [polynomialRingsDef_500, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  rw [Nat.cast_mul, Int.toNat_of_nonneg (complex_analytic_ne_zero_of_zmod_lem_6 H (O.1 ψ) ha hd b).1,
    Nat.cast_ofNat]

private theorem matrix_linear_eq_zero_of_zmod_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (O : AbsVariant V t) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ZMod p) : 2 * p ∣ polynomialRingsDef_500 V c a b d ∧ (m₀ < a * d → polynomialRingsDef_500 V c a b d = 0) ∧
      (¬ p ∣ a → polynomialRingsDef_500 V c a b d = polynomialRingsDef_500 V c a 0 d) := by
  refine ⟨Int.natCast_dvd_natCast.1 ?_, fun h => Finset.sum_eq_zero fun ψ hψ => ?_, fun h => ?_⟩
  · rw [det_sum_mem_of_zmod_lem H O ha hd]
    exact (Finset.dvd_sum fun ψ hψ =>
      (H.2.2 _ (O.1 ψ)).2.2.1 _ _).mul_left _
  · rw [injDegDef, (H.2.2 _ (O.1 ψ)).2.2.2.1 _ _
      (neg_lt_neg (by exact_mod_cast h))]
    rfl
  · have ha' : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    let u : SL(2, ZMod p) := ⟨!![1, (a : ZMod p)⁻¹ * b; 0, 1], by simp⟩
    obtain ⟨e, he⟩ := O.2 1 u
    have hu : zmodZmodDef_224 (p := p) a 0 d * u.1 = zmodZmodDef_224 a b d := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u, zmodZmodDef_224, Matrix.mul_apply, Fin.sum_univ_two, ha']
    refine (Fintype.sum_equiv e _ _ fun ψ => ?_).symm
    rw [injDegDef, injDegDef, he,
      ← (H.2.2 _ (O.1 ψ)).2.2.2.2.2.2.2.1 1 u _ (zmodZmodDef_224 a 0 d), ← hu]
    simp

private theorem zmod_eq_zero_lem_46 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (O : AbsVariant V t) {a b d : ℕ} (ha : 0 < a)
    (hb : b < d) : (24 * sumDef_384 c V !![(a : ℤ), b; 0, d]).toNat =
      if b = 0 ∧ a = d ∧ p ∣ d then 0 else polynomialRingsDef_500 V c d (-(b : ZMod p)) a := by
  have hd : 0 < d := Nat.zero_lt_of_lt hb
  have hiff : (∃ (k : ℤ) (g : SL(2, ℤ)), (!![(a : ℤ), b; 0, d]).adjugate = (p * k) • g.1) ↔
      b = 0 ∧ a = d ∧ p ∣ d := by
    constructor
    · rintro ⟨k, g, hg⟩
      have e := fun i j => congrFun (congrFun hg i) j
      have h_step_hyp_49946 : (d : ℤ) = p * k * g 0 0 := by simpa using e 0 0
      have matrix_linear_le_lem_662 : -(b : ℤ) = p * k * g 0 1 := by simpa using e 0 1
      have h_step_hyp_13094 : (a : ℤ) = p * k * g 1 1 := by simpa using e 1 1
      have hk : (p : ℤ) * k ≠ 0 := fun h => by rw [h] at h_step_hyp_49946; omega
      have h_step_hyp_48100 : g 1 0 = 0 := (mul_eq_zero.1 (show (p * k : ℤ) * g 1 0 = 0 by
        simpa only [Matrix.smul_apply, smul_eq_mul] using
          (e 1 0).symm.trans (by simp))).resolve_left hk
      have diff_det_eq_of_matrix_lem_6 : g 0 0 * g 1 1 = 1 := by
        have := g.det_coe
        rwa [Matrix.det_fin_two, h_step_hyp_48100, mul_zero, sub_zero] at this
      have hdb : (d : ℤ) ∣ b := ⟨-(g 1 1 * g 0 1), by
        rw [h_step_hyp_49946]; linear_combination -matrix_linear_le_lem_662 + (p * k * g 0 1) * diff_det_eq_of_matrix_lem_6⟩
      refine ⟨Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 hdb) hb, ?_,
        Int.natCast_dvd_natCast.1 ⟨k * g 0 0, by rw [h_step_hyp_49946]; ring⟩⟩
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' diff_det_eq_of_matrix_lem_6 with h | h <;> simp only [h] at h_step_hyp_49946 h_step_hyp_13094 <;>
        omega
    · rintro ⟨rfl, rfl, k, rfl⟩
      refine ⟨k, 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  simp only [sumDef_384, mvpolyPolyMvpolyDef_148, hiff]
  split_ifs
  · simp
  · rw [← Int.toNat_natCast (polynomialRingsDef_500 _ _ _ _ _), det_sum_mem_of_zmod_lem H O hd ha]
    congr 4
    funext ψ
    rw [injDegDef]
    congr 1
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [zmodZmodDef_224]

theorem det_sum_mem_lem_2 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (O : AbsVariant V t) :
    ∑ ψ, sumDef_356 c (V ψ) m₀ =
      (∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then polynomialRingsDef_500 V c a 0 a else 0 : ℕ) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have h1 : ∑ k ∈ Finset.Icc 1 m₀, polynomialRingsDef_500 V c (p * k) 0 (p * k) =
      ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then polynomialRingsDef_500 V c a 0 a else 0 := by
    refine Finset.sum_bij_ne_zero (fun k _ _ => p * k) (fun k hk h => ?_)
      (fun _ _ _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp0 h) (fun a ha h => ?_) fun _ _ _ => by simp
    · have hk' : 0 < p * k := Nat.mul_pos hp0 (Finset.mem_Icc.1 hk).1
      exact Finset.mem_Icc.2 ⟨hk', (Nat.le_mul_self _).trans
        (not_lt.1 fun h' => h ((matrix_linear_eq_zero_of_zmod_lem H O hk' hk' 0).2.1 h'))⟩
    · obtain ⟨⟨k, rfl⟩, h⟩ := ite_ne_right_iff.1 h
      rw [Finset.mem_Icc] at ha
      exact ⟨k, Finset.mem_Icc.2 ⟨Nat.pos_of_mul_pos_left ha.1,
        (Nat.le_mul_of_pos_left k hp0).trans ha.2⟩, h, rfl⟩
  rw [← h1, Nat.cast_sum]
  simp only [sumDef_356, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : 0 < p * k := Nat.mul_pos hp0 (Finset.mem_Icc.1 hk).1
  have h0 : zmodZmodDef_224 (p := p) (p * k : ℕ) 0 (p * k : ℕ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [zmodZmodDef_224]
  simp only [det_sum_mem_of_zmod_lem H O hk' hk', Finset.mul_sum, injDegDef, h0, sq]

theorem det_prod_zmod_mem_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (O : AbsVariant V t) (T σ : ℂ) :
    ∏ ψ,
      (∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * T ^ a) ^ injDegDef c (V ψ) a b d) ^ 24 =
      (∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ IsCoreArithmeticLtPred88 k,
        (T ^ p - qParam 1 ((x.1 * σ + x.2.1) / x.2.2)) ^
          (24 * sumDef_384 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat) *
        (T ^ p - qParam 1 σ) ^
          ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then polynomialRingsDef_500 V c a 0 a else 0 := by
  rw [prod_mem_lem_304, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  · simp only [← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun a ha => ?_
    have ha0 : 0 < a := (Finset.mem_Icc.1 ha).1
    have h1 : (T ^ p - qParam 1 σ) ^ (if p ∣ a then polynomialRingsDef_500 V c a 0 a else 0) =
        ∏ d ∈ Finset.Icc 1 m₀, ∏ b ∈ Finset.range a, if b = 0 ∧ d = a ∧ p ∣ a then
          (T ^ p - qParam 1 σ) ^ polynomialRingsDef_500 V c a 0 a else 1 := by
      simp [ite_and, ha0, ha]
    rw [h1, ← Finset.prod_mul_distrib, Finset.prod_comm]
    refine Finset.prod_congr rfl fun d hd => ?_
    have core_arithmetic_exists_lem_828 : 0 < d := (Finset.mem_Icc.1 hd).1
    rw [← Finset.prod_mul_distrib, Finset.prod_comm]
    refine (Finset.prod_congr rfl fun b _ => ?_).trans ((prod_zmod_mem_lem ha0 d (polynomialRingsDef_500 V c a · d)
      (fun b => (matrix_linear_eq_zero_of_zmod_lem H O ha0 core_arithmetic_exists_lem_828 b).1)
      (fun h b => (matrix_linear_eq_zero_of_zmod_lem H O ha0 core_arithmetic_exists_lem_828 b).2.2 h) T σ).trans
      (Finset.prod_congr rfl fun b hb => ?_))
    · rw [polynomialRingsDef_500, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun ψ hψ => ?_
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
        (complex_analytic_ne_zero_of_zmod_lem_6 H (O.1 ψ) ha0 core_arithmetic_exists_lem_828 b).1
      rw [hn, zpow_natCast, Int.toNat_natCast, ← pow_mul, mul_comm n]
    · rw [zmod_eq_zero_lem_46 H O core_arithmetic_exists_lem_828 (Finset.mem_range.1 hb)]
      split_ifs with h
      · obtain ⟨rfl, rfl, -⟩ := h
        simp [ha0.ne']
      · rw [mul_one]
  · intro a b d ha hb h
    rw [zmod_eq_zero_lem_46 H O ha hb, (matrix_linear_eq_zero_of_zmod_lem H O (Nat.zero_lt_of_lt hb) ha _).2.1
      (by rwa [mul_comm]), ite_self, pow_zero]

private theorem det_abs_le_lem_10 (H : CoreArithmeticNs3226 t N₀ m₀ c F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ (m : ℤ) (X : matrixZmodDef_32 p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  obtain ⟨C, K, h⟩ := H.det_abs_le_lem_2
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, fun ψ hψ m X =>
    (h ψ hψ m X).trans ?_⟩
  have hK : K * √(m : ℝ) ≤ max K 0 * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hK) (exp_pos _).le (le_max_right _ _)

theorem det_eq_lem_228 (H : CoreArithmeticNs3226 t N₀ m₀ c F) :
    ∃ Y : ℝ, ∀ σ : ℍ, Y < σ.im → ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t →
      ConvexMeasureAlgebraNs p (fun τ => Complex.exp (sumZmodDef_16 c ψ τ σ)) 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨C, K, hC, hK, hc⟩ := det_abs_le_lem_10 H
  have hw : ((1 / 3 : ℝ) * Complex.I : ℂ).im = 1 / 3 := by simp
  obtain ⟨r, hr, hr1⟩ := norm_lt_lem_62 (p := p) hK (w := (1 / 3 : ℝ) * Complex.I)
    (by rw [hw]; norm_num)
  obtain ⟨Y, h_mem_hyp_2608, hY⟩ := norm_le_lem_660 (p := p) (K * (1 / (4 * r)))
  refine ⟨Y, fun σ hσ ψ hψ => ?_⟩
  set ρ := exp (K * r) * ‖qParam p ((1 / 3 : ℝ) * Complex.I)‖ with hρ
  have hU : IsOpen {z : ℂ | 1 / 3 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hb : ∀ x, ∀ z ∈ {z : ℂ | 1 / 3 < z.im}, ‖zmodZmodDef_2 x z σ‖ ≤ 1 / 2 ∧ ‖zmodDef_318 (fun _ => c ψ) 0 x z σ‖ ≤
      3 / 2 * C * (ρ ^ (x.1 + 1) * (1 * (1 / 2) ^ (x.2.2 + 1))) := fun x z hz => by
    refine norm_le_of_abs_lem_50 hC hK (hc ψ hψ) hr.le (by positivity) (by field_simp; rfl) ?_
      (hY σ hσ) hr1.le (by norm_num) (mul_le_of_le_one_left (by norm_num) hr1.le) x
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [norm_qParam, norm_qParam, hw, Real.exp_le_exp, div_le_div_iff_of_pos_right hp]
    nlinarith [Real.pi_pos, show 1 / 3 < z.im from hz]
  have hs := zmod_eq_lem_624 (p := p) (by positivity) hr1 (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1) C
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : DifferentiableOn ℂ (fun z => ∑' x, zmodDef_318 (fun _ => c ψ) 0 x z σ) {z | 1 / 3 < z.im} :=
    Complex.differentiableOn_tsum_of_summable_norm hs (fun x z hz =>
      (diff_eq_of_norm_zmod_lem x (((hb x z hz).1).trans_lt
        (by norm_num))).differentiableWithinAt) hU fun x z hz => (hb x z hz).2
  have hlim : Tendsto (fun τ : ℍ => ∑' x, zmodDef_318 (fun _ => c ψ) 0 x τ σ) atImInfty
      (𝓝 (∑' _ : ℕ × ZMod p × ℕ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun x => ?_)
      ((atImInfty_mem _).2 ⟨1, fun z hz x => (hb x z (show 1 / 3 < z.im by linarith)).2⟩)
    have h1 : Tendsto (fun τ : ℍ => 1 - zmodZmodDef_2 x τ σ) atImInfty (𝓝 1) := by
      simpa [zmodZmodDef_2] using ((((qParam_tendsto_atImInfty hp).pow (x.1 + 1)).const_mul
        (ZMod.stdAddChar x.2.1)).mul_const (qParam p σ ^ (x.2.2 + 1))).const_sub 1
    simpa [zmodDef_318] using (h1.clog Complex.one_mem_slitPlane).const_mul _
  refine ⟨fun τ hτ => (polynomial_rings_le_of_mvpoly_poly_lem_152.cexp.differentiableAt (hU.mem_nhds hτ)).mdifferentiableAt.comp τ
    (mdifferentiable_coe τ), fun _ _ => Complex.exp_ne_zero _, one_ne_zero, 0, ?_⟩
  simpa [show ∀ τ, sumZmodDef_16 c ψ τ σ = _ from fun τ => sum_eq_lem_176 (c := fun _ => c ψ) (ψ := 0) τ σ] using hlim.cexp

theorem core_arithmetic_prop_of_det_lem_6 (h : ComplexAnalyticNs148 c m₀ N₀ t A r b β n m R) (hψ : ψ.ArtinGaloisNs846 t)
    (σ : ℍ) : MDiff (R ψ · σ) ∧ MDiff (R ψ σ) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  have e : R ψ = fun τ₁ τ₂ => (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    funext τ₁ τ₂
    rw [← h.tensor ψ τ₁ τ₂ hψ, inv_mul_cancel_left₀ hn]
  have hb : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z : ℂ | 0 < z.im} := fun i =>
    mdifferentiable_iff.mp (h.expansion i).1
  simp only [e, mdifferentiable_iff, Function.comp_def]
  exact ⟨.const_mul (.fun_sum fun i _ => .fun_sum fun _ _ => ((hb i).const_mul _).mul_const _) _,
    .const_mul (.fun_sum fun _ _ => .fun_sum fun i _ => (hb i).const_mul _) _⟩

private theorem prod_eq_lem_236 (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10) (H : CoreArithmeticNs3226 t N₀ m₀ c F) (O : AbsVariant V t) {L₀ L₁ : ι → ℂ} (h_ne_zero_hyp_810 : ∀ ψ, ConvexMeasureAlgebraNs p (matrixLinearDef_374 0 c (V ψ) N₀) (L₀ ψ))
    (hu₁ : ∀ ψ, ConvexMeasureAlgebraNs p (matrixLinearDef_338 c N₀ (V ψ)) (L₁ ψ)) (hU : MatrixZmodStruct16 t c N₀)
    (h : ComplexAnalyticNs148 c m₀ N₀ t A r b β n m R) : ∀ᶠ σ in atImInfty, ∀ τ : ℍ,
    ∏ ψ, R (V ψ) τ σ =
      ((∏ ψ, L₀ ψ) * ∏ ψ, L₁ ψ) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ IsCoreArithmeticLtPred88 k,
          (discrMatrixDef τ - discrMatrixDef (ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * sumDef_384 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨Y₁, h_eq_hyp_166⟩ := det_eq_lem_228 H
  obtain ⟨Y₂, h_eq_hyp_428⟩ := complex_analytic_lt_lem_40 (p := p) matrix_eq_zero_lem_168
  choose! u hu using h_eq_hyp_428
  choose! C hC using h.agree
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine (atImInfty_mem _).2 ⟨(m₀ + 1) * |Y₂| + |Y₁| + 3 * |B| + 1, fun σ hσ => ?_⟩
  have hpos : 0 ≤ m₀ * |Y₂| ∧ 0 ≤ |Y₂| ∧ 0 ≤ |Y₁| ∧ 0 ≤ |B| := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  have h_step_hyp_41162 : 1 / 3 < σ.im := by linarith
  have h_lt_hyp_2044 : Y₂ < σ.im := by linarith [le_abs_self Y₂]
  set ρ : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2)
  set e : ℕ × ℕ × ℕ → ℕ := fun x => (24 * sumDef_384 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat
  set E := ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then polynomialRingsDef_500 V c a 0 a else 0
  have hρ : ∀ k ∈ Finset.Icc 1 m₀, ∀ x ∈ IsCoreArithmeticLtPred88 k,
      (ρ x : ℂ) = (x.1 * (σ : ℂ) + x.2.1) / x.2.2 ∧ Y₂ < (ρ x).im := fun k hk x hx => by
    simp only [IsCoreArithmeticLtPred88, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hk hx
    have ha : 0 < x.1 := Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)
    have hd : 0 < x.2.2 := Nat.zero_lt_of_lt hx.2.2
    refine ⟨(complex_analytic_eq_lem_30 _ ha hd σ).1, ?_⟩
    have ha' : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha
    have hd' : (x.2.2 : ℝ) ≤ m₀ := by exact_mod_cast (by omega : x.2.2 ≤ m₀)
    rw [(complex_analytic_eq_lem_30 _ ha hd σ).2, lt_div_iff₀ (by exact_mod_cast hd)]
    nlinarith [le_abs_self Y₂, σ.im_pos, (Nat.cast_nonneg x.2.2 : (0 : ℝ) ≤ _)]
  have hg := (ConvexMeasureAlgebraNs.sum_prod_mem_of_mvpoly_poly_lem (s := Finset.univ) fun ψ hψ =>
    (((((complex_analytic_eq_lem_1022 (-sumZmodDef 0 c (V ψ) m₀)).mul (ConvexMeasureAlgebraNs.const (zpow_ne_zero
      (-sumZmodDef 1 c (V ψ) m₀) (qParam_ne_zero (h := p) σ)))).mul (h_eq_hyp_166 σ
      (by linarith [le_abs_self Y₁]) _ (O.1 ψ))).pow 24).mul
      (h_ne_zero_hyp_810 ψ)).mul (ConvexMeasureAlgebraNs.const ((hu₁ ψ).ne_zero σ h_step_hyp_41162))).mul
    ((ConvexMeasureAlgebraNs.sum_prod_mem_of_mvpoly_poly_lem (s := Finset.Icc 1 m₀) fun k hk => ConvexMeasureAlgebraNs.sum_prod_mem_of_mvpoly_poly_lem (s := IsCoreArithmeticLtPred88 k)
      fun x hx => (hu _ (hρ k hk x hx).2).1.pow (e x)).mul ((hu σ h_lt_hyp_2044).1.pow E))
  obtain ⟨g, h_step_hyp_50890, hg⟩ := (⟨_, rfl, hg⟩ : ∃ g, g = _ ∧ ConvexMeasureAlgebraNs p g _)
  set M : ℍ → ℂ := fun τ => ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ IsCoreArithmeticLtPred88 k,
    (discrMatrixDef τ - discrMatrixDef (ρ x)) ^ e x with hM
  have h_log_hyp_324 : MDiff M := prod_mem_lem_144 fun _ _ => prod_mem_lem_144 fun _ _ =>
    (discr_exists_lem_6.sub mdifferentiable_const).pow _
  have h_step_hyp_33862 : MDiff fun τ => ∏ ψ, R (V ψ) τ σ :=
    prod_mem_lem_144 fun ψ hψ => (core_arithmetic_prop_of_det_lem_6 h (O.1 ψ) σ).1
  have hrel : ∀ τ : ℍ, 1 / 3 < τ.im → discrMatrixDef τ ≠ discrMatrixDef σ → ∏ ψ, R (V ψ) τ σ = g τ * M τ := by
    intro τ hτ hj
    have hj' := sub_ne_zero.2 hj
    have h1 : ∏ ψ, prodZmodDef c (V ψ) m₀ τ σ ^ 24 = (∏ k ∈ Finset.Icc 1 m₀,
        ∏ x ∈ IsCoreArithmeticLtPred88 k, u (ρ x) τ ^ e x) * M τ * (u σ τ * (discrMatrixDef τ - discrMatrixDef σ)) ^ E := by
      rw [← (hu σ h_lt_hyp_2044).2 τ hτ, hM, ← Finset.prod_mul_distrib]
      refine (det_prod_zmod_mem_lem H O _ _).trans (congrArg (· * _) (Finset.prod_congr rfl fun k hk => ?_))
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [← mul_pow, ← (hu _ (hρ k hk x hx).2).2 τ hτ, (hρ k hk x hx).1]
    have h2 : ∏ ψ, (discrMatrixDef τ - discrMatrixDef σ) ^ sumDef_356 c (V ψ) m₀ = (discrMatrixDef τ - discrMatrixDef σ) ^ E := by
      rw [sum_prod_mem_lem_172 _ _ hj', det_sum_mem_lem_2 H O, zpow_natCast]
    rw [mul_pow, ← mul_assoc, mul_right_comm _ (M τ), ← h2,
      ← div_eq_iff (h2 ▸ pow_ne_zero _ hj'), ← Finset.prod_div_distrib] at h1
    simp only [h_step_hyp_50890]
    rw [mul_assoc, ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ hψ => ?_
    rw [hC _ (O.1 ψ) τ σ
      ((hB ⟨_, rfl⟩).trans_lt (by nlinarith [le_abs_self B])) hj, discrDef_4, combinatoricsGraphDef_172,
      matrixLinearDef_338]
    ring
  have prop_fld_1538 : ∀ᶠ τ in atImInfty, M τ * (discrMatrixDef τ - discrMatrixDef σ) ≠ 0 := by
    filter_upwards [det_norm_eventually_lem (discrMatrixDef σ), (eventually_all_finset (Finset.Icc 1 m₀)).2
      fun k _ => (eventually_all_finset (IsCoreArithmeticLtPred88 k)).2 fun x _ =>
        det_norm_eventually_lem (discrMatrixDef (ρ x))] with τ h₁ h₂
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => Finset.prod_ne_zero_iff.2 fun x hx =>
      pow_ne_zero _ (sub_ne_zero.2 (h₂ k hk x hx))) (sub_ne_zero.2 h₁)
  have h_ideal_mem_hyp_64 := fun τ => hg.complex_analytic_eq_lem_574 (τ := τ)
    (N := fun τ => (∏ ψ, R (V ψ) τ σ) * (discrMatrixDef τ - discrMatrixDef σ)) (M := fun τ => M τ * (discrMatrixDef τ - discrMatrixDef σ))
    (fun γ τ => ?_) (fun γ τ => by simp only [hM, core_arithmetic_mem_lem_484])
    (h_log_hyp_324.mul (discr_exists_lem_6.sub mdifferentiable_const))
    (fun h0 => by simpa [congrFun h0] using prop_fld_1538.exists) fun τ hτ => ?_
  · refine core_arithmetic_eq_lem_202 h_step_hyp_33862 (mdifferentiable_const.mul h_log_hyp_324) ?_
    filter_upwards [det_norm_eventually_lem (discrMatrixDef σ),
      (tendsto_comap (f := im)).eventually (eventually_gt_atTop (1 / 3))] with τ h₁ h₂
    rw [hrel τ h₂ h₁, h_ideal_mem_hyp_64 τ h₂, ← prod_eq_lem_298 O hu₁ hU h_step_hyp_41162, ← Finset.prod_mul_distrib (f := L₀)]
    congr 1
    have h1 := det_prod_zmod_mem_lem H O 0 σ
    have h2 : ∀ ψ : ι, ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * 0 ^ a) ^ injDegDef c (V ψ) a b d =
          qParam p σ ^ sumZmodDef 1 c (V ψ) m₀ := fun ψ => by
      simp only [sumZmodDef, ← sum_prod_mem_lem_172 _ _ (qParam_ne_zero (h := p) σ)]
      refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d _ =>
        Finset.prod_congr rfl fun b _ => ?_
      rw [zero_pow (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 ha).1), mul_zero, sub_zero,
        ite_eq_right one_ne_zero, _root_.zpow_mul, zpow_natCast]
    simp only [h2, zero_pow (Fact.out : p.Prime).ne_zero] at h1
    rw [Finset.prod_congr rfl fun k hk => Finset.prod_congr rfl fun x hx => by
      rw [(hρ k hk x hx).1], ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ _ => ?_
    have := zpow_ne_zero (sumZmodDef 1 c (V ψ) m₀) (qParam_ne_zero (h := p) σ)
    rw [_root_.zpow_neg]
    field_simp
  · obtain ⟨e, he⟩ := O.2 1 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
    rw [core_arithmetic_mem_lem_484, Fintype.prod_equiv e _ _ fun ψ => ?_]
    rw [he, Matrix.SpecialLinearGroup.coe_one, CoreArithmeticNs30.matrix_linear_eq_lem_92]
    exact (h.zmod_eq_lem_226 _ γ 1 τ σ (O.1 ψ)).2
  · by_cases hj : discrMatrixDef τ = discrMatrixDef σ
    · simp [hj]
    · rw [hrel τ hτ hj, mul_assoc]

theorem ComplexAnalyticNs148.prod_eq (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10) (H : CoreArithmeticNs3226 t N₀ m₀ c F) (O : AbsVariant V t) {L₀ L₁ : ι → ℂ} (h_ne_zero_hyp_810 : ∀ ψ, ConvexMeasureAlgebraNs p (matrixLinearDef_374 0 c (V ψ) N₀) (L₀ ψ))
    (hu₁ : ∀ ψ, ConvexMeasureAlgebraNs p (matrixLinearDef_338 c N₀ (V ψ)) (L₁ ψ)) (hU : MatrixZmodStruct16 t c N₀)
    (h : ComplexAnalyticNs148 c m₀ N₀ t A r b β n m R) (τ₁ τ₂ : ℍ) :
    ∏ ψ, R (V ψ) τ₁ τ₂ =
      ((∏ ψ, L₀ ψ) * ∏ ψ, L₁ ψ) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ IsCoreArithmeticLtPred88 k,
          (discrMatrixDef τ₁ - discrMatrixDef (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * sumDef_384 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  refine core_arithmetic_eq_lem_202 (prod_mem_lem_144 fun ψ hψ =>
    (core_arithmetic_prop_of_det_lem_6 h (O.1 ψ) τ₁).2) (mdifferentiable_const.mul
      (prod_mem_lem_144 fun k hk => prod_mem_lem_144 fun x hx => ?_))
    ((prod_eq_lem_236 matrix_eq_zero_lem_168 H O h_ne_zero_hyp_810 hu₁ hU h).mono fun σ hσ => hσ τ₁) τ₂
  simp only [IsCoreArithmeticLtPred88, Finset.mem_Icc, Finset.mem_filter] at hk hx
  exact (mdifferentiable_const.sub (discr_exists_lem_6.comp (complex_analytic_eq_lem_826 _
    (Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)) (Nat.zero_lt_of_lt hx.2.2)))).pow _

private theorem zmod_eq_of_matrix_det_lem_2 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t)
    (X : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) :
    mvpolyPolyMvpolyDef_148 c (ψ * g.1.map ((↑) : ℤ → ZMod p)) (X * g.1) = mvpolyPolyMvpolyDef_148 c ψ X := by
  classical
  have hiff : (∃ (k : ℤ) (u : SL(2, ℤ)), X * g.1 = (p * k) • u.1) ↔
      ∃ (k : ℤ) (u : SL(2, ℤ)), X = (p * k) • u.1 := by
    constructor
    · rintro ⟨k, u, hu⟩
      refine ⟨k, u * g⁻¹, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.smul_mul, ← hu, Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.mul_one]
    · rintro ⟨k, u, rfl⟩
      exact ⟨k, u * g, by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul]⟩
  obtain ⟨-, -, -, -, -, -, -, hinv, -⟩ := H.2.2 ψ hψ
  have h1 := hinv 1 (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) (-X.det)
    (X.map ((↑) : ℤ → ZMod p))
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, CoreArithmeticNs30.matrix_linear_eq_lem_92] at h1
  have mvpoly_poly_coeff_eq_lem_106 : (X * g.1).map ((↑) : ℤ → ZMod p) =
      X.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) :=
    Matrix.map_mul (f := Int.castRingHom (ZMod p))
  unfold mvpolyPolyMvpolyDef_148
  rw [Matrix.det_mul, g.2, mul_one, mvpoly_poly_coeff_eq_lem_106]
  exact if_congr hiff rfl h1

private theorem det_sum_mem_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (O : AbsVariant V t) (x : ℕ × ℕ × ℕ)
    (g : SL(2, ℤ)) :
    ∑ ψ, mvpolyPolyMvpolyDef_148 c (V ψ) (IsMatrixLtPred2 x * g.1) =
      sumDef_384 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2] := by
  have hadj : (!![(x.1 : ℤ), x.2.1; 0, x.2.2] : Matrix (Fin 2) (Fin 2) ℤ).adjugate =
      IsMatrixLtPred2 x := by
    simp [IsMatrixLtPred2, Matrix.adjugate_fin_two_of]
  let u : SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g
  unfold sumDef_384
  rw [hadj]
  symm
  obtain ⟨e, he⟩ := O.2 1 u
  refine Fintype.sum_equiv e _ _ fun ψ => ?_
  rw [he, Matrix.SpecialLinearGroup.coe_one, CoreArithmeticNs30.matrix_linear_eq_lem_92]
  exact (zmod_eq_of_matrix_det_lem_2 H (O.1 ψ) _ g).symm

private theorem matrix_det_sum_mem_lem_6 (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10) (hS : IsCardEqZeroPred4) (H : CoreArithmeticNs3226 t N₀ m₀ c F) (O : AbsVariant V t)
    (τ₁ τ₂ : ℍ) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, CoreArithmeticNs3616 X τ₁ τ₂ ∧ -X ∉ s) ∧
      ∑ k ∈ Finset.Icc 1 m₀, ∑ x ∈ IsCoreArithmeticLtPred88 k,
        (24 * sumDef_384 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat *
          (if discrMatrixDef (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) = discrMatrixDef τ₁ then complexAnalyticDef_40 τ₁ else 0) =
      ∑ ψ,
        (24 * ∑ X ∈ s, mvpolyPolyMvpolyDef_148 c (V ψ) X).toNat := by
  classical
  choose G hG hcard using fun x : ℕ × ℕ × ℕ =>
    card_mem_lem_34 matrix_eq_zero_lem_168 hS τ₁ (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))
  let I : Finset (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) :=
    (Finset.Icc 1 m₀).sigma fun k => (IsCoreArithmeticLtPred88 k).sigma G
  let f : (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun i => IsMatrixLtPred2 i.2.1 * i.2.2.1
  have hI : ∀ i ∈ I, 0 < i.2.1.1 ∧ i.2.1.2.1 < i.2.1.2.2 ∧ i.2.1.1 * i.2.1.2.2 = i.1 ∧
      i.2.2 ∈ G i.2.1 := by
    intro i hi
    simp only [I, Finset.mem_sigma, IsCoreArithmeticLtPred88, Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨hk, -⟩, ⟨-, hx, hb⟩, hg⟩ := hi
    exact ⟨Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx; omega, hb, hx, hg⟩
  have h_eq_hyp_1168 : ∀ i ∈ I, CoreArithmeticNs3616 (f i) τ₁ τ₂ := fun i hi =>
    complex_analytic_prop_lem_128 (hI i hi).1 (Nat.zero_lt_of_lt (hI i hi).2.1) (hG _ _ (hI i hi).2.2.2).1
  have hinj : Set.InjOn f I := by
    rintro ⟨k, x, g⟩ hi ⟨k', x', g'⟩ hi' h
    obtain ⟨ha, hb, hk, -⟩ := hI _ hi
    obtain ⟨-, hb', hk', -⟩ := hI _ hi'
    obtain ⟨rfl, rfl⟩ := complex_analytic_eq_lem_586 ha hb hb' h
    obtain rfl : k = k' := hk.symm.trans hk'
    rfl
  refine ⟨I.image f, fun X hX => ?_, ?_⟩
  · obtain ⟨⟨k, x, g⟩, hi, rfl⟩ := Finset.mem_image.mp hX
    refine ⟨h_eq_hyp_1168 _ hi, fun hc => ?_⟩
    obtain ⟨⟨k', x', g'⟩, hi', h⟩ := Finset.mem_image.mp hc
    obtain ⟨-, hb, -, hg⟩ := hI _ hi
    obtain ⟨ha', hb', -, hg'⟩ := hI _ hi'
    have h' : IsMatrixLtPred2 x' * g'.1 = IsMatrixLtPred2 x * (-g).1 := by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg]
      exact h
    obtain ⟨rfl, rfl⟩ := complex_analytic_eq_lem_586 ha' hb' hb h'
    exact (hG _ _ hg).2 hg'
  have hpos : ∀ ψ : ι, (V ψ).ArtinGaloisNs846 t → ∀ i ∈ I, 0 ≤ mvpolyPolyMvpolyDef_148 c (V ψ) (f i) := fun ψ hψ i hi =>
    (det_le_lem_28 H hψ (h_eq_hyp_1168 i hi).1).1
  apply Nat.cast_injective (R := ℤ)
  have hR : ∀ ψ ∈ Finset.univ,
      ((24 * ∑ X ∈ I.image f, mvpolyPolyMvpolyDef_148 c (V ψ) X).toNat : ℤ) =
        ∑ i ∈ I, 24 * mvpolyPolyMvpolyDef_148 c (V ψ) (f i) := by
    intro ψ hψ
    rw [Finset.sum_image hinj, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (hpos ψ (O.1 ψ)))), Finset.mul_sum]
  rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl hR, Finset.sum_comm, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_sum, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h_abs_hyp_36 : ∀ g ∈ G x, ∑ ψ,
      24 * mvpolyPolyMvpolyDef_148 c (V ψ) (f ⟨k, x, g⟩) =
        ((24 * sumDef_384 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℤ) := by
    intro g hg
    have hi : (⟨k, x, g⟩ : Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) ∈ I := by
      simp only [I, Finset.mem_sigma]
      exact ⟨hk, hx, hg⟩
    rw [← det_sum_mem_lem H O x g, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun ψ hψ => hpos ψ (O.1 ψ) _ hi)), Finset.mul_sum]
  rw [Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul, mul_comm]

theorem norm_exists_lem_210 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hy : t.2 ≤ p ^ (4 - t.1)) (hψ : ψ.ArtinGaloisNs846 t) :
    ∃ L, ‖L‖ ≤ p ^ (12 * (2 * N₀) + 12 * (10 ^ 6 * N₀)) ∧ ConvexMeasureAlgebraNs p (matrixLinearDef_338 c N₀ ψ) L := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨L, a, e⟩ := norm_exists_lem_78 1 c N₀ ψ
  refine ⟨_, ?_, (ConvexMeasureAlgebraNs.const (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne'))).mul e⟩
  rw [norm_mul, norm_pow, Complex.norm_natCast, pow_add]
  gcongr
  · exact Nat.one_le_cast.2 hp
  have := (H.2.2 ψ hψ).2.2.2.2.2.1 (artinGaloisDef_1548 0 none ![1, 0]) (det_ne_zero_of_zmod_lem (by simp) _).1.2 (det_ne_zero_of_zmod_lem (by simp) _).1.1
  have y : (t.2 : ℝ) / p ^ (4 - t.1) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hy) (by positivity)
  rw [IsAbelianHeightsLePred24, Int.toNat_le, ← Int.cast_le (R := ℝ), this]
  unfold wt
  push_cast
  rw [mul_comm (2 : ℝ) N₀]
  gcongr
  split_ifs <;> simp <;> linarith

def abelian_heights_le_lem_94 (ψ : CoreArithmeticNs30 p) (z : SL(2, ZMod p) × SL(2, ZMod p)) : CoreArithmeticNs30 p := (z.1⁻¹).1 * ψ * z.2.1

theorem matrix_linear_eq_lem_8302 (hψ : ψ.ArtinGaloisNs846 t) : AbsVariant (abelian_heights_le_lem_94 ψ) t :=
  ⟨fun z => (hψ.left (by rw [(z.1⁻¹).2]; simp)).right (by rw [z.2.2]; simp), fun g h =>
    ⟨(Equiv.mulRight g⁻¹).prodCongr (Equiv.mulRight h), fun z => by
      rw [CoreArithmeticNs30.sum_eq_lem_1126 g.1, abelian_heights_le_lem_94, abelian_heights_le_lem_94, CoreArithmeticNs30.sum_eq_lem_1126, CoreArithmeticNs30.sum_eq_lem_1126]; exact (congrArg₂ (matrix_linear_eq_lem_120 · · ψ) (by simp) rfl).trans (CoreArithmeticNs30.submodule_matrix_eq_lem_4 _ _ _ _ _).symm⟩⟩

theorem ComplexAnalyticNs148.sum_le_lem_1094 (h : ComplexAnalyticNs148 c m₀ N₀ t A r b β n m R) (H : CoreArithmeticNs3226 t N₀ m₀ c F)
    (hy : t.2 ≤ p ^ (4 - t.1)) (hU : MatrixZmodStruct16 t c N₀) (hψ : ψ.ArtinGaloisNs846 t) (τ₁ τ₂ : ℍ) : ∃ s : Finset MatrixLinearNs2774,
      (∀ X ∈ s, CoreArithmeticNs3616 X τ₁ τ₂) ∧ nat_deg_exists_lem (R ψ τ₁) τ₂ ≤ (24 * ∑ X ∈ s, mvpolyPolyMvpolyDef_148 c ψ X).toNat := by
  have O := matrix_linear_eq_lem_8302 hψ
  obtain ⟨s, hs, hsum⟩ := matrix_det_sum_mem_lem_6 core_arithmetic_eq_lem_20694.1 core_arithmetic_eq_lem_20694.2.2.2.2.2 H O τ₁ τ₂
  choose L₀ _ h_ne_zero_hyp_810 using fun z => norm_exists_lem_78 0 c N₀ (abelian_heights_le_lem_94 ψ z)
  choose L₁ _ hu₁ using fun z => norm_exists_lem_210 H hy (O.1 z)
  have mvpoly_poly_tot_deg_le_lem_206 := analytic_order_sum_prod_mem_lem_2 Finset.univ (fun z (w : ℂ) => R (abelian_heights_le_lem_94 ψ z) τ₁ (ofComplex w)) τ₂
    fun z _ => h.analytic_abs_lt_of_det_lem (O.1 z) τ₁ _ τ₂.im_pos
  simp only [h.prod_eq core_arithmetic_eq_lem_20694.1 H O h_ne_zero_hyp_810 hu₁ hU τ₁] at mvpoly_poly_tot_deg_le_lem_206
  rw [analytic_order_sum_prod_mem_lem core_arithmetic_eq_lem_20694.2.1 τ₁ τ₂ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun z _ => (h_ne_zero_hyp_810 z).val_fld_2228)
    (Finset.prod_ne_zero_iff.2 fun z _ => (hu₁ z).val_fld_2228)), hsum] at mvpoly_poly_tot_deg_le_lem_206
  have := complex_analytic_le_of_sum_lem _ _ (fun z => (24 * ∑ X ∈ s, mvpolyPolyMvpolyDef_148 c (abelian_heights_le_lem_94 ψ z) X).toNat) (Finset.mem_univ 1)
    (fun z _ => h.analytic_order_sum_le_of_matrix_det_lem_4 core_arithmetic_eq_lem_25800 H (O.1 z) τ₁ τ₂ s hs) mvpoly_poly_tot_deg_le_lem_206.ge
  exact ⟨s, fun X a => (hs X a).1, by simpa [abelian_heights_le_lem_94, nat_deg_exists_lem] using this⟩

end AbelianHeightsNs304.E
