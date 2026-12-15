import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs574

theorem core_arithmetic_eq_zero_of_coeff_lem {x : ℂ⸨X⸩} {n : ℤ} (hx : ∀ m < n, x.coeff m = 0) (hn : x.coeff n ≠ 0) :
    x.order = n := by
  have h0 : x ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) (not_lt.1 fun h => ?_)
  have := HahnSeries.leadingCoeff_ne_zero.2 h0
  rw [HahnSeries.leadingCoeff_eq, hx _ h] at this
  exact this rfl

theorem coeff_eq_zero_lem_26 {x y : ℂ⸨X⸩} {n n' : ℤ} {a b : ℂ} (hx : ∀ m < n, x.coeff m = 0)
    (hxn : x.coeff n = a) (ha : a ≠ 0) (hy : ∀ m < n', y.coeff m = 0) (h_step_hyp_18182 : y.coeff n' = b)
    (hb : b ≠ 0) : (∀ m < n + n', (x * y).coeff m = 0) ∧ (x * y).coeff (n + n') = a * b := by
  have h_step_hyp_9448 := core_arithmetic_eq_zero_of_coeff_lem hx (hxn ▸ ha)
  have h_step_hyp_62362 := core_arithmetic_eq_zero_of_coeff_lem hy (h_step_hyp_18182 ▸ hb)
  have hl : x.leadingCoeff * y.leadingCoeff = a * b := by
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h_step_hyp_9448, h_step_hyp_62362, hxn, h_step_hyp_18182]
  have hxy := HahnSeries.order_mul_of_ne_zero (x := x) (y := y)
    (by rw [hl]; exact mul_ne_zero ha hb)
  refine ⟨fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hxy, h_step_hyp_9448, h_step_hyp_62362]; exact hm), ?_⟩
  rw [← h_step_hyp_9448, ← h_step_hyp_62362, HahnSeries.coeff_mul_order_add_order, hl]

theorem coeff_eq_zero_lem_296 {φ : ℂ⸨X⸩} {k : ℕ} (h : Genus.CoreArithmeticEchelonNs2 k φ) (m : ℕ) :
    (∀ n < -(k * m : ℤ), (φ ^ m).coeff n = 0) ∧ (φ ^ m).coeff (-(k * m : ℤ)) = 1 := by
  induction m with
  | zero =>
    refine ⟨fun n hn => ?_, by simp⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | omega | rfl
  | succ m ih =>
    have := coeff_eq_zero_lem_26 ih.1 ih.2 one_ne_zero h.2 h.1 one_ne_zero
    rw [pow_succ]
    have e : -(k * m : ℤ) + -(k : ℤ) = -(k * (m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, one_mul] at this
    exact this

theorem coeff_eq_lem_988 (r : ℂ) (y : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ r * y).coeff n = r * y.coeff n := by
  simp [HahnSeries.algebraMap_apply']

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {φ : ℂ⸨X⸩} {k : ℕ} (h : Genus.CoreArithmeticEchelonNs2 k φ) (hk : 0 < k) {D : ℂ[X]}
    (hD : D ≠ 0) : aeval φ D ≠ 0 := by
  intro h0
  have hc := congrArg (fun y : ℂ⸨X⸩ => y.coeff (-(k * D.natDegree : ℤ))) h0
  simp only [aeval_eq_sum_range, HahnSeries.coeff_sum, Algebra.smul_def, coeff_eq_lem_988,
    HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single D.natDegree] at hc
  · rw [(coeff_eq_zero_lem_296 h _).2, mul_one] at hc
    exact hD (Polynomial.leadingCoeff_eq_zero.1 hc)
  · intro i hi coeff_ne_zero_of_val_lem
    have hlt : i < D.natDegree := by
      have := Finset.mem_range.1 hi; omega
    have : (k : ℤ) * i < k * D.natDegree :=
      mul_lt_mul_of_pos_left (by exact_mod_cast hlt) (by exact_mod_cast hk)
    rw [(coeff_eq_zero_lem_296 h i).1 (-(k * D.natDegree : ℤ)) (by omega), mul_zero]
  · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hn

theorem coeff_eq_zero_lem_330 {φ : ℂ⸨X⸩} {k : ℕ} (h : Genus.CoreArithmeticEchelonNs2 k φ) : φ.order = -(k : ℤ) :=
  core_arithmetic_eq_zero_of_coeff_lem h.2 (by rw [h.1]; exact one_ne_zero)


theorem coeff_eq_zero_lem_158 {g : ℕ} {C : CoreArithmeticNs2430 ℂ g} (hV : C.CoreArithmeticModelNs) (hX : C.PolynomialRingsNs34) (a : Fin g)
    (hp : 1 ≤ nat_deg_exists_lem_2 C a) (val_fld_2332 : nat_deg_exists_lem_2 C a ∈ C.card_le_of_prime_lem_16) :
    (∀ m < (nat_deg_exists_lem_2 C a : ℤ) - 1, (IsConvexMeasureLePred C a).coeff m = 0) ∧ (IsConvexMeasureLePred C a).coeff ((nat_deg_exists_lem_2 C a : ℤ) - 1) = 1 := by
  refine ⟨fun m hm => ?_, ?_⟩
  · unfold IsConvexMeasureLePred
    rw [PowerSeries.coeff_coe]
    split_ifs with h0
    · rfl
    rw [PowerSeries.coeff_mk]
    have hn : m.natAbs + 1 < nat_deg_exists_lem_2 C a := by omega
    have hc := hX (m.natAbs + 1) (((m.natAbs + 1 : ℕ) : ℤ) - nat_deg_exists_lem_2 C a) (by omega)
    simp only [CoreArithmeticNs2430.c] at hc
    rw [show ((m.natAbs + 1 : ℕ) : ℤ) - nat_deg_exists_lem_2 C a - ((m.natAbs + 1 : ℕ) : ℤ) = -(nat_deg_exists_lem_2 C a : ℤ) by ring]
      at hc
    rw [hc, if_neg (by omega), sub_zero]
  · unfold IsConvexMeasureLePred
    rw [PowerSeries.coeff_coe, if_neg (by omega), PowerSeries.coeff_mk]
    have e : ((nat_deg_exists_lem_2 C a : ℤ) - 1).natAbs + 1 = nat_deg_exists_lem_2 C a := by omega
    rw [e, hV.zero _ val_fld_2332, if_pos rfl, HahnSeries.coeff_zero, sub_zero]

theorem coeff_eq_zero_lem_102 {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : Genus.IsCoeffEqZeroPred6 μ Φ) {y : ℂ⸨X⸩} {n : ℤ}
    (hy : ∀ m < n, y.coeff m = 0) (h_step_hyp_18182 : y.coeff n = 1) :
    (∀ m < n, (Φ y * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))).coeff m = 0) ∧
      (Φ y * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))).coeff n = ((μ ^ (n + 1) : ℂˣ) : ℂ) := by
  obtain ⟨h1, h2⟩ := hch n y hy
  have hs : ∀ m < (1 : ℤ), (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_single_of_ne (by omega)]
  obtain ⟨h3, h4⟩ := hch 1 _ hs
  have hd : ∀ m < (0 : ℤ), (deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))).coeff m = 0 := fun m hm => by
    simp only [deriv_sum_eq_of_coeff_lem, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one]
    rw [h3 (m + 1) (by omega), smul_zero]
  have core_arithmetic_exists_lem_828 : (deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))).coeff 0 = ((μ ^ (1 : ℤ) : ℂˣ) : ℂ) := by
    simp only [deriv_sum_eq_of_coeff_lem, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zero_add,
      Nat.cast_one]
    rw [h4, HahnSeries.coeff_single_same, mul_one]
    simp
  have := coeff_eq_zero_lem_26 h1 (by rw [h2, h_step_hyp_18182, mul_one]) (Units.ne_zero _) hd core_arithmetic_exists_lem_828 (Units.ne_zero _)
  rw [add_zero] at this
  refine ⟨this.1, ?_⟩
  rw [this.2, ← Units.val_mul, ← zpow_add]

theorem convex_measure_eq_lem_4544 {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : Genus.IsCoeffEqZeroPred6 μ Φ) {y : ℂ⸨X⸩} {k : ℕ}
    (hy : Genus.CoreArithmeticEchelonNs2 k y) : (Φ y).order = -(k : ℤ) := by
  obtain ⟨h1, h2⟩ := hch _ y hy.2
  exact core_arithmetic_eq_zero_of_coeff_lem h1 (by rw [h2, hy.1, mul_one]; exact Units.ne_zero _)

theorem matrix_linear_eq_of_mvpoly_poly_lem_274 (a b : ℂ) : star a * b = (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
    Complex.I ^ k * ((‖Complex.I ^ k * a + b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Complex.sq_norm]
  apply Complex.ext <;>
    simp [Complex.normSq_apply, pow_succ] <;> ring

def IsNormLePred22 {g : ℕ} (i j : Fin g) (k : ℕ) : Fin g → ℂ := Pi.single i (Complex.I ^ k) + Pi.single j 1

theorem sum_eq_lem_1908 {g : ℕ} (i j : Fin g) (k : ℕ) (w : Fin g → ℂ) :
    ∑ l, IsNormLePred22 i j k l * w l = Complex.I ^ k * w i + w j := by
  simp [IsNormLePred22, add_mul, Finset.sum_add_distrib, Pi.single_apply]

open MeasureTheory in
theorem norm_sum_eq_of_measurable_matrix_lem {g : ℕ} {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (w : Y → Fin g → ℂ)
    (hm : ∀ i, Measurable fun z => w z i)
    (hfin : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ < ⊤)
    (hpos : ∀ c : Fin g → ℂ, c ≠ 0 → 0 < ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ) :
    ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧ ∀ c : Fin g → ℂ,
      ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re := by
  have hmeas : ∀ c : Fin g → ℂ, Measurable fun z => ∑ i, c i * w z i := fun c =>
    Finset.measurable_sum _ fun i _ => (hm i).const_mul _
  have hint : ∀ c : Fin g → ℂ, Integrable (fun z => ‖∑ i, c i * w z i‖ ^ 2) μ := by
    intro c
    refine (integrable_toReal_of_lintegral_ne_top ((hmeas c).enorm.pow_const 2).aemeasurable
      (hfin c).ne).congr (ae_of_all _ fun z => ?_)
    simp [ENNReal.toReal_pow]
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ i j, Integrable (fun z => star (w z i) * w z j) μ := by
    intro i j
    have e : (fun z => star (w z i) * w z j) = fun z => (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
        Complex.I ^ k * ((‖∑ l, IsNormLePred22 i j k l * w z l‖ ^ 2 : ℝ) : ℂ) := by
      funext z; simp only [sum_eq_lem_1908]; exact matrix_linear_eq_of_mvpoly_poly_lem_274 _ _
    rw [e]
    exact (integrable_finsetSum _ fun k _ => ((hint (IsNormLePred22 i j k)).ofReal).const_mul _).const_mul _
  let H : Matrix (Fin g) (Fin g) ℂ := fun i j => ∫ z, star (w z i) * w z j ∂μ
  have key : ∀ c : Fin g → ℂ,
      star c ⬝ᵥ H.mulVec c = ∫ z, ((‖∑ i, c i * w z i‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    intro c
    have e1 : ∀ z, ((‖∑ i, c i * w z i‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, star (c i) * (star (w z i) * w z j) * c j := by
      intro z
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, Complex.star_def]
      ring
    simp_rw [e1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((mvpoly_poly_tot_deg_le_lem_206 i j).const_mul _).mul_const _]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ((mvpoly_poly_tot_deg_le_lem_206 i j).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_const_mul]
    simp only [Pi.star_apply, H]
    ring
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ c : Fin g → ℂ,
      star c ⬝ᵥ H.mulVec c = ((∫ z, ‖∑ i, c i * w z i‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    intro c; rw [key]; exact integral_complex_ofReal
  have matrixLinearDef_1242 : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (∫ z, ‖∑ i, c i * w z i‖ ^ 2 ∂μ) := by
    intro c
    rw [ofReal_integral_eq_lintegral_ofReal (hint c) (ae_of_all _ fun z => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine ⟨H, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun c hc => ?_⟩, fun c => ?_⟩
  · ext i j
    show star (H j i) = H i j
    simp only [H, Complex.star_def]
    rw [← integral_conj]
    congr 1; funext z
    simp [mul_comm]
  · rw [core_arithmetic_eq_of_has_deriv_lem_2, Complex.zero_lt_real]
    have := hpos c hc
    rw [matrixLinearDef_1242] at this
    exact ENNReal.ofReal_pos.1 this
  · rw [core_arithmetic_eq_of_has_deriv_lem_2, Complex.ofReal_re, matrixLinearDef_1242]

theorem mvpoly_poly_separable_eventually_lem (r : ℂ) (y : ℂ⸨X⸩) : algebraMap ℂ ℂ⸨X⸩ r * y = r • y := by
  ext n
  rw [HahnSeries.coeff_smul]
  simp [HahnSeries.algebraMap_apply']

open LinearRecurrenceNs130 in
theorem deriv_norm_eq_lem_10 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ f : A} {u : Plane k 0}
    {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → A →ₐ[ℂ] ℂ}
    (hsep : ∀ᶠ T in cofinite, (u.F T).Separable)
    (hbij : ∀ T, (u.F T).Separable →
      BijOn (fun x : A →ₐ[ℂ] ℂ => x f) (matrix_linear_nonempty_lem_12 φ T) ((u.F T).rootSet ℂ))
    (hx : ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, x z φ = z.1 ∧ x z f = z.2) (y : A) (D : ℂ[X]) :
    derivIntegralDef φ y D = (tensorLiouvilleDef_92 u Δ).mass_2 (fun z => ‖x z y / D.eval z.1‖ₑ ^ 2) := by
  unfold derivIntegralDef MatrixLinearNs626.mass_2
  refine Eq.trans ?_ (((volume_preserving_funUnique (Fin 1) ℂ).symm).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) _)
  have hae : ∀ᵐ T : ℂ, (u.F T).Separable := by
    rw [ae_iff]
    exact (Filter.eventually_cofinite.1 hsep).measure_zero _
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with T hs
  have hξ : (MeasurableEquiv.funUnique (Fin 1) ℂ).symm T = fun _ => T := by
    funext i
    rw [MeasurableEquiv.funUnique_symm_apply, Subsingleton.elim i default]
    rfl
  rw [hξ]
  have hmem : ∀ z : (tensorLiouvilleDef_92 u Δ).abs_le_lem_6 (fun _ => T), z.1 ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ ∧ z.1.1 = T := by
    intro z
    obtain ⟨h1, h2⟩ := z.2
    exact ⟨h1, congrFun h2 0⟩
  let e : (tensorLiouvilleDef_92 u Δ).abs_le_lem_6 (fun _ => T) → matrix_linear_nonempty_lem_12 φ T := fun z =>
    ⟨x z.1, by simp only [matrix_linear_nonempty_lem_12, Set.mem_ofPred_eq]; rw [(hx _ (hmem z).1).1, (hmem z).2]⟩
  have hinj : Function.Injective e := by
    intro z z' h
    have h' : x z.1 = x z'.1 := congrArg Subtype.val h
    apply Subtype.ext
    have a1 := hx _ (hmem z).1
    have a2 := hx _ (hmem z').1
    refine Prod.ext ?_ ?_
    · rw [← a1.1, ← a2.1, h']
    · rw [← a1.2, ← a2.2, h']
  have hsurj : Function.Surjective e := by
    intro w
    have hr := (hbij T hs).mapsTo w.2
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : (u.F T).IsRoot (w.1 f) := by
      rw [Polynomial.mem_rootSet] at hr
      simpa using hr.2
    have hz : ((T, w.1 f) : ℂ × ℂ) ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ := ⟨trivial, hs, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
    have hf : ((T, w.1 f) : ℂ × ℂ) ∈ (tensorLiouvilleDef_92 u Δ).abs_le_lem_6 (fun _ => T) := ⟨hz, rfl⟩
    refine ⟨⟨_, hf⟩, Subtype.ext ?_⟩
    have h3 := hx _ hz
    have hp : x (T, w.1 f) ∈ matrix_linear_nonempty_lem_12 φ T := by
      simp only [matrix_linear_nonempty_lem_12, Set.mem_ofPred_eq]; exact h3.1
    exact (hbij T hs).injOn hp w.2 h3.2
  rw [← (Equiv.ofBijective e ⟨hinj, hsurj⟩).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [(hmem z).2]
  rfl

theorem prime_val_lt_lem_2 (hL : CoreArithmeticNs134) (hE : IsMvpolyPolyDegLtPred4) (hF : IsContMatrixAbsExistsPred2) (hD : ArtinGaloisNs52) (hFE : IsLinearRecurrenceIffPred10)
    {g : ℕ} (C : CoreArithmeticNs2430 ℂ g) (hV : C.CoreArithmeticModelNs) (hI : IsIntegrallyClosed C.ring) :
    ∃ (φ : C.ring) (D : ℂ[X]) (a : Fin g → C.ring), φ.1.order < 0 ∧
      (∀ c : Fin g → ℂ, MatrixLinearCommNs φ (∑ i, c i • a i) D (∑ i, c i • IsConvexMeasureLePred C i)) ∧
      ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧ ∀ c : Fin g → ℂ,
        derivIntegralDef φ (∑ i, c i • a i) D = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re := by
  have val_fld_4704 := hE.val_fld_2524 g ℂ C hV
  have hmem : ∀ j ≥ 2 * g, C.f j ∈ C.ring ∧ Genus.CoreArithmeticEchelonNs2 j (C.f j) := fun j hj =>
    (val_fld_4704.2.2.2.1 j hj (C.f j)).2 ⟨0, by simp [LinearRecurrenceNs130.shift]⟩
  have hk : 0 < 2 * g + 1 := by omega
  let φ : C.ring := ⟨C.f (2 * g + 1), (hmem _ (by omega)).1⟩
  let f : C.ring := ⟨C.f (2 * g + 1 + 1), (hmem _ (by omega)).1⟩
  have h_measurable_hyp_72 : Genus.CoreArithmeticEchelonNs2 (2 * g + 1) φ.1 := (hmem _ (by omega)).2
  have hfm : Genus.CoreArithmeticEchelonNs2 (2 * g + 1 + 1) f.1 := (hmem _ (by omega)).2
  have h_step_hyp_30238 := hE.val_fld_2382.1 g C hV
  obtain ⟨-, ⟨c0, hc0, -⟩, -, h_step_hyp_26934⟩ := hE.val_fld_3280 C.ring g (2 * g + 1) φ f h_step_hyp_30238 hk h_measurable_hyp_72 hfm
  let u : Plane (2 * g + 1) 0 := (c0, fun i => i.elim0)
  obtain ⟨hsep, h_le_hyp_9538⟩ := h_step_hyp_26934 0 u hc0
  obtain ⟨Δ, x, mvpoly_poly_submodule_exists_lem_6, -, hx, witt_subspace_eq_zero_lem_174, absDef_164⟩ :=
    hE.wittSubspaceDef_970 C.ring g (2 * g + 1) 0 φ f u h_step_hyp_30238 hk h_measurable_hyp_72 hfm hc0 hI
  obtain ⟨⟨D, ⟨h_eq_hyp_8532, h_le_hyp_4568⟩, -⟩, -⟩ := hE.val_fld_4598 C.ring g (2 * g + 1) φ f h_step_hyp_30238 hk h_measurable_hyp_72 hfm
  obtain ⟨hδ, matrix_linear_eq_lem_5150, -⟩ := hF g C hV
  have hcoeff : ∀ (c : Fin g → ℂ) b, (∑ i, c i • IsConvexMeasureLePred C i).coeff (nat_deg_exists_lem_2 C b - 1 : ℤ) = c b := by
    intro c b
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_step_hyp_44314 : ∀ c : Fin g → ℂ, ∑ i, c i • IsConvexMeasureLePred C i ∈ forms C.ring := fun c =>
    (matrix_linear_eq_lem_5150 _).2 (by simp only [hcoeff])
  have h_exists_hyp_90 : ∀ i, ∃ a, MatrixLinearCommNs φ a D (IsConvexMeasureLePred C i) := by
    intro i
    have hi : IsConvexMeasureLePred C i ∈ forms C.ring := (matrix_linear_eq_lem_5150 _).2 (by simp [hδ])
    exact ((hD C.ring g (2 * g + 1) φ f (IsConvexMeasureLePred C i) h_step_hyp_30238 hk h_measurable_hyp_72 hfm).1 hi.2).1 D h_le_hyp_4568
  choose a ha using h_exists_hyp_90
  have hrep : ∀ c : Fin g → ℂ, MatrixLinearCommNs φ (∑ i, c i • a i) D (∑ i, c i • IsConvexMeasureLePred C i) := by
    intro c
    refine ⟨h_eq_hyp_8532.ne_zero, ?_⟩
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    simp only [Algebra.smul_def, mvpoly_poly_separable_eventually_lem, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← mvpoly_poly_separable_eventually_lem]
    rw [mul_assoc, (ha i).2]
    ring
  have h_coeff_eq_hyp_48 := hL.deriv_sum_eq_of_analytic_lem 1 (ℂ × ℂ) (LinearRecurrenceNs130.tensorLiouvilleDef_92 u Δ) mvpoly_poly_submodule_exists_lem_6
  have hcont : ∀ y : C.ring, ContinuousOn (fun z => x z y) (LinearRecurrenceNs130.tensorLiouvilleDef_92 u Δ).Ω := fun y =>
    h_coeff_eq_hyp_48.2.2.2.2.2.1 _ ((absDef_164 _).1 ⟨y, fun z _ => rfl⟩).1.1
  let _ : MeasurableSpace (LinearRecurrenceNs130.tensorLiouvilleDef_92 u Δ).Ω := borel _
  have : BorelSpace (LinearRecurrenceNs130.tensorLiouvilleDef_92 u Δ).Ω := ⟨rfl⟩
  obtain ⟨μ, -, h_lt_hyp_1674, h_sum_hyp_258⟩ := (hL.mass 1 (ℂ × ℂ) (LinearRecurrenceNs130.tensorLiouvilleDef_92 u Δ) mvpoly_poly_submodule_exists_lem_6).1.2.2.2
  have h_lt_hyp_1256 : ∀ y : C.ring,
      Measurable fun z : (LinearRecurrenceNs130.tensorLiouvilleDef_92 u Δ).Ω => x z.1 y / D.eval z.1.1 := by
    intro y
    have h1 : Continuous fun z : (LinearRecurrenceNs130.tensorLiouvilleDef_92 u Δ).Ω => x z.1 y := (hcont y).domRestrict
    have h2 : Continuous fun z : (LinearRecurrenceNs130.tensorLiouvilleDef_92 u Δ).Ω => D.eval z.1.1 :=
      (Polynomial.continuous D).comp (continuous_fst.comp continuous_subtype_val)
    simp only [div_eq_mul_inv]
    exact h1.measurable.mul h2.measurable.inv
  let w : (LinearRecurrenceNs130.tensorLiouvilleDef_92 u Δ).Ω → Fin g → ℂ := fun z i => x z.1 (a i) / D.eval z.1.1
  have abs_exists_lem_488 : ∀ c : Fin g → ℂ,
      derivIntegralDef φ (∑ i, c i • a i) D = ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ := by
    intro c
    rw [deriv_norm_eq_lem_10 hsep (fun T hT => (h_le_hyp_9538 T).2.2 hT) hx,
      (h_sum_hyp_258 _ ((h_lt_hyp_1256 _).enorm.pow_const 2)).2]
    refine lintegral_congr fun z => ?_
    simp only [w, map_sum, map_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have hfin : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ < ⊤ := fun c => by
    rw [← abs_exists_lem_488]
    exact (hFE C.ring g (2 * g + 1) φ f _ D _ h_step_hyp_30238 hk h_measurable_hyp_72 hfm hI (hrep c)).2 (h_step_hyp_44314 c)
  have hpos : ∀ c : Fin g → ℂ, c ≠ 0 → 0 < ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ := by
    intro c hc
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hc
    have hω : ∑ i, c i • IsConvexMeasureLePred C i ≠ 0 := fun h0 =>
      hb (by rw [← hcoeff c b, h0, HahnSeries.coeff_zero]; rfl)
    have hA : aeval φ.1 D ≠ 0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 h_measurable_hyp_72 hk h_eq_hyp_8532.ne_zero
    have ha0 : ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) ≠ 0 := by
      intro h0
      have h3 := (hrep c).2
      rw [h0, zero_mul, Polynomial.aeval_subalgebra_coe] at h3
      exact mul_ne_zero hA hω h3.symm
    let polynomialRingsDef_766 : C.ring := (∑ i, c i • a i) * aeval φ D
    have h_step_hyp_19990 : polynomialRingsDef_766 ≠ 0 := fun h0 => by
      have h4 : (polynomialRingsDef_766 : ℂ⸨X⸩) = 0 := by rw [h0]; rfl
      simp only [polynomialRingsDef_766, Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe] at h4
      exact mul_ne_zero ha0 hA h4
    obtain ⟨z0, h_step_hyp_21172, h_step_hyp_25438⟩ : ∃ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, x z polynomialRingsDef_766 ≠ 0 := by
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      exact h_step_hyp_19990 (witt_subspace_eq_zero_lem_174 _ coeff_ne_zero_of_val_lem)
    have := h_lt_hyp_1674
    let W : Set (LinearRecurrenceNs130.tensorLiouvilleDef_92 u Δ).Ω := {z | x z.1 polynomialRingsDef_766 ≠ 0}
    have h_eq_hyp_8942 : IsOpen W := isOpen_ne_fun (hcont polynomialRingsDef_766).domRestrict continuous_const
    have h_mem_hyp_204 : W.Nonempty := ⟨⟨z0, h_step_hyp_21172⟩, h_step_hyp_25438⟩
    have h_step_hyp_38166 : W ⊆ Function.support fun z => ‖∑ i, c i * w z i‖ₑ ^ 2 := by
      intro z hz
      have hsplit : x z.1 polynomialRingsDef_766 = x z.1 (∑ i, c i • a i) * D.eval z.1.1 := by
        simp only [polynomialRingsDef_766]
        rw [map_mul, ← Polynomial.aeval_algHom_apply, (hx _ z.2).1, Polynomial.coe_aeval_eq_eval]
      have hw : ∑ i, c i * w z i = x z.1 (∑ i, c i • a i) / D.eval z.1.1 := by
        simp only [w, map_sum, map_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
      have hz' : x z.1 polynomialRingsDef_766 ≠ 0 := hz
      rw [hsplit] at hz'
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hz'
      simp only [Function.mem_support, hw]
      exact pow_ne_zero _ (enorm_ne_zero.2 (div_ne_zero h1 h2))
    rw [lintegral_pos_iff_support ((Finset.measurable_sum _ fun i _ =>
      (h_lt_hyp_1256 (a i)).const_mul _).enorm.pow_const 2)]
    exact lt_of_lt_of_le (h_eq_hyp_8942.measure_pos μ h_mem_hyp_204) (measure_mono h_step_hyp_38166)
  obtain ⟨H, hH, h_le_hyp_12802⟩ := norm_sum_eq_of_measurable_matrix_lem μ w (fun i => h_lt_hyp_1256 (a i)) hfin hpos
  refine ⟨φ, D, a, ?_, hrep, H, hH, fun c => (abs_exists_lem_488 c).trans (h_le_hyp_12802 c)⟩
  rw [coeff_eq_zero_lem_330 h_measurable_hyp_72]
  omega

theorem convex_measure_eq_of_matrix_lem_94 {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ c : Fin g → ℂ, (star c ⬝ᵥ A.mulVec c).re = (star c ⬝ᵥ B.mulVec c).re) : A = B := by
  rw [← sub_eq_zero]
  have h_eq_hyp_7904 : (A - B).IsHermitian := hA.sub hB
  have h0 : ∀ c : Fin g → ℂ, (star c ⬝ᵥ (A - B).mulVec c).re = 0 := fun c => by
    simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h c, sub_self]
  have hq : ∀ (i j : Fin g) (α : ℂ), i ≠ j →
      star (Pi.single i 1 + Pi.single j α : Fin g → ℂ) ⬝ᵥ
          (A - B).mulVec (Pi.single i 1 + Pi.single j α)
        = (A - B) i i + (A - B) i j * α + star α * (A - B) j i + star α * (A - B) j j * α := by
    intro i j α hij
    have hs : ∀ (l : Fin g) (b : ℂ), star (Pi.single l b : Fin g → ℂ) = Pi.single l (star b) := by
      intro l b; funext x; simp only [Pi.star_apply, Pi.single_apply]; split_ifs <;> simp
    rw [star_add, hs, hs, star_one]
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply, mul_add,
      add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
      one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hd : ∀ i : Fin g, (A - B) i i = 0 := by
    intro i
    have h1 := h0 (Pi.single i 1)
    have h2 : star (Pi.single i 1 : Fin g → ℂ) ⬝ᵥ (A - B).mulVec (Pi.single i 1) = (A - B) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [h2] at h1
    have h3 := h_eq_hyp_7904.apply i i
    apply Complex.ext h1
    have := congrArg Complex.im h3
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.zero_im]; linarith
  ext i j
  by_cases hij : i = j
  · subst hij; simpa using hd i
  have e1 := h0 (Pi.single i 1 + Pi.single j 1)
  have e2 := h0 (Pi.single i 1 + Pi.single j Complex.I)
  rw [hq i j _ hij] at e1 e2
  have h3 := h_eq_hyp_7904.apply i j
  rw [hd i, hd j] at e1 e2
  rw [← h3] at e1 e2
  simp only [Complex.star_def, star_one, Complex.conj_I] at e1 e2
  have hz : (A - B) j i = 0 := by
    apply Complex.ext
    · simp at e1
      simp only [Matrix.sub_apply, Complex.sub_re, Complex.zero_re]; linarith
    · simp at e2
      simp only [Matrix.sub_apply, Complex.sub_im, Complex.zero_im]; linarith
  rw [← h3, hz, star_zero]
  rfl

theorem convex_measure_eq_lem_2498 {A A' : Subalgebra ℂ ℂ⸨X⸩} (e : A ≃ₐ[ℂ] A') (φ a : A) (D : ℂ[X]) :
    derivIntegralDef (e φ) (e a) D = derivIntegralDef φ a D := by
  unfold derivIntegralDef
  congr 1; funext T
  let q : LinearRecurrenceNs130.matrix_linear_nonempty_lem_12 (e φ) T ≃ LinearRecurrenceNs130.matrix_linear_nonempty_lem_12 φ T :=
    { toFun := fun x => ⟨(x.1).comp e.toAlgHom, by simpa [LinearRecurrenceNs130.matrix_linear_nonempty_lem_12] using x.2⟩
      invFun := fun x => ⟨(x.1).comp e.symm.toAlgHom, by simpa [LinearRecurrenceNs130.matrix_linear_nonempty_lem_12] using x.2⟩
      left_inv := fun x => by ext y; simp
      right_inv := fun x => by ext y; simp }
  exact Eq.trans (tsum_congr fun x => rfl)
    (q.tsum_eq (fun x : LinearRecurrenceNs130.matrix_linear_nonempty_lem_12 φ T => ‖x.1 a / D.eval T‖ₑ ^ 2))

theorem convex_measure_eq_lem_2536 {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : Genus.IsCoeffEqZeroPred6 μ Φ) {y : ℂ⸨X⸩}
    (hy : y ≠ 0) : (Φ y).order = y.order := by
  obtain ⟨h1, h2⟩ := hch y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  refine core_arithmetic_eq_zero_of_coeff_lem h1 ?_
  rw [h2]
  refine mul_ne_zero (Units.ne_zero _) ?_
  have := HahnSeries.leadingCoeff_ne_zero.2 hy
  rwa [HahnSeries.leadingCoeff_eq] at this

theorem matrix_det_eq_of_computable_lem (hL : CoreArithmeticNs134) (hE : IsMvpolyPolyDegLtPred4) (hF : IsContMatrixAbsExistsPred2) (hD : ArtinGaloisNs52) (hFE : IsLinearRecurrenceIffPred10)
    {g : ℕ} (C : CoreArithmeticNs2430 ℂ g) (hV : C.CoreArithmeticModelNs) (hI : IsIntegrallyClosed C.ring) (C' : CoreArithmeticNs2430 ℂ g)
    (μ : ℂˣ) (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (H H' : Matrix (Fin g) (Fin g) ℂ) (hX : C.PolynomialRingsNs34)
    (hV' : C'.CoreArithmeticModelNs) (h_step_hyp_42678 : C.MatrixLinearNs62 C' μ Φ) (hG : IsSumMatrixLtPred C H) (hG' : IsSumMatrixLtPred C' H') :
    H.det.re * ‖mvpolyPolyMvpolyDef C' C‖ ^ 2 = ‖(μ : ℂ)‖ ^ (2 * ∑ a, nat_deg_exists_lem_2 C a) * H'.det.re := by
  obtain ⟨φ, D, a, h_step_hyp_30152, hrep, -, -, -⟩ := prime_val_lt_lem_2 hL hE hF hD hFE C hV hI
  obtain ⟨hδ, matrix_linear_eq_lem_5150, ⟨-, hmono, hrange⟩, hiso⟩ := hF g C hV
  obtain ⟨-, h_le_hyp_1510, -, -⟩ := hF g C' hV'
  obtain ⟨diff_deriv_eq_lem_12, hfo⟩ := hiso C' μ Φ h_step_hyp_42678
  let e : C.ring ≃ₐ[ℂ] C'.ring :=
    (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h_step_hyp_42678.2)
  have he : ∀ y : C.ring, (e y : ℂ⸨X⸩) = Φ y := fun y => rfl
  have h_le_hyp_15252 : ∀ i, IsConvexMeasureLePred C i ∈ forms C.ring := fun i => (matrix_linear_eq_lem_5150 _).2 (by simp [hδ])
  let M : Matrix (Fin g) (Fin g) ℂ := fun b i =>
    (Φ (IsConvexMeasureLePred C i) * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))).coeff (nat_deg_exists_lem_2 C' b - 1 : ℤ)
  have h_step_hyp_20804 : ∀ i, Φ (IsConvexMeasureLePred C i) * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1)) = ∑ b, M b i • IsConvexMeasureLePred C' b :=
    fun i => (h_le_hyp_1510 _).1 (hfo _ (h_le_hyp_15252 i))
  have h_step_hyp_31246 : ∀ c : Fin g → ℂ, Φ (∑ i, c i • IsConvexMeasureLePred C i) * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1)) =
      ∑ b, (M.mulVec c) b • IsConvexMeasureLePred C' b := by
    intro c
    simp only [← mvpoly_poly_separable_eventually_lem, map_sum, map_mul, AlgEquiv.commutes, Finset.sum_mul, Matrix.mulVec,
      dotProduct]
    simp only [mul_assoc, h_step_hyp_20804, ← mvpoly_poly_separable_eventually_lem, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hnn : ∀ (K : Matrix (Fin g) (Fin g) ℂ), K.PosDef → ∀ c : Fin g → ℂ,
      0 ≤ (star c ⬝ᵥ K.mulVec c).re := fun K hK c => by
    have h := hK.posSemidef.dotProduct_mulVec_nonneg c
    simpa using (Complex.le_def.1 h).1
  have hq : ∀ c : Fin g → ℂ, (star c ⬝ᵥ H.mulVec c).re =
      (star c ⬝ᵥ (M.conjTranspose * H' * M).mulVec c).re := by
    intro c
    have h1 := hG.2 c φ (∑ i, c i • a i) D h_step_hyp_30152 (hrep c)
    have h_eq_hyp_5202 : MatrixLinearCommNs (e φ) (e (∑ i, c i • a i)) D (∑ b, (M.mulVec c) b • IsConvexMeasureLePred C' b) := by
      refine ⟨(hrep c).1, ?_⟩
      rw [← h_step_hyp_31246, he, he, diff_deriv_eq_lem_12, ← mul_assoc, ← map_mul, (hrep c).2, map_mul,
        Polynomial.aeval_subalgebra_coe, Polynomial.aeval_subalgebra_coe, he,
        Polynomial.aeval_algHom_apply]
      ring
    have h_ne_zero_hyp_34 : (φ : ℂ⸨X⸩) ≠ 0 := fun h0 => by
      rw [h0, HahnSeries.order_zero] at h_step_hyp_30152; exact lt_irrefl _ h_step_hyp_30152
    have h_le_hyp_14824 : (e φ : ℂ⸨X⸩).order < 0 := by rw [he, convex_measure_eq_lem_2536 h_step_hyp_42678.1 h_ne_zero_hyp_34]; exact h_step_hyp_30152
    have h2 := hG'.2 (M.mulVec c) (e φ) (e (∑ i, c i • a i)) D h_le_hyp_14824 h_eq_hyp_5202
    rw [convex_measure_eq_lem_2498, h1] at h2
    rw [(ENNReal.ofReal_eq_ofReal_iff (hnn H hG.1 c) (hnn H' hG'.1 _)).1 h2]
    congr 1
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hHK : H = M.conjTranspose * H' * M :=
    convex_measure_eq_of_matrix_lem_94 hG.1.1 (Matrix.isHermitian_conjTranspose_mul_mul M hG'.1.1) hq
  have h_lt_hyp_2276 : ∀ i, 1 ≤ nat_deg_exists_lem_2 C i ∧ nat_deg_exists_lem_2 C i ∈ C.card_le_of_prime_lem_16 := fun i => by
    have hm' : nat_deg_exists_lem_2 C i ∈ (C.card_le_of_prime_lem_16 : Set ℕ) := by rw [← hrange]; exact ⟨i, rfl⟩
    have hm : nat_deg_exists_lem_2 C i ∈ C.card_le_of_prime_lem_16 := hm'
    exact ⟨(hV.range _ hm).1, hm⟩
  have hlead : ∀ i, (∀ m < (nat_deg_exists_lem_2 C i : ℤ) - 1,
      (Φ (IsConvexMeasureLePred C i) * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))).coeff m = 0) ∧
      (Φ (IsConvexMeasureLePred C i) * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))).coeff ((nat_deg_exists_lem_2 C i : ℤ) - 1) =
        ((μ ^ ((nat_deg_exists_lem_2 C i : ℤ) - 1 + 1) : ℂˣ) : ℂ) := fun i =>
    coeff_eq_zero_lem_102 h_step_hyp_42678.1 (coeff_eq_zero_lem_158 hV hX i (h_lt_hyp_2276 i).1 (h_lt_hyp_2276 i).2).1
      (coeff_eq_zero_lem_158 hV hX i (h_lt_hyp_2276 i).1 (h_lt_hyp_2276 i).2).2
  let P : Matrix (Fin g) (Fin g) ℂ := fun r b => (IsConvexMeasureLePred C' b).coeff (nat_deg_exists_lem_2 C r - 1 : ℤ)
  let N : Matrix (Fin g) (Fin g) ℂ := fun r i =>
    (Φ (IsConvexMeasureLePred C i) * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))).coeff (nat_deg_exists_lem_2 C r - 1 : ℤ)
  have h_eq_hyp_5400 : P * M = N := by
    ext r i
    rw [Matrix.mul_apply]
    have := congrArg (fun y : ℂ⸨X⸩ => y.coeff (nat_deg_exists_lem_2 C r - 1 : ℤ)) (h_step_hyp_20804 i)
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [show N r i = _ from this]
    exact Finset.sum_congr rfl fun b _ => mul_comm (P r b) (M b i)
  have h_det_hyp_86 : N.det = (μ : ℂ) ^ (∑ a, nat_deg_exists_lem_2 C a) := by
    rw [Matrix.det_of_isLowerTriangular N (fun r i hri => ?_)]
    · rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [N]
      rw [(hlead i).2, sub_add_cancel, zpow_natCast, Units.val_pow_eq_pow_val]
    · simp only [N]
      have : nat_deg_exists_lem_2 C r < nat_deg_exists_lem_2 C i := hmono hri
      exact (hlead i).1 _ (by omega)
  have h_step_hyp_22058 : mvpolyPolyMvpolyDef C' C = P.det := by
    rw [mvpolyPolyMvpolyDef, ← Matrix.det_transpose]
    rfl
  have diff_det_eq_of_matrix_lem_6 : H.det = star M.det * H'.det * M.det := by
    rw [hHK, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have hnorm : ‖mvpolyPolyMvpolyDef C' C‖ * ‖M.det‖ = ‖(μ : ℂ)‖ ^ (∑ a, nat_deg_exists_lem_2 C a) := by
    rw [h_step_hyp_22058, ← norm_mul, ← Matrix.det_mul, h_eq_hyp_5400, h_det_hyp_86, norm_pow]
  have core_arithmetic_eq_of_has_deriv_lem_2 : H.det.re = ‖M.det‖ ^ 2 * H'.det.re := by
    rw [diff_det_eq_of_matrix_lem_6, show star M.det * H'.det * M.det = star M.det * M.det * H'.det by ring,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [core_arithmetic_eq_of_has_deriv_lem_2, pow_mul', ← hnorm]
  ring

end ConvexMeasureNs574

theorem ConvexMeasureNs574 : IsCoreArithmeticEqPred1814 := by
  intro hL hE hF hD hFE hInv g C hV hI
  refine ⟨?_, fun C' μ Φ H H' hX hV' h_step_hyp_42678 hG hG' =>
    ConvexMeasureNs574.matrix_det_eq_of_computable_lem hL hE hF hD hFE C hV hI C' μ Φ H H' hX hV' h_step_hyp_42678 hG hG'⟩
  obtain ⟨φ, D, a, h_step_hyp_30152, hrep, H, hH, abs_exists_lem_488⟩ := ConvexMeasureNs574.prime_val_lt_lem_2 hL hE hF hD hFE C hV hI
  refine ⟨H, hH, fun c φ' a' D' hφ' hr => ?_⟩
  rw [← abs_exists_lem_488 c]
  exact hInv C.ring g φ' a' φ (∑ i, c i • a i) D' D _ (hE.val_fld_2382.1 g C hV) hI hφ' h_step_hyp_30152 hr (hrep c)

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
