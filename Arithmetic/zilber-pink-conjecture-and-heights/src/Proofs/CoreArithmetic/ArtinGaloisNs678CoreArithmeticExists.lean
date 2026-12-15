import Proofs.ArtinGalois.ArtinGaloisNs678ArtinGaloisEq
import Proofs.CoreArithmetic.CoreArithmeticInjNsInjCoreArithmetic1706
import Proofs.CoreArithmetic.CoreArithmeticNs1376ArtinGaloisEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 ArtinGaloisClosureNs tensor_liouville_le_lem_2 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 mvpoly_poly_le_lem_312 witt_subspace_mem_lem_138)
variable {g r M m n : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.R (complex_analytic_eq_lem_356 complex_analytic_eq_lem_952)
open OptimalSubvarieties.CoreArithmeticInjNs (wt pp coeffDef_70)

theorem core_arithmetic_exists_lem_496 {L : ℕ} (hL : 0 < L) {a : ArtinGaloisFramesNs (g + r)} {o : complexAnalyticDef_96 r} (h : wt a = coeffDef_70 o) : CoreArithmeticNs1946 L a :=
  ⟨o, 1, by rw [abs_one]; exact_mod_cast hL, fun j => by rw [Int.cast_one, one_mul, ← OptimalSubvarieties.CoreArithmeticInjNs.abs_exists_lem_424, ← h]; rfl⟩
theorem core_arithmetic_prop_lem_2660 (i : artinGaloisDef_1040 (g + r)) : wt (Pi.single i 1 : ArtinGaloisFramesNs (g + r)) = 0 ∨
    ∃ p, i = matrix_linear_eq_lem_9940 g r (.inr (.inr p)) ∧ wt (Pi.single i 1 : ArtinGaloisFramesNs (g + r)) = Pi.single p 1 := by
  by_cases h : ∃ p, i = matrix_linear_eq_lem_9940 g r (.inr (.inr p))
  · obtain ⟨p, rfl⟩ := h
    exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
  · exact .inl (funext fun j => Pi.single_eq_of_ne (fun e => h ⟨j, e.symm⟩) _)
theorem core_arithmetic_prop_of_coprime_lem_12 {L : ℕ} (hL : 0 < L) (h2 : IsCoprime (2 : ℤ) L) {A : AbelianHeightsNs14 (g + r) ℤ}
    (s : CoreArithmeticNs1746 L (Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A)) (h : ∀ a, CoreArithmeticNs1946 L a → (L : ℤ) ∣ coreArithmeticDef_62 (A *ᵥ a) a) : CoreArithmeticNs1746 L A := by
  have matrix_linear_eq_lem_2540 : ∀ a b, (L : ℤ) ∣ coreArithmeticDef_62 (A *ᵥ a) b - coreArithmeticDef_62 (A *ᵥ b) a := fun a b => by
    have : coreArithmeticDef_62 (A *ᵥ a) b - coreArithmeticDef_62 (A *ᵥ b) a = a ⬝ᵥ (Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A) *ᵥ b := by
      rw [MatrixLinearNs2372.CoreArithmeticInjNs.matrix_linear_eq_zero_lem_1124 a, sub_neg_eq_add, coreArithmeticDef_62, coreArithmeticDef_62, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec a Aᵀ, vecMul_transpose]
    rw [this]
    exact Finset.dvd_sum (s := Finset.univ) fun i _ =>
      (Finset.dvd_sum (s := Finset.univ) fun j _ => (s i j).mul_right (b j)).mul_left (a i)
  have l1 : ∀ i, CoreArithmeticNs1946 L (Pi.single i 1 : ArtinGaloisFramesNs (g + r)) := fun i => by
    rcases core_arithmetic_prop_lem_2660 i with e | ⟨p, -, e⟩
    · exact core_arithmetic_exists_lem_496 (o := none) hL e
    · obtain ⟨o, ho⟩ := OptimalSubvarieties.CoreArithmeticInjNs.core_arithmetic_exists_lem_848 p; exact core_arithmetic_exists_lem_496 hL (e.trans ho.symm)
  have sqrtNormIntegralDef : ∀ i j, i ≠ j → CoreArithmeticNs1946 L (Pi.single i 1 + Pi.single j 1 : ArtinGaloisFramesNs (g + r)) := fun i j hij => by
    rcases core_arithmetic_prop_lem_2660 i with e | ⟨p, rfl, e⟩ <;> rcases core_arithmetic_prop_lem_2660 j with e' | ⟨p', rfl, e'⟩
    · exact core_arithmetic_exists_lem_496 (o := none) hL (by rw [map_add, e, e', add_zero]; rfl)
    · obtain ⟨o, ho⟩ := OptimalSubvarieties.CoreArithmeticInjNs.core_arithmetic_exists_lem_848 p'; exact core_arithmetic_exists_lem_496 hL (by rw [map_add, e, e', zero_add, ho])
    · obtain ⟨o, ho⟩ := OptimalSubvarieties.CoreArithmeticInjNs.core_arithmetic_exists_lem_848 p; exact core_arithmetic_exists_lem_496 hL (by rw [map_add, e, e', add_zero, ho])
    · obtain ⟨o, ho⟩ := OptimalSubvarieties.CoreArithmeticInjNs.core_arithmetic_exists_lem_406 (i := p) (i' := p') fun e => hij (e ▸ rfl)
      exact core_arithmetic_exists_lem_496 hL (by rw [map_add, e, e', ho])
  have b : ∀ i j, (L : ℤ) ∣ coreArithmeticDef_62 (A *ᵥ Pi.single j 1) (Pi.single i 1) := fun i j => by
    by_cases e : j = i
    · rw [e]; exact h _ (l1 i)
    have k := dvd_add (dvd_sub (dvd_sub (h _ (sqrtNormIntegralDef j i e)) (h _ (l1 i))) (h _ (l1 j))) (matrix_linear_eq_lem_2540 (Pi.single j 1) (Pi.single i 1))
    refine h2.symm.dvd_of_dvd_mul_left ?_
    convert k using 1
    simp only [mulVec_add, MatrixLinearNs2372.CoreArithmeticInjNs.matrix_linear_eq_lem_7984, MatrixLinearNs2372.CoreArithmeticInjNs.matrix_linear_eq_lem_2212]
    ring
  intro i j
  have := MatrixLinearNs2372.CoreArithmeticInjNs.abs_dvd_lem_10 (l := L) (d := A *ᵥ Pi.single j 1) (fun x => by
    rw [MatrixLinearNs2372.CoreArithmeticInjNs.matrix_linear_eq_zero_lem_1124, dvd_neg, coreArithmeticDef_62, dotProduct_mulVec]
    refine Finset.dvd_sum (s := Finset.univ) fun i _ => Dvd.dvd.mul_right ?_ _
    have := b i j
    rwa [coreArithmeticDef_62, dotProduct_mulVec, dotProduct_single, mul_one] at this) i
  simpa using this

theorem core_arithmetic_prop_of_coprime_lem_10 (hA : IsArtinGaloisExistsPred200) (H : IsArtinGaloisLtPred8) (lw : Lw g M) {c₀ : MatrixLinearNs1568 g M} {τ : ℂ → ArtinGaloisNs1088 (g + r)} {R : IsMultiplicativeSpectrumPoint (g + r)} {e L : ℕ}
    (hR : AbelianHeightsNs16 M R) (sq : (R.1 - 1) * (R.1 - 1) = 0) (convexMeasureDef_642 : 0 < L) (matrixDef_390 : IsCoprime (2 * M : ℤ) L)
    (hu : ∀ u ∈ MatrixLinearNs4, τ u ∈ absDef_574 g r ∧ OptimalSubvarieties.co M (τ u) (none, c₀) ≠ 0 ∧ τ (u + e) = arithmeticAction R.1 (τ u)) {s₀ ρ : ℚ} {μ k : ℤ} {D : ℕ}
    (hm : s₀ * e = μ) {a : ArtinGaloisFramesNs (g + r)} {η : ArtinGaloisFramesNs g} (h_step_hyp_33182 : IsTendstoExistsPred4 (fun u => matrix_linear_le_lem_562 L c₀ (τ u) ((4 : ℤ) • a + (2 * L : ℤ) • matrix_det_eq_lem η)) ρ)
    (e1 : D * ρ = k * s₀) : IsAbsExistsPred382 L (R.1 - 1) (-2 * μ) a D k := by
  have M0 := polynomial_rings_lt_lem_180 lw
  obtain ⟨q, hq⟩ : 4 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
  obtain ⟨-, pm, κ, hκ⟩ := hA g r M lw c₀ R hR.1 fun a b => dvd_trans (by norm_num) (hR.2 a b)
  have polynomial_rings_lt_lem_158 : ∀ x, wt ((R.1 - 1) *ᵥ x) = 0 := fun x => funext fun j => by
    rw [sub_mulVec, one_mulVec]; exact sub_eq_zero.2 (artin_galois_eq_lem_5876 (pm L) x j)
  obtain ⟨ν, hν⟩ : ∃ ν, R.1 = 1 + ν := ⟨R.1 - 1, by abel⟩
  rw [hν, add_sub_cancel_left] at sq polynomial_rings_lt_lem_158 ⊢
  have up : ∀ n : ℕ, ∀ u ∈ MatrixLinearNs4, u + n ∈ MatrixLinearNs4 := fun n u a => by
    change 0 < (u + n).im
    rw [add_im, natCast_im, add_zero]; exact a
  have it : ∀ (n : ℕ) x, ∀ u ∈ MatrixLinearNs4, matrix_linear_le_lem_562 L c₀ (τ u) x =
      (MatrixLinearNs1842.hasDerivDef_8 M ^ κ) ^ n * matrix_linear_le_lem_562 L c₀ (τ (u + (n * e : ℕ))) (x + (n : ℤ) • ν *ᵥ x) := fun n x u a => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := hu _ (up (n * e) u a)
      rw [ih, (hκ _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 L convexMeasureDef_642).1, ← polynomial_rings_eq_lem_3516, ← mul_assoc, ← pow_succ, hν]
      congr 2
      · congr 1; push_cast; ring
      · rw [add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, sq, zero_mulVec]
        push_cast; module
  have matrix_linear_mem_lem_1776 : MatrixLinearNs1842.hasDerivDef_8 M ^ (8 * M ^ 2) = 1 := MatrixLinearNs2372.ComplexAnalyticNs108.R.polynomial_rings_ne_zero_lem_82 M0
  generalize hx : (4 : ℤ) • a + (2 * L : ℤ) • matrix_det_eq_lem η = x at h_step_hyp_33182
  have l1 : (L : ℂ) ≠ 0 := by exact_mod_cast convexMeasureDef_642.ne'
  obtain ⟨c, hc⟩ := CoreArithmeticNs1376.core_arithmetic_eq_lem_25028 (w := (4 * q ^ 2 * coreArithmeticDef_62 (ν *ᵥ x) x : ℤ) / L) (T := 8 * M ^ 2 * L * e) h_step_hyp_33182 fun u a => by
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := hu _ (up (8 * M ^ 2 * L * e) u a)
    rw [it (8 * M ^ 2 * L) x u a, pow_right_comm, pow_mul, matrix_linear_mem_lem_1776, one_pow, one_pow, one_mul,
      (OptimalSubvarieties.CoreArithmeticInjNs.core_arithmetic_prop_lem_3806 H convexMeasureDef_642.ne' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406).1.sum_eq_lem_20 x (((M : ℤ) ^ 2) • pp (ν *ᵥ x)) (by rw [map_smul]; push_cast; module)
        (by rw [map_smul, polynomial_rings_lt_lem_158, smul_zero]), MatrixLinearNs2372.CoreArithmeticInjNs.matrix_linear_eq_lem_5892, coreArithmeticDef_2886]
    congr 2
    rw [hq]; push_cast; field_simp; ring
  have matrix_linear_eq_lem_9940 : 8 * M ^ 2 * μ * L ^ 2 * k = D * (L * c - 4 * q ^ 2 * coreArithmeticDef_62 (ν *ᵥ x) x) := by
    have l1 : (L : ℚ) ≠ 0 := by positivity
    field_simp at hc
    rw [← Int.cast_inj (α := ℚ)]
    push_cast at hc ⊢
    linear_combination D * hc - 8 * M ^ 2 * L ^ 2 * e * e1 - 8 * M ^ 2 * L ^ 2 * k * hm
  refine ⟨4 * q ^ 2 * (8 * coreArithmeticDef_62 (ν *ᵥ a) (matrix_det_eq_lem η) + 8 * coreArithmeticDef_62 (ν *ᵥ matrix_det_eq_lem η) a + 4 * L * coreArithmeticDef_62 (ν *ᵥ matrix_det_eq_lem η) (matrix_det_eq_lem η)) - c,
    (2 * M) ^ 2, matrixDef_390.pow_left, ?_⟩
  rw [← hx] at matrix_linear_eq_lem_9940
  simp only [mulVec_add, mulVec_smul, MatrixLinearNs2372.CoreArithmeticInjNs.matrix_linear_eq_lem_7984, MatrixLinearNs2372.CoreArithmeticInjNs.matrix_linear_eq_lem_2212, MatrixLinearNs2372.CoreArithmeticInjNs.matrix_linear_eq_lem_5892, MatrixLinearNs2372.CoreArithmeticInjNs.matrix_linear_eq_lem_10496, hq] at matrix_linear_eq_lem_9940 ⊢
  push_cast at matrix_linear_eq_lem_9940 ⊢
  linear_combination -matrix_linear_eq_lem_9940
theorem core_arithmetic_dvd_lem_64 {L D : ℕ} {N N' : AbelianHeightsNs14 (g + r) ℤ} {s s' k : ℤ} {a : ArtinGaloisFramesNs (g + r)} (CoreArithmeticNs646 : 0 < D) (h : IsAbsExistsPred382 L N s a D k)
    (h' : IsAbsExistsPred382 L N' s' a D k) : (L : ℤ) ∣ coreArithmeticDef_62 ((s' • N - s • N') *ᵥ a) a := by
  obtain ⟨b, t, h1, h2⟩ := h
  obtain ⟨b', t', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := h'
  refine (h1.mul_left linear_recurrence_eq_lem_486).symm.dvd_of_dvd_mul_left ⟨t * s * b' - t' * s' * b, mul_left_cancel₀
    (show (D : ℤ) ≠ 0 by positivity) ?_⟩
  simp only [sub_mulVec, smul_mulVec, MatrixLinearNs2372.CoreArithmeticInjNs.matrix_linear_eq_lem_2928, MatrixLinearNs2372.CoreArithmeticInjNs.matrix_linear_eq_lem_5892]
  linear_combination t * s * linear_recurrence_eq_lem_500 - t' * s' * h2

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ x z : Γ} {ρ σ : ℚ}
def IsFinrankNeZeroPred10 (γ x : Γ) (ρ : ℚ) : Prop := ∃ (d : ℕ) (a : ℤ), 0 < d ∧ d * ρ = a ∧ x ^ d = γ ^ a
theorem core_arithmetic_iff_lem_442 (h0 : 0 < γ) (h1 : γ ≠ 1) (hx : IsFinrankNeZeroPred10 γ x ρ) (hz : IsFinrankNeZeroPred10 γ z σ) (D : ℕ) (k : ℤ) :
    x ^ D = z ^ k ↔ D * ρ = k * σ := by
  obtain ⟨d, a, d0, e1, e2⟩ := hx
  obtain ⟨d', a', h_finrank_le_hyp_128, f1, f2⟩ := hz
  have p1 : (x ^ D) ^ (d * d') = γ ^ (a * (D * d' : ℕ)) := by
    rw [_root_.zpow_mul, ← e2, _root_.zpow_natCast, ← pow_mul, ← pow_mul]; congr 1; ring
  have p2 : (z ^ k) ^ (d * d') = γ ^ (a' * (k * d)) := by
    rw [_root_.zpow_mul, ← f2, ← _root_.zpow_natCast (z ^ k), ← _root_.zpow_natCast z, ← _root_.zpow_mul,
      ← _root_.zpow_mul]
    congr 1; push_cast; ring
  rw [← pow_left_inj₀ zero_le zero_le (mul_pos d0 h_finrank_le_hyp_128).ne', p1, p2, (zpow_right_injective₀ h0 h1).eq_iff,
    ← Int.cast_inj (α := ℚ)]
  push_cast
  rw [← e1, ← f1, ← mul_right_inj' (show (d : ℚ) * d' ≠ 0 by positivity) (b := D * ρ)]
  constructor <;> intro h <;> linear_combination h
theorem core_arithmetic_eq_lem_19828 (h0 : 0 < γ) {E : ℕ} (h : IsFinrankNeZeroPred10 γ (γ ^ E * x) ρ) : IsFinrankNeZeroPred10 γ x (ρ - E) := by
  obtain ⟨d, a, d0, e1, e2⟩ := h
  refine ⟨d, a - (E * d : ℕ), d0, by push_cast; linear_combination e1, ?_⟩
  rw [zpow_sub₀ h0.ne', ← e2, mul_pow, ← pow_mul, zpow_natCast, mul_div_cancel_left₀ _ (pow_ne_zero _ h0.ne')]
end
theorem val_prop_lem_12 {s : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} (o : CoreArithmeticNs28 s y u₀ O) {f w : ℂ → ℂ} (hw : IsMvpolyPolyAnalyticExistsPred4 s y w)
    (matrix_linear_iff_lem_906 : IsTendstoExistsPred4 w 1) (h : IsMvpolyPolyAnalyticExistsPred4 s y f) {ρ : ℚ} (h0 : 0 ≤ ρ) (a : IsTendstoExistsPred4 f ρ) : IsFinrankNeZeroPred10 (O.valuation (w u₀)) (O.valuation (f u₀)) ρ := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 h0)
  have e : (ρ.den : ℚ) * ρ = k * 1 := by rw [Rat.den_mul_eq_num, hk]; simp
  refine ⟨ρ.den, k, ρ.pos, by simpa using e, ?_⟩
  rw [zpow_natCast, ← map_pow, ← map_pow]
  exact le_antisymm ((o.2.2 _ _ _ _ (complex_analytic_eq_lem_356 h _) (complex_analytic_eq_lem_356 hw _) (complex_analytic_eq_lem_952 a _) (complex_analytic_eq_lem_952 matrix_linear_iff_lem_906 _)).2 e.ge)
    ((o.2.2 _ _ _ _ (complex_analytic_eq_lem_356 hw _) (complex_analytic_eq_lem_356 h _) (complex_analytic_eq_lem_952 matrix_linear_iff_lem_906 _) (complex_analytic_eq_lem_952 a _)).2 e.le)
theorem core_arithmetic_prop_lem_2026 {s : ℝ} (hs : 0 < s) {f : ℂ → ℂ} {E : ℕ} {ρ : ℚ} (h : IsTendstoExistsPred4 (fun u => (s * ex u) ^ E * f u) ρ) :
    IsTendstoExistsPred4 f (ρ - E) := by
  obtain ⟨c, c0, h⟩ := h
  have s0 : (s : ℂ) ^ E ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hs.ne')
  refine ⟨c / s ^ E, div_ne_zero c0 s0, (h.div_const _).congr fun u => ?_⟩
  have e : ex (ρ * u) = ex u ^ E * ex ((ρ - E : ℚ) * u) := by
    rw [CoreArithmeticNs1376.matrix_linear_ne_zero_lem_140, ← CoreArithmeticNs1376.artin_galois_eq_lem_10166]; congr 1; push_cast; ring
  have a := pow_ne_zero E (CoreArithmeticNs1376.torus_fourier_ne_zero_lem_4 u)
  have b := CoreArithmeticNs1376.torus_fourier_ne_zero_lem_4 ((ρ - E : ℚ) * u)
  beta_reduce
  rw [e, mul_pow]
  generalize ex ((ρ - E : ℚ) * u) = B at b
  generalize ex u ^ E = A at a
  generalize (s : ℂ) ^ E = C at s0
  field_simp
end OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
