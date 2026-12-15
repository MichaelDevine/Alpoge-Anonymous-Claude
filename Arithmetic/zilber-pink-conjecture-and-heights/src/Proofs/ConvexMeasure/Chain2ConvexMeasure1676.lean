module
public import Proofs.ConvexMeasure.Chain2ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart12
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.Chain2ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart15
public import Proofs.ConvexMeasure.Chain2ConvexMeasure1676Part3

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Chain2
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ} (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1676 {s : Sc} {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s} {j : ℕ} {B : convexMeasureDef_764 s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs2 d 𝒮 B G ε D) (hε : ε ≤ ε') : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs2 d 𝒮 B G ε' D := ⟨h.rat, h.lift.mono hε hε, h.off⟩
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.core_arithmetic_prop_lem_3122 {s : Sc} (hs : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24 s) {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s} {j : ℕ} {B : convexMeasureDef_764 s n C₀ j} {y : A.M.F}
    {R R' D D' ε ε' : ℝ} (h : Arithmetic2.ConvexMeasureBoxNs.MatrixLinearStateNs d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    Arithmetic2.ConvexMeasureBoxNs.MatrixLinearStateNs d 𝒮 B y R' D' ε' :=
  have hl := mul_le_mul_of_nonneg_right hε hs.tendsto_eventually_lem_46.le
  ⟨h.rat.mono hR hD, h.prop_fld_452, h.shadow.mono hε fun _ ⟨yo, sh, range, sum_ne_zero_of_abs_lem⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, sum_ne_zero_of_abs_lem.trans hl⟩⟩
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_of_prime_zmod_lem_42 {s : Sc} {p : Nat.Primes} (S : ConvexMeasureIncNs (p := p) (A.res p) n s.lam (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) {q q' : ℕ} [NeZero q]
    [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n) {y G : (A.res p).M.F}
    {yo : (towerBound → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (sum_ne_zero_of_abs_lem : dist y (S.convexMeasureDef_4 (yo B.X)) ≤ δ)
    (lift : ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) → dist G (S.convexMeasureDef_4 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • G)) (y ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • G) ≤ e) :
    ConvexMeasureNs2114 S.T s j (e + 2 * δ + 2 * (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * ε)) q' yo := by
  set ϱ := convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam
  have hX := convex_measure_eq_lem_2088 hq B.val_fld_4726
  have hY := abs_zmod_le_lem_4 (convex_measure_eq_lem_2088 hq' B.val_fld_2586).1
  have close : ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) → dist (y ⊞₂ ϱ • G) (S.convexMeasureDef_4 (yo B.X ⊞₂ ϱ • S.T.G j E)) ≤ δ + ϱ * ε := by
    intro E hE
    rw [S.convex_measure_eq_lem_510, S.convex_measure_eq_zero_lem_566]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add sum_ne_zero_of_abs_lem ?_)
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left (lift E hE) ϱ.2
  have box : ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) → dist (yo (convex_measure_eq_lem_1760 (B.g p) B.X) ⊞₂ ϱ • S.T.G j E) (yo B.X ⊞₂ ϱ • S.T.G j E) ≤
      e + 2 * δ + 2 * (ϱ * ε) := by
    intro E hE
    have h_exp_le_hyp_114 : ConvexMeasureNs1482 s (convex_measure_eq_lem_1760 (B.g p)⁻¹ E) (core_arithmetic_iff_lem_206 B.Y) := by
      have := hE.convex_measure_eq_lem_1760 hY (B.g p)⁻¹
      rwa [show convex_measure_eq_lem_1760 (B.g p)⁻¹ (core_arithmetic_iff_lem_206 B.Y) = core_arithmetic_iff_lem_206 B.Y from
        congrArg core_arithmetic_iff_lem_206 ((congrArg (convex_measure_eq_lem_1760 (B.g p)⁻¹) (B.mvpolyPolyDef_312 p).symm).trans (core_arithmetic_eq_lem_12090 _ _))] at this
    have IsSumEqZeroPred6 : yo (convex_measure_eq_lem_1760 (B.g p) B.X) ⊞₂ ϱ • S.T.G j E = B.g p • (yo B.X ⊞₂ ϱ • S.T.G j (convex_measure_eq_lem_1760 (B.g p)⁻¹ E)) := by
      rw [convex_measure_eq_lem_3814, smul_comm, eqv _ _ hX, (S.T.convex_measure_le_lem_3974 j hj).eqv _ _ h_exp_le_hyp_114.1, convex_measure_eq_lem_930]
    have h₁ := close _ h_exp_le_hyp_114
    rw [← dist_smul (B.g p), dist_comm] at h₁
    rw [IsSumEqZeroPred6, ← S.prime_iff_lem_38, S.convex_measure_eq_lem_6066]
    linarith [close E hE, dist_triangle4 (B.g p • S.convexMeasureDef_4 (yo B.X ⊞₂ ϱ • S.T.G j (convex_measure_eq_lem_1760 (B.g p)⁻¹ E)))
      (B.g p • (y ⊞₂ ϱ • G)) (y ⊞₂ ϱ • G) (S.convexMeasureDef_4 (yo B.X ⊞₂ ϱ • S.T.G j E))]
  intro X Y E hXY hE
  obtain ⟨g, hg⟩ := conj' (B.deriv_norm_eventually_lem hq hq').1 hXY.1 fun c => ((B.deriv_norm_eventually_lem hq hq').2 c).trans (hXY.2 c).symm
  obtain rfl : X = convex_measure_eq_lem_1760 g B.X := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  obtain rfl : Y = convex_measure_eq_lem_1760 g B.Y := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  have h_exp_le_hyp_114 : ConvexMeasureNs1482 s (convex_measure_eq_lem_1760 g⁻¹ E) (core_arithmetic_iff_lem_206 B.Y) := core_arithmetic_eq_lem_12090 g (core_arithmetic_iff_lem_206 B.Y) ▸ hE.convex_measure_eq_lem_1760 (hY.convex_measure_eq_lem_1760 g) g⁻¹
  have shift : (mvpolyPolyDef_12 (convex_measure_eq_lem_1760 g B.X) fun ω => (p : ℕ) * core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 g B.Y) ω) = convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 (B.g p) B.X) := by
    rw [B.mvpolyPolyDef_502]
    rfl
  have := box _ h_exp_le_hyp_114
  rwa [← dist_smul g, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, smul_comm, eqv _ _ hX, eqv _ _ (hX.convex_measure_eq_lem_1760 _), (S.T.convex_measure_le_lem_3974 j hj).eqv _ _ h_exp_le_hyp_114.1,
    convex_measure_eq_lem_930, ← shift] at this
include h₀
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_240
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (j : ℕ), j < n → ∀ (B : convexMeasureDef_764 s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs2 d 𝒮 B G ε' D' → Arithmetic2.ConvexMeasureBoxNs.MatrixLinearStateNs d 𝒮 B y R D ε → Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1152 B y G ς e →
    ConvexMeasureNs2124 (ε + ε' + ς) fun p => ∃ yo, PolynomialRingsNs1658 (𝒮 p).T j (ε * s.lam) yo ∧
      ConvexMeasureNs2114 (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.matrix_linear_le_lem_4 n C₀ (ex n j)) yo ∧
      dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328,
    Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_40 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.core_arithmetic_eq_lem_264 hG.lift).core_arithmetic_eq_lem_264 move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, sum_ne_zero_of_abs_lem⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.val_fld_2586 (convex_measure_le_lem_2222 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.convex_measure_le_lem_2288 (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_of_prime_zmod_lem_42 (𝒮 p) (s.convex_measure_le_lem_1610 n C₀ _) (s.convex_measure_le_lem_1610 n C₀ _) B hj.le sh.eqv sum_ne_zero_of_abs_lem lift move).mono
    (by linarith), sum_ne_zero_of_abs_lem⟩
include hA
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.iterate (b : ℕ) (hb : 0 < b)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_2918 : 9 * b + 18 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) : ∃ a : ℕ, a = 12 * b + 21 ∧ (∀ c : ℕ, 2 * c + 900 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (j : ℕ),
    j < n → ∀ (B : convexMeasureDef_764 s n C₀ j) (G : A.M.F), Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs2 d 𝒮 B G ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a) (s.lam ^ c) →
    ∃ y, Arithmetic2.ConvexMeasureBoxNs.MatrixLinearStateNs d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b) ∧ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1152 B y G ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b) (3 * ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b * s.lam) + 1))) := by
  obtain ⟨a₁, h_step_hyp_24334, matrix_linear_le_lem_796⟩ := Arithmetic2.ConvexMeasureBoxNs.mvpoly_poly_eq_lem (n := n) hA h₀ (b + (2 * b + 3)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨a₂, h_step_hyp_6592, core_arithmetic_exists_lem_630⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_118 (n := n) hA h₀ (b + (2 * b + 3)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨a₁ + a₂, by omega, fun c h_le_hyp_4588 => ?_⟩
  obtain ⟨C₁, h_step_hyp_3382, matrix_linear_le_lem_796⟩ := matrix_linear_le_lem_796 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨C₂, h_step_hyp_62580, core_arithmetic_exists_lem_630⟩ := core_arithmetic_exists_lem_630 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328,
    matrix_linear_le_lem_796,
    core_arithmetic_exists_lem_630,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 1 (2 * b + 3) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 (C₁ + C₂ + 2) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))]
    with s hs matrix_linear_le_lem_796 core_arithmetic_exists_lem_630 val_fld_4140 matrix_eq_zero_lem_168 𝒮 j hj B G hG
  clear h_le_hyp_2918 h_le_hyp_4588 h_step_hyp_24334 h_step_hyp_6592 h_step_hyp_3382 h_step_hyp_62580
  set ε := (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (b + (2 * b + 3)) with hε
  have hl := hs.tendsto_eventually_lem_46
  have ht := hs.t
  have hε0 : 0 < ε := hs.convex_measure_lt_lem_126 _
  set M := ⌊2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ (2 * b + 2)⌋₊ + 1 with hM
  have deriv_coeff_nat_deg_le_lem_6 : 1 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have h_step_hyp_28094 : 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have prop_fld_500 : (M : ℝ) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) (2 * b + 2)]
    push_cast
    nlinarith
  have polynomial_rings_prop_of_finrank_lem : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) prop_fld_500
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.convex_measure_le_lem_1402 _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) ≤ s.lam * (4 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.convex_measure_le_lem_766 (show 2 < 3 by omega), hs.convex_measure_le_lem_26 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.convex_measure_le_lem_3190 (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b ^ 2 = (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (2 * b) := by rw [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504, Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504, ← pow_mul, mul_comm]
  refine (convex_measure_exists_lem_452 (M := M) (N := fun y => norm_integral_eq_of_measurable_lem y ^ 2) (N₀ := ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * s.lam) ^ 2)
    (κ := (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => Arithmetic2.ConvexMeasureBoxNs.MatrixLinearStateNs d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s))) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (CoreArithmeticNs3170 := fun y => Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1152 B y G ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b) (3 * ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b * s.lam) + 1))
    (by have := hs.convex_measure_lt_lem_126 (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, Arithmetic2.ConvexMeasureBoxNs.core_arithmetic_prop_lem_3122 hs hy (polynomial_rings_prop_of_finrank_lem i hi).1 (polynomial_rings_prop_of_finrank_lem i hi).2.1 (polynomial_rings_prop_of_finrank_lem i hi).2.2, move⟩
  · have h₁ : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ (2 * b + 2) * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (2 * b) = (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := by
      have := hs.convex_measure_le_lem_1402 (2 * b) 0
      rw [zero_add, Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504, Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504, pow_zero] at this
      rw [pow_add, mul_right_comm, Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right h_step_hyp_28094 (half_pos (mul_pos (hs.convex_measure_lt_lem_126 (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, h_step_hyp_16176⟩ := matrix_linear_le_lem_796 𝒮 j hj B G (Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1676 hG (hs.convex_measure_le_lem_3740 (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h_step_hyp_16176 2⟩
  · intro i hi y hy h_step_hyp_16176
    obtain ⟨hR, hD, he⟩ := polynomial_rings_prop_of_finrank_lem i hi
    have h_le_hyp_14472 : norm_integral_eq_of_measurable_lem y ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * s.lam := (abs_le_of_sq_le_sq' h_step_hyp_16176 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', h_eq_hyp_5032, move⟩ := core_arithmetic_exists_lem_630 𝒮 j hj B G y _ _ _ (Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1676 hG (hs.convex_measure_le_lem_3740 (by omega))) hy hR
      (by linarith) (by linarith [hs.convex_measure_le_lem_4186 hb]) (by nlinarith)
    rcases le_or_gt Ψ (((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b * s.lam) ^ 2) with small | abs_le_lem_2164
    · have : √Ψ ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.convex_measure_lt_lem_126 b) hl).le, small⟩
      exact .inl (ConvexMeasureNs2124.mono move (hs.convex_measure_le_lem_3740 (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', Arithmetic2.ConvexMeasureBoxNs.core_arithmetic_prop_lem_3122 hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at abs_le_lem_2164
      linarith [mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_2836 (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.IsCoreArithmeticEqPred2 {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_2918 : 9 * a' + 27 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) :
    ∃ a : ℕ, a = 13 * a' + 34 ∧ (∀ c : ℕ, 2 * c + 900 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1472 d n C₀ j a c → Arithmetic2.ConvexMeasureBoxNs.CoreArithmeticNs6 d n C₀ j a' C')) := by
  obtain ⟨a, h_step_hyp_24334, core_arithmetic_le_of_exp_norm_lem⟩ := Arithmetic2.ConvexMeasureBoxNs.iterate (n := n) hA h₀ (a' + 1) a'.succ_pos (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨a + (a' + 1), by omega, fun c h_le_hyp_4588 => ?_⟩
  obtain ⟨C', h_step_hyp_6592, core_arithmetic_le_of_exp_norm_lem⟩ := core_arithmetic_le_of_exp_norm_lem c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_262 (n := n) h₀ h,
    core_arithmetic_le_of_exp_norm_lem,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_240 (d := d) (n := n) h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_138 (a' + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))]
    with s hs h_step_hyp_36890 core_arithmetic_le_of_exp_norm_lem hper one 𝒮
  clear h_le_hyp_2918 h_le_hyp_4588 h_step_hyp_24334 h_step_hyp_6592
  obtain ⟨B, G, hG⟩ := h_step_hyp_36890 𝒮
  obtain ⟨y, hy, move⟩ := core_arithmetic_le_of_exp_norm_lem 𝒮 j hj B G (Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1676 hG (hs.convex_measure_le_lem_3740 (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_452 a') hs.tendsto_eventually_lem_46.le
  refine ⟨B.val_fld_4726, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1676 hG (hs.convex_measure_le_lem_3740 (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.convex_measure_le_lem_452 a', hs.convex_measure_lt_lem_126 (a' + 1)]) fun p ⟨yo, sh, hp, sum_ne_zero_of_abs_lem⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), sum_ne_zero_of_abs_lem.trans (by linarith)⟩⟩
end PlacedTensorLiouville.MatrixLinearNs370.Chain2
