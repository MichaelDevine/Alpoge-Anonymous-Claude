import Proofs.MatrixLinear.MatrixLinearNs2118MvpolyPolyCoeff
import Proofs.MatrixLinear.MatrixLinearNs852MvpolyPolySum
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 MatrixLinearNs2372.CurveReduction MvPolynomial
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 norm_integral_eq_of_measurable_lem CoreArithmeticNs4008 deriv_eq_zero_lem Int CoreArithmeticNs146 CoreArithmeticNs86 CombinatoricsGraphNs186)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 matrixMatrixDef_4 IsDiffAbsExistsPred)
open W.MatrixLinearNs852 (matrix_linear_eq_lem_8390)

theorem matrix_linear_prop_of_submodule_lem_26 {O 𝓕 V : Type} [CommRing O] [IsDomain O] [Algebra ℂ O] [CommRing 𝓕] [Algebra ℂ 𝓕] [AddCommGroup V] [Module ℂ V]
    {E : ℕ → Submodule ℂ O} (o : 1 ∈ E 0) (mul : ∀ {a b x y}, x ∈ E a → y ∈ E b → x * y ∈ E (a + b)) (ρ : O →ₐ[ℂ] 𝓕) (Φ : V →ₗ[ℂ] 𝓕)
    {k Q : ℕ} [Module.Finite ℂ (E k)] (core_arithmetic_eq_lem_9302 : ∀ j ≤ 3 * Q + k, ∀ g ∈ E j, ρ g = 0 → g = 0) {S : Set V}
    (convexMeasureDef_662 : ∀ x ∈ Submodule.span ℂ S, ∃ u ∈ E k, ∃ w ≤ Q, ∃ v ∈ E w, v ≠ 0 ∧ ρ v * (ρ u - Φ x) = 0)
    (mvpoly_poly_ideal_mem_lem_34 : ∀ u ∈ E k, ∃ x ∈ Submodule.span ℂ S, Φ x = ρ u) : ∃ b : Module.Basis (Fin (Module.finrank ℂ (E k))) ℂ (E k),
      ∃ w ≤ Module.finrank ℂ (E k) * Q, ∃ v ∈ E w, v ≠ 0 ∧ ∀ i, ∃ x ∈ S, ρ v * (ρ (b i) - Φ x) = 0 := by
  let G := fun x (u : E k) => ∃ w ≤ Q, ∃ v ∈ E w, v ≠ 0 ∧ ρ v * (ρ u - Φ x) = 0
  have a : ∀ x ∈ Submodule.span ℂ S, ∃ u ∈ Submodule.span ℂ {u | ∃ x ∈ S, G x u}, G x u := fun x h => by
    induction h using Submodule.span_induction with
    | mem x m =>
      obtain ⟨u, p, q⟩ := convexMeasureDef_662 x (Submodule.subset_span m)
      exact ⟨⟨u, p⟩, Submodule.subset_span ⟨x, m, q⟩, q⟩
    | zero => exact ⟨0, zero_mem _, 0, Q.zero_le, 1, o, one_ne_zero, by simp⟩
    | smul c x _ p =>
      obtain ⟨u, p, w, l, v, m, n, e⟩ := p
      exact ⟨c • u, Submodule.smul_mem _ _ p, w, l, v, m, n, by
        rw [SetLike.val_smul, map_smul, map_smul, ← smul_sub, mul_smul_comm, e, smul_zero]⟩
    | add x y s t p q =>
      obtain ⟨⟨u, p, w, l, v, m, n, e⟩, u', p', w', l', v', m', n', e'⟩ := p, q
      obtain ⟨u₃, p₃, w₃, l₃, v₃, m₃, n₃, e₃⟩ := convexMeasureDef_662 _ (add_mem s t)
      obtain rfl := sub_eq_zero.1 ((mul_eq_zero.1 (core_arithmetic_eq_lem_9302 _ (by omega) _ (mul (mul (mul m m') m₃) (sub_mem p₃ (u + u').2)) (by
        simp only [map_mul, map_sub, map_add, AddMemClass.coe_add] at e₃ ⊢
        linear_combination ρ v * ρ v' * e₃ - ρ v' * ρ v₃ * e - ρ v * ρ v₃ * e'))).resolve_left (mul_ne_zero (mul_ne_zero n n') n₃))
      exact ⟨u + u', add_mem p p', w₃, l₃, v₃, m₃, n₃, e₃⟩
  have t : ⊤ ≤ Submodule.span ℂ {u | ∃ x ∈ S, G x u} := fun u _ => by
    obtain ⟨x, m, e⟩ := mvpoly_poly_ideal_mem_lem_34 u u.2
    obtain ⟨u', p, w, l, v, q, n, e'⟩ := a x m
    rwa [← show u' = u from Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 (core_arithmetic_eq_lem_9302 _ (by omega) _ (mul q (sub_mem u'.2 u.2)) (by
      rwa [map_mul, map_sub, ← e]))).resolve_left n))]
  let b := (Module.Basis.ofSpan t).reindex ((Module.Basis.ofSpan t).indexEquiv (Module.finBasis ℂ (E k)))
  choose x x1 w l v m n e using fun i => Module.Basis.ofSpan_subset t ⟨_, (Module.Basis.reindex_apply _ _ i).symm.trans (rfl : _ = b i)⟩
  refine ⟨b, ∑ i, w i, (Finset.sum_le_card_nsmul _ _ Q fun i _ => l i).trans_eq (by simp), ∏ i, v i, ?_,
    Finset.prod_ne_zero_iff.2 fun i _ => n i, fun i => ⟨x i, x1 i, ?_⟩⟩
  · exact Finset.cons_induction (motive := fun s => ∏ i ∈ s, v i ∈ E (∑ i ∈ s, w i)) o
      (fun i s _ h => by rw [Finset.prod_cons, Finset.sum_cons]; exact mul (m i) h) _
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_assoc, e, mul_zero]
theorem sum_prop_of_exp_card_lem {ι : Type} [Fintype ι] {B : ℝ} {f : ι → ℂ} (h : ∀ i, CombinatoricsGraphNs186 B (f i)) : CombinatoricsGraphNs186 (Fintype.card ι + B) (∑ i, f i) := by
  simpa using PureShimura.W.MatrixLinearNs852.matrix_linear_prop_of_mvpoly_poly_lem_16 Finset.univ 1 f (fun i _ => h i) (B' := Fintype.card ι) (by
    simpa using (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
theorem matrix_linear_eq_lem_10642 {B : ℝ} {x y : ℂ} (a : CombinatoricsGraphNs186 B x) (b : CombinatoricsGraphNs186 B y) : CombinatoricsGraphNs186 (2 + B) (x - y) := by
  simpa [sub_eq_add_neg] using sum_prop_of_exp_card_lem (f := ![x, -y]) fun i => by
    fin_cases i; exacts [a, by simpa using PureShimura.W.MatrixLinearNs852.TensorLiouvilleStruct26 b 1]
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {γ : matrixLinearDef_768 D.n} {l : CoreArithmeticNs1920 D.n ℚ} {k : ℕ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_linear_eq_lem_1922 (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : TensorLiouvilleNs16 D (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹) f) : TensorLiouvilleNs16 D l fun y => f (arithmeticAction γ y) := by
  obtain ⟨a, C, j, b⟩ := m
  obtain ⟨K, K0, q⟩ := (LinearMap.toContinuousLinearMap (γ.1.map (Int.cast : ℤ → ℝ)).mulVecLin).bound
  refine ⟨(polynomial_rings_iff_lem_422 c).2 ((((polynomial_rings_iff_lem_422 c).1 a).comp (c.artin_galois_prop_lem_1672 γ (polynomial_rings_eq_lem_90 h)).differentiableOn fun v x =>
    (c.bij.2 _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 h) (c.bij.1 v x).1)).1).congr fun v x =>
      congrArg f (c.bij.2 _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 h) (c.bij.1 v x).1)).2.1.symm), |C| * (1 + K) ^ j, j, fun y x => (b _ (core_arithmetic_mem_lem_44 h x)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by
    nlinarith [norm_nonneg y, show ‖arithmeticAction γ y‖ ≤ K * ‖y‖ from q y]) j) (by positivity) (abs_nonneg C)
theorem matrix_linear_mem_lem_2248 {m : ℕ} {φ : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ} (h : ∀ j, CoreArithmeticStepNs2 D Γ l k (φ · j)) (x : Fin m → ℂ) : CoreArithmeticStepNs2 D Γ l k fun y => x ⬝ᵥ φ y :=
  ⟨Finset.sum_fn Finset.univ (fun j => x j • fun y => φ y j) ▸ Finset.sum_induction _ (TensorLiouvilleNs16 D l) (fun _ _ => matrix_linear_prop_lem_1496) matrix_linear_eq_lem_3286
    fun j _ => matrix_linear_prop_lem_1760 (h j).1 _, fun γ g e y a => by
      beta_reduce
      rw [show φ (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k • φ y from funext fun j => (h j).2 γ g e y a, dotProduct_smul]; rfl⟩
theorem core_arithmetic_eq_lem_25450 (cn : IsDiffAbsExistsPred) (δ : matrixLinearDef_768 D.n) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : y ∈ D.X) :
    D.detDef_26 (IsAbsPropPred2 D (δ * γ)) y = D.detDef_26 (IsAbsPropPred2 D δ) (arithmeticAction γ y) * D.detDef_26 (IsAbsPropPred2 D γ) y := by rw [matrix_eq_lem_372, (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 h) m).2.1]

theorem artin_galois_eq_lem_6500 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (IsNormAbsLtPred : IsAbsExistsPred366) (matrixDetMatrixDef_20 : IsCardExistsPred108) (core_arithmetic_eq_lem_9302 : IsExpNormExistsPred6) (convexMeasureDef_662 : IsMeasurableAbsEqZeroPred) : IsArtinGaloisExistsPred38 := fun η val_fld_3528 D₀ y₀ t₀ C n => by
  classical
  obtain ⟨⟨c₀, _, -, h0⟩, c₂, h2⟩ := IsNormAbsLtPred D₀ y₀ t₀ C n, matrixDetMatrixDef_20 D₀ C.matrix_linear_eq_lem_14106.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, c₁, _, -, h1⟩ := core_arithmetic_eq_lem_9302 D₀ y₀ t₀ C n, convexMeasureDef_662 η val_fld_3528 D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : PolynomialRingsNs1260 fun W => (W + 3 * W ^ c₁) ^ c₃ + W ^ c₂ * W * W ^ n * W ^ c₁ := by pb
  obtain ⟨a₂, p2⟩ : PolynomialRingsNs1260 fun W => 2 * (2 * W) ^ c₀ * W := by pb
  obtain ⟨a₃, core_arithmetic_ne_zero_lem_70⟩ : PolynomialRingsNs1260 fun W => W ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W) := by pb
  beta_reduce at p1 p2 core_arithmetic_ne_zero_lem_70
  refine ⟨a₁ + c₁ + a₃ + 1, (), trivial, fun D ι X t s hn b E Γ Y B k β F L hB h_ne_zero_hyp_1158 hF => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have CoreArithmeticNs2740 : 2 ≤ S := by omega
  have q0 : ∀ c ≤ a₁ + c₁ + a₃ + 1, S ^ c ≤ B := fun c v => (Nat.pow_le_pow_right (by omega) v).trans hB
  have MatrixLinearNs1958 : S ≤ B := by simpa using q0 1 (by omega)
  have witt_subspace_eq_lem_336 := (p1 S CoreArithmeticNs2740).trans (Nat.pow_le_pow_right (by omega) (show a₁ ≤ a₁ + c₁ + a₃ + 1 by omega))
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  haveI := matrix_linear_prop_of_mvpoly_poly_lem_2 (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 D)
  obtain ⟨𝓛, l1, o⟩ := h0 D ι X t s hn b E Γ Y B L
  generalize hT : B ^ (a₁ + c₁ + a₃ + 1) = T at hF
  have T1 : B ^ c₁ ≤ T := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have MatrixLinearNs352 : B ≤ T := hT ▸ Nat.le_self_pow (by omega) B
  choose m φ m1 log_sum_prod_exists_lem using fun i l => show ∃ (m : ℕ) (φ : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ), m ≤ β ∧ (SchemesCurvesNs922 D B (t i) l → _) from
    (em (SchemesCurvesNs922 D B (t i) l)).elim (fun h => (hF.2 i l h).imp fun _ a => a.imp fun _ a => ⟨a.1, fun _ => a.2⟩)
      fun h => ⟨0, 0, by simpa using h_ne_zero_hyp_1158, fun a => (h a).elim⟩
  let R := fun l => Classical.epsilon fun l' => l' ∈ 𝓛 ∧ ∃ γ ∈ Γ, matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹ = l'
  have val_lt_lem_128 : ∀ (γ δ : matrixLinearDef_768 D.n) l, matrixMatrixDef_106 γ * (matrixMatrixDef_106 δ * l * matrixMatrixDef_106 δ⁻¹) * matrixMatrixDef_106 γ⁻¹ = matrixMatrixDef_106 (γ * δ) * l * matrixMatrixDef_106 (γ * δ)⁻¹ := fun γ δ l => by
    simp only [_root_.mul_inv_rev, matrix_eq_lem_1324, mul_assoc]
  have ArtinGaloisNs1956 : ∀ l, ∀ δ ∈ Γ, R (matrixMatrixDef_106 δ * l * matrixMatrixDef_106 δ⁻¹) = R l := fun l δ d => congrArg Classical.epsilon (_root_.funext fun l' => propext (and_congr_right'
    ⟨fun ⟨γ, g, e⟩ => ⟨_, mul_mem g d, val_lt_lem_128 γ δ l ▸ e⟩, fun ⟨γ, g, e⟩ => ⟨_, mul_mem g (inv_mem d), by rwa [val_lt_lem_128, inv_mul_cancel_right]⟩⟩))
  choose! ArtinGaloisNs2232 g g1 g2 using fun i l (h : SchemesCurvesNs922 D B (t i) l) => show R l ∈ 𝓛 ∧ ∃ γ ∈ Γ, matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹ = R l from
    Classical.epsilon_spec (p := fun l' => l' ∈ 𝓛 ∧ ∃ γ ∈ Γ, matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹ = l') ((o i l h).2.1.elim fun γ a => ⟨_, a.2, γ, a.1, rfl⟩)
  have ArtinGaloisNs1226 : ∀ i l, SchemesCurvesNs922 D B (t i) l → SchemesCurvesNs922 D B (t i) (R l) := fun i l h => g2 i l h ▸ (o i l h).2.2 _ (g1 i l h)
  have ArtinGaloisNs2846 : ∀ i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), arithmeticAction (g i l) y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 (R l)) := fun i l h y x =>
    g2 i l h ▸ core_arithmetic_mem_lem_44 (L.1 (g1 i l h)) x
  let κ := Σ p : Fin 2 × 𝓛, Fin (m p.1 p.2)
  let J := fun i l y => D.detDef_26 (IsAbsPropPred2 D (g i l)⁻¹) (arithmeticAction (g i l) y) ^ k
  have ConvexMeasureNs1344 : ∀ i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ D.X, J i l y * D.detDef_26 (IsAbsPropPred2 D (g i l)) y ^ k = 1 := fun i l h y x => by
    rw [← mul_pow, ← core_arithmetic_eq_lem_25450 cn _ (L.1 (g1 i l h)) x, inv_mul_cancel, show IsAbsPropPred2 D 1 = 1 from matrix_eq_lem_1670, core_arithmetic_eq_lem_21562 cn x, one_pow]
  let a := fun i l y (q : κ) => if q.1.1 = i ∧ q.1.2 = R l then φ _ _ (arithmeticAction (g i l) y) q.2 * J i l y else 0
  have matrixDef_332 : ∀ (x : κ → ℂ) i l h y (p : 𝓛), p = R l → a i l y ⬝ᵥ x = (fun j => x ⟨(i, p), j⟩) ⬝ᵥ φ i p (arithmeticAction (g i l) y) * J i l y :=
    fun x i l (h : SchemesCurvesNs922 D B (t i) l) y p e => by
      rw [dotProduct, Fintype.sum_sigma, Finset.sum_eq_single (i, p) (fun q _ n => Finset.sum_eq_zero fun j _ => by
        simp only [a]; rw [if_neg fun z => n (Prod.ext z.1 (Subtype.ext (z.2.trans e.symm))), zero_mul]) (by simp), dotProduct,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [a]; rw [if_pos ⟨trivial, e⟩]; ring
  have matrix_linear_le_lem_2338 : ∀ i l y, SchemesCurvesNs922 D B (t i) l → coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D T y → ∃ σ : ℂ, σ ≠ 0 ∧ CombinatoricsGraphNs186 (β + β) (σ * F i l y) ∧
      ∀ q, CombinatoricsGraphNs186 (β + β) (σ * a i l y q) := fun i l y h e x => by
    obtain ⟨n, ⟨-, σ, s0, s1⟩, -⟩ := (log_sum_prod_exists_lem i _ (ArtinGaloisNs1226 i l h)).2 _ (ArtinGaloisNs2846 i l h y ⟨x.1.1, e⟩).2 (matrix_linear_eq_lem_7406 (L.1 (g1 i l h)) x)
    obtain ⟨-, τ, t0, t1⟩ := ((log_sum_prod_exists_lem i l h).2 y e x).2.2 _ (g1 i l h)
    have j := ConvexMeasureNs1344 i l h y x.1.1
    rw [g2 i l h] at t1
    refine ⟨_, mul_ne_zero (mul_ne_zero (mul_ne_zero s0 t0) n) (right_ne_zero_of_mul_eq_one j), ?_, ?_⟩
    · convert PureShimura.W.MatrixLinearNs852.mul (s1 none) (t1 1) using 1
      simp only [Option.elim, Matrix.cons_val]; ring
    rintro ⟨⟨i', l', v⟩, q⟩
    simp only [a]
    split_ifs with z
    · obtain ⟨rfl, rfl⟩ := z
      convert PureShimura.W.MatrixLinearNs852.mul (s1 (some q)) (t1 0) using 1
      simp only [Option.elim, Matrix.cons_val]
      linear_combination σ * τ * F i' (R l) (arithmeticAction (g i' l) y) * φ i' (R l) (arithmeticAction (g i' l) y) q * j
    · rw [mul_zero]; exact PureShimura.W.MatrixLinearNs852.mvpoly_poly_eq_lem_20
  choose σ s0 s1 using fun p : {p : (Fin 2 → CoreArithmeticNs1920 D.n ℚ) × IsPolynomialRingsEqPred490 D.n ℝ // (∀ i, SchemesCurvesNs922 D B (t i) (p.1 i)) ∧ IsMatrixLinearExistsPred494 D (coreArithmeticDef_224 ι y₀) t η T p.1 p.2} =>
    show ∃ σ : ℂ, σ ≠ 0 ∧ ∀ q, CombinatoricsGraphNs186 (2 + 5 * β) ((σ • (a 0 (p.1.1 0) p.1.2 - a 1 (p.1.1 1) p.1.2)) q) by
      obtain ⟨⟨l, x⟩, u, v⟩ := p
      choose σ s0 s1 s2 using fun i => matrix_linear_le_lem_2338 i (l i) x (u i) (v.2.1 i) v.1
      obtain ⟨-, τ, t0, t1⟩ := hF.1 l x u v
      have n := fun i => mul_ne_zero (s0 i) ((log_sum_prod_exists_lem i _ (u i)).2 x (v.2.1 i) v.1).1
      refine ⟨_, mul_ne_zero (mul_ne_zero (n 0) (n 1)) t0, fun q => ?_⟩
      convert matrix_linear_eq_lem_10642 (PureShimura.W.MatrixLinearNs852.mul (PureShimura.W.MatrixLinearNs852.mul (s2 0 q) (s1 1)) (t1 0)) (PureShimura.W.MatrixLinearNs852.mul (PureShimura.W.MatrixLinearNs852.mul (s2 1 q) (s1 0)) (t1 1)) using 1
      · ring
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hz := matrix_linear_eq_lem_8390 _ κ _ _ (Fintype.card κ) (by positivity) s1 ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℂ))
  obtain ⟨_, d⟩ := finrank_le_of_lin_indep_lem_2 L.1 fun j f => h2 D ι X Γ Y k j f s hn b L
  have key := fun convexMeasureDef_662 => matrix_linear_prop_of_submodule_lem_26 (E := matrixDef_724 D Γ) (fun _ _ _ _ _ => by simp) matrix_linear_mem_lem_794 (convexMeasureDef_652 D t B)
    (of fun p : MatrixLinearNs2280 D t B => a p.1.1 p.1.2.1 p.1.2.2).mulVecLin (k := k) (Q := S ^ c₁) (fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := matrix_linear_exists_lem_40 L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L ((Nat.pow_le_pow_left (by omega) _).trans
        ((Nat.le_add_right _ _).trans (witt_subspace_eq_lem_336.trans hB))) a (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2))
    convexMeasureDef_662 fun u hu => by
      obtain ⟨u, u1, rfl⟩ := matrix_linear_exists_lem_40 L.1 hu
      choose! x hx using fun (p : Fin 2 × 𝓛) h => (log_sum_prod_exists_lem p.1 p.2 h).1.2 u ⟨matrix_linear_eq_lem_9966 u1.1 _, fun γ g _ y m => matrix_linear_eq_lem_7204 u1 g m.1⟩
      have e : ∀ i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), a i l y ⬝ᵥ (fun q => x q.1 q.2) = u y := fun i l h y m => by
        rw [matrixDef_332 _ i l h y ⟨_, ArtinGaloisNs2232 i l h⟩ rfl, ← hx (i, ⟨_, ArtinGaloisNs2232 i l h⟩) (ArtinGaloisNs1226 i l h) _ (ArtinGaloisNs2846 i l h y m), matrix_linear_eq_lem_7204 u1 (g1 i l h) m.1]
        linear_combination u y * ConvexMeasureNs1344 i l h y m.1
      exact ⟨_, hz _ fun p => by rw [smul_dotProduct, sub_dotProduct, e _ _ (p.2.1 0) _ ⟨p.2.2.1.1.1, p.2.2.2.1 0⟩,
        e _ _ (p.2.1 1) _ ⟨p.2.2.1.1.1, p.2.2.2.1 1⟩, sub_self, smul_zero], funext fun p => e _ _ p.2.1 _ p.2.2⟩
  refine (key fun x hx => ?_).elim fun bs ⟨w, abelianHeightsDef_260, v, v1, v2, v3⟩ => ?_
  swap
  · obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := lin_indep_eq_lem_52 L.1 bs
    obtain ⟨v, matrix_linear_le_lem_1238, rfl⟩ := matrix_linear_exists_lem_40 L.1 v1
    refine ⟨_, z, w, v, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_1776, abelianHeightsDef_260.trans ((Nat.mul_le_mul_right _ (d.trans (Nat.mul_le_mul (by gcongr <;> omega)
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (finrank_submodule_le_lem_8.trans hn)))))).trans
        ((Nat.le_add_left _ _).trans witt_subspace_eq_lem_336)), ⟨matrix_linear_le_lem_1238, by_contra fun z => v2 (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩))⟩,
      fun l y h e x v0 => ?_⟩
    obtain ⟨τ, t0, t1, t2⟩ := matrix_linear_le_lem_2338 0 l y h e (abelian_heights_le_lem_1046 x MatrixLinearNs352)
    obtain ⟨W, hW⟩ : ∃ W, W = B + ⌊β⌋₊ + 2 := ⟨_, rfl⟩
    have mvpoly_poly_eq_lem_1986 : β ≤ W := by rw [hW]; push_cast; linarith [Nat.lt_floor_add_one β, B.cast_nonneg (α := ℝ)]
    have polynomial_rings_eq_lem_4406 : Fintype.card κ ≤ W ^ a₂ := le_trans (by
      rw [Fintype.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ W fun p _ => by rw [Fintype.card_fin]; exact mod_cast (m1 _ _).trans mvpoly_poly_eq_lem_1986).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, smul_eq_mul]
      gcongr
      exact l1.trans (Nat.pow_le_pow_left (by omega) _)) (p2 W (by omega))
    have polynomial_rings_eq_lem_3516 : Fintype.card κ + (Fintype.card κ * (2 + 5 * β + Fintype.card κ) + (β + β)) ≤ (B + β + 2) ^ (a₁ + c₁ + a₃ + 1) := by
      have h_eq_hyp_4788 : (Fintype.card κ : ℝ) ≤ W ^ a₂ := by exact mod_cast polynomial_rings_eq_lem_4406
      have polynomial_rings_exists_lem_690 : ((W : ℝ) ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W)) ≤ W ^ (a₁ + c₁ + a₃ + 1) := by
        exact mod_cast (core_arithmetic_ne_zero_lem_70 W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
      refine le_trans (by rw [← two_mul]; gcongr) (polynomial_rings_exists_lem_690.trans (pow_le_pow_left₀ W.cast_nonneg ?_ _))
      rw [hW]; push_cast; linarith [Nat.floor_le h_ne_zero_hyp_1158]
    refine ⟨fun z => ((log_sum_prod_exists_lem 0 l h).2 y e (abelian_heights_le_lem_1046 x MatrixLinearNs352)).1 (congrFun z none), τ, t0, fun o => PureShimura.W.MatrixLinearNs852.mono ?_ polynomial_rings_eq_lem_3516⟩
    rcases o with _ | i
    · exact PureShimura.W.MatrixLinearNs852.mono t1 (by rw [← add_assoc]; exact le_add_of_nonneg_left (by positivity))
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := v3 i
    have := sub_eq_zero.1 ((mul_eq_zero.1 (congrFun core_arithmetic_eq_lem_20322 ⟨(0, l, y), h, x.1.1, e⟩)).resolve_left v0)
    convert sum_prop_of_exp_card_lem fun q => PureShimura.W.MatrixLinearNs852.mul (u1.2 q) (t2 q) using 1
    change τ * z y i = _
    rw [(matrix_linear_mem_lem_616 i ⟨y, x.1.1⟩).trans this]
    exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun q _ => by simp only [of_apply]; ring)
  clear key hz s1 matrix_linear_le_lem_2338 h0 h2 h3 p1 p2 core_arithmetic_ne_zero_lem_70 witt_subspace_eq_lem_336 hF IsNormAbsLtPred matrixDetMatrixDef_20 core_arithmetic_eq_lem_9302 convexMeasureDef_662 core_arithmetic_le_lem_6338 matrix_linear_le_lem_368 l1 d hT MatrixLinearNs352 m1 hB
  refine (h1 D ι X t s hn b E Γ Y B L k (fun i l y => a i l y ⬝ᵥ x) (hS ▸ q0 _ (by omega))
    (matrix_linear_prop_lem_1260 ⟨fun i l h y m => ⟨?_, fun δ d => ?_⟩, fun l y u v => ?_⟩ T1)).elim
    fun u ⟨w, v, u1, abelianHeightsDef_260, ⟨v1, y, core_arithmetic_le_lem_1694, y2⟩, core_arithmetic_eq_lem_20322⟩ => ⟨mk u1, matrix_linear_mem_lem_710 u1, w, hS ▸ abelianHeightsDef_260, mk v1, matrix_linear_mem_lem_710 v1, fun z => y2 (congrArg (abs_mem_lem_212 ⟨y, core_arithmetic_le_lem_1694⟩) z), funext fun p =>
      mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => sub_eq_zero.2 (core_arithmetic_eq_lem_20322 _ _ p.2.1 _ p.2.2 n))⟩
  · beta_reduce
    rw [funext fun y => matrixDef_332 x i l h y ⟨_, ArtinGaloisNs2232 i l h⟩ rfl]
    obtain ⟨mvpolyPolyDef_950, C, j, core_arithmetic_eq_lem_9840⟩ := (CoreArithmeticNs3660 D).pow_mem (det_norm_ne_zero_lem cn (IsAbsPropPred2 D (g i l)⁻¹)) k
    exact matrix_linear_eq_lem_1922 c (L.1 (g1 i l h)) ((congrArg (CoreArithmeticNs3740.TensorLiouvilleNs16 D · _) (g2 i l h)).mpr (matrix_linear_prop_lem_1702 (matrix_linear_mem_lem_2248 (log_sum_prod_exists_lem i _ (ArtinGaloisNs1226 i l h)).1.1 _).1
      ⟨mvpolyPolyDef_950, C, j, fun y m => core_arithmetic_eq_lem_9840 y m.1⟩))
  · have h' := (o i l h).2.2 δ d
    have e := (matrix_linear_mem_lem_2248 (log_sum_prod_exists_lem i _ (ArtinGaloisNs1226 i l h)).1.1 fun j => x ⟨(i, ⟨_, ArtinGaloisNs2232 i l h⟩), j⟩).2 _ (mul_mem (mul_mem (g1 i _ h') d)
      (inv_mem (g1 i l h))) (by
        have := val_lt_lem_128 (g i (matrixMatrixDef_106 δ * l * matrixMatrixDef_106 δ⁻¹) * δ * (g i l)⁻¹) (g i l) l
        rw [inv_mul_cancel_right, ← val_lt_lem_128 _ δ, g2 i _ h', g2 i l h, ArtinGaloisNs1956 l δ d] at this
        generalize g i _ * δ * (g i l)⁻¹ = ε at this ⊢
        rw [← congrArg (· * matrixMatrixDef_106 ε) this, mul_assoc _ (matrixMatrixDef_106 ε⁻¹), (matrix_linear_mem_lem_2120 ε).2, mul_one]) _ (ArtinGaloisNs2846 i l h y m)
    have mvpolyPolyDef_950 := core_arithmetic_eq_lem_25450 cn (g i (matrixMatrixDef_106 δ * l * matrixMatrixDef_106 δ⁻¹) * δ * (g i l)⁻¹) (L.1 (g1 i l h)) m.1
    rw [inv_mul_cancel_right, core_arithmetic_eq_lem_25450 cn _ (L.1 d) m.1] at mvpolyPolyDef_950
    have core_arithmetic_eq_lem_9840 := congrArg (· ^ k) mvpolyPolyDef_950
    simp only [mul_pow, ← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, inv_mul_cancel_right] at core_arithmetic_eq_lem_9840 e
    beta_reduce
    rw [matrixDef_332 x i l h y ⟨_, ArtinGaloisNs2232 i l h⟩ rfl, matrixDef_332 x i _ h' _ ⟨_, ArtinGaloisNs2232 i l h⟩ (ArtinGaloisNs1956 l δ d).symm, ← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, e]
    have prop_fld_68 := ConvexMeasureNs1344 i l h y m.1
    have prop_fld_1064 := ConvexMeasureNs1344 i _ h' _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (L.1 d)) m.1)
    generalize J i l y = A, J i _ (arithmeticAction δ y) = A', _ ⬝ᵥ φ i _ (arithmeticAction (g i l) y) = G at prop_fld_68 prop_fld_1064 ⊢
    linear_combination G * (D.detDef_26 (IsAbsPropPred2 D δ) y ^ k * A * prop_fld_1064 - A * A' * core_arithmetic_eq_lem_9840 -
      D.detDef_26 (IsAbsPropPred2 D (g i (matrixMatrixDef_106 δ * l * matrixMatrixDef_106 δ⁻¹) * δ * (g i l)⁻¹)) (arithmeticAction (g i l) y) ^ k * A' * prop_fld_68)
  · have := (Submodule.span_le (p := LinearMap.ker (dotProductBilin ℂ ℂ _))).2 (fun _ h => h.1 ⟨(l, y), u, v⟩) hx
    rw [LinearMap.mem_ker, dotProductBilin_apply_apply, smul_dotProduct, sub_dotProduct] at this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (s0 _))
end PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
