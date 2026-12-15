import Proofs.CoreArithmetic.AbArtinGaloisNs2082
import Proofs.PolynomialRings.UMatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.Ab
open Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 CoreArithmeticNs4008 CoreArithmeticNs86 CombinatoricsGraphNs186)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred)
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14)

def CoreArithmeticNs3762 (g M : ℕ) : Prop := ∀ D₀ n q p b c₁, IsPolynomialRingsNeZeroPred D₀ → ContainsSpecialLinear D₀ → 0 < b → 0 < p → MatrixLinearNs2340 g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι B B → ConvexMeasureNs1758 (g := g) D 1 r τ B q → CoreArithmeticNs1748 D 1 τ p b 𝒥 → ConvexMeasureCellNs8 D Γ B → d ≤ B →
    CoreArithmeticNs82 D 1 τ (fun _ => Γ) D.X d → MatrixLinearNs70 D τ M p b 𝒥 Γ B c₁ → PolynomialRingsNs852 D τ M p b 𝒥 Γ B c 1 k
def IsArtinGaloisEqPred1364 (g M : ℕ) : Prop := ∀ q p b c₁, 0 < b → MatrixLinearNs2340 g M b → IsSubmodulePropPred4 fun c D B _ t => ∀ r τ 𝒥 Γ k,
  ConvexMeasureNs1758 (g := g) D 1 r τ B q → CoreArithmeticNs1748 D 1 τ p b 𝒥 → ConvexMeasureCellNs8 D Γ B → MatrixLinearNs70 D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, SchemesCurvesNs922 D B' (t i) l → PolynomialRingsNs852 D τ M p b 𝒥 Γ (B + B') c₁ l k) → PolynomialRingsNs852 D τ M p b 𝒥 Γ B c 1 k
def IsMatrixExistsPred120 (n g N : ℕ) : Prop := ∀ (D : PolynomialRingsNs280) l r τ B q (p b : ℕ) 𝒥, D.n ≤ n → IsPolynomialRingsNeZeroPred D → ConvexMeasureNs1758 (g := g) D l r τ B q →
  (∃ H φ z, MatrixStruct80 D l H φ z) → ArtinGaloisNs2082 b p D l τ 𝒥 → CoreArithmeticNs1748 D l τ (N * p) (N * b) (𝒥 ^ N)
variable {D₀ : PolynomialRingsNs280} {y₀ : IsPolynomialRingsEqPred490 D₀.n ℝ} {t₀ : Fin 2 → CoreArithmeticNs1920 D₀.n ℚ} (W : CombinatoricsGraphNs618 D₀ t₀)
def IsMatrixExistsPred86 {g : ℕ} {D : PolynomialRingsNs280} (i : Fin 2) (α : Matrix (Fin D.n) (Fin D₀.n) ℚ) (l : CoreArithmeticNs1920 D.n ℚ) (τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g) (X c : ℕ) : Prop :=
  ∀ H φ ι' s B' j l', MatrixStruct80 D l H φ (coreArithmeticDef_224 α (W.c i)) → IsMatrixMatrixExistsPred24 1 φ → φ * ι' = α * W.φ i → IsMatrixPrimeNormExistsPred4 (W.H i) H ι' B' B' → WittSubspaceNs304 H ι' (W.s i) s →
    SchemesCurvesNs922 H B' (s j) l' → ∃ d ≤ (X + B' + 2) ^ c, CoreArithmeticNs82 D l τ D.core_arithmetic_eq_of_matrix_lem_476 ((fun x => coreArithmeticDef_224 φ x + coreArithmeticDef_224 α (W.c i)) '' SchemesCurvesNs450 H (artin_galois_iff_lem_86 l')) d

variable (matrix_linear_eq_lem_7214 : IsMatrixLinearExistsPred356) (matrix_linear_mem_of_tendsto_lem_2 : IsNormIffPred2) (matrix_linear_eq_lem_5338 : IsMatrixLinearSubsetPred) (C : CutOutInWeight D₀ y₀ t₀) (n : ℕ)
include matrix_linear_eq_lem_7214 matrix_linear_mem_of_tendsto_lem_2 matrix_linear_eq_lem_5338 C
theorem mvpoly_poly_eq_lem (i : Fin 2) : ∃ π > 0, ∀ g M N q a b c, CoreArithmeticNs3762 g M → IsArtinGaloisEqPred1364 g M → IsMatrixExistsPred120 n g N → 0 < N → 0 < a → 0 < b → MatrixLinearNs2340 g M (N * b) → ∃ e,
    ∀ D ι X (t : Fin 2 → _) α l r τ 𝒥 M' k, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → MatrixLinearNs974 D X α → l * α = α * t i → 0 < M' →
      M' ≤ X → ConvexMeasureSitesNs2 (g := g) M N b c (π * a) q D l r τ 𝒥 (D.core_arithmetic_eq_of_matrix_lem_476 M') X → IsMatrixExistsPred86 W i (α * ι) l τ X c →
        PolynomialRingsNs852 D τ M (N * (π * a)) (N * b) (𝒥 ^ N) (D.core_arithmetic_eq_of_matrix_lem_476 M') X e l k := by
  obtain ⟨u₀, C', u₁⟩ := W.ok i
  obtain ⟨q₁, p₁, p₁', matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, d1⟩ := ideal_prime_eq_zero_lem matrix_linear_eq_lem_7214 matrix_linear_mem_of_tendsto_lem_2 matrix_linear_eq_lem_5338 C.matrix_linear_eq_lem_14106.1 (C.inv i).1 (C.inv i).2.1 u₀ n
  choose H₀ φ₀ z₀ u₁ using u₁
  choose q₂ p₂ p₂' core_arithmetic_le_lem_1400 core_arithmetic_le_lem_2942 d2 using fun j => ideal_prime_eq_zero_lem matrix_linear_eq_lem_7214 matrix_linear_mem_of_tendsto_lem_2 matrix_linear_eq_lem_5338 C'.matrix_linear_eq_lem_14106.1 (C'.inv j).1 (C'.inv j).2.1 (u₁ j) n
  have pp := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => core_arithmetic_le_lem_1400 j
  refine ⟨p₁ * ∏ j, p₂ j, mul_pos matrix_linear_le_lem_2040 pp, fun g M N q a b c finrankDef_12 sum_eq_lem_2258 core_arithmetic_eq_lem_17194 MatrixLinearNs996 a0 matrix_linear_eq_lem_4104 coreArithmeticDef_2492 => ?_⟩
  choose a₂ matrix_linear_eq_lem_13958 using fun j => (((Finset.dvd_prod_of_mem p₂ (Finset.mem_univ j)).mul_right a).mul_left p₁')
  have a1 : ∀ j, 0 < a₂ j := fun j => Nat.pos_of_mul_pos_left (matrix_linear_eq_lem_13958 j ▸ mul_pos polynomial_rings_le_lem_1078 (mul_pos pp a0))
  obtain ⟨e₁, d1⟩ := d1 g q c
  choose e₂ d2 using fun j => d2 j g (q * q₁) e₁
  choose m finrankDef_12 using fun j => finrankDef_12 (H₀ j) n (q * q₁ * q₂ j) (N * (p₂' j * a₂ j)) (N * b) (e₂ j) (u₁ j).hom.1 (matrix_linear_mem_of_mvpoly_poly_lem_134 C'.matrix_linear_eq_lem_14106.1 C'.matrix_linear_eq_lem_14106.2.1 (u₁ j))
    (mul_pos MatrixLinearNs996 matrix_linear_eq_lem_4104) (mul_pos MatrixLinearNs996 (mul_pos (core_arithmetic_le_lem_2942 j) (a1 j))) coreArithmeticDef_2492
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := matrix_linear_le_lem_226 (.X + (2 * .X + 2) ^ c * .X)
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] at core_arithmetic_eq_lem_15176
  obtain ⟨e₃, _, -, sum_eq_lem_2258⟩ := sum_eq_lem_2258 (q * q₁) (N * (p₁' * ((∏ j, p₂ j) * a))) (N * b) (e₁ + ∑ j, (v + 2) * ((e₂ j + 2) * m j)) (mul_pos MatrixLinearNs996 matrix_linear_eq_lem_4104)
    coreArithmeticDef_2492 _ _ _ C' n
  refine ⟨(e₁ + 2) * e₃, fun D ι X t α l r τ 𝒥 M' k s deriv_norm_integral_le_lem_2 complexAnalyticDef_134 ex ia la M0 MX o polynomial_rings_eq_lem_2330 => ?_⟩
  rw [mul_assoc p₁] at o ⊢
  obtain ⟨H, φ, ι', r', h_step_hyp_55064, Γ', u, f1, f2, hn, x1, h_eq_hyp_7434, -, o', g1, up⟩ :=
    d1 M N b _ D ι X _ α l l r τ 𝒥 _ s deriv_norm_integral_le_lem_2 complexAnalyticDef_134 (fun _ => ex i) ia la (.inl rfl) o
  generalize (X + 2) ^ e₁ = Y at *
  obtain ⟨t', ex'⟩ := matrix_linear_exists_lem_460 _ H ι' _ _ (W.s i) C'.matrix_linear_eq_lem_14106.1 u.hom.1 h_eq_hyp_7434 fun j => (C'.inv j).2.2.1
  refine up k e₃ (sum_eq_lem_2258 H ι' Y t' u.hom.1 hn h_eq_hyp_7434 ex' r' _ _ Γ' k o'.IsNormLePred22 (core_arithmetic_eq_lem_17194 H 1 r' _ _ _ _ _ _ hn u.hom.1 o'.IsNormLePred22 ⟨_, _, _, finrank_det_le_of_submodule_matrix_lem u.hom.1⟩ o'.norm_sum_eq_lem_28)
    o'.lv (o'.mono le_rfl (Nat.le_add_right _ _)).matrixLinearDef_1116 fun j B l' mvpoly_poly_le_of_submodule_lem => ?_)
  obtain ⟨d, dl, d0, polynomial_rings_eq_lem_2330⟩ := polynomial_rings_eq_lem_2330 H φ ι' t' (Y + B) j l' u f1 f2 (det_lt_lem_14 h_eq_hyp_7434 (by omega)) ex' (matrix_linear_le_lem_2302 mvpoly_poly_le_of_submodule_lem (by omega))
  have h1 := core_arithmetic_eq_lem_15176 (Y + B)
  have h2 : d * M' ≤ (2 * (Y + B) + 2) ^ c * (Y + B) := Nat.mul_le_mul (dl.trans (Nat.pow_le_pow_left (by omega) _)) (by omega)
  obtain ⟨α', h_step_hyp_21470, la'⟩ := matrix_linear_le_lem_2302 mvpoly_poly_le_of_submodule_lem (show B ≤ (Y + B + 2) ^ v by omega)
  rw [matrix_linear_eq_lem_13958 j] at o' ⊢
  obtain ⟨G, χ, ι₂, r₂, h_step_hyp_51796, Γ₂, w, -, -, mvpolyPolySuppDef_90, core_arithmetic_le_lem_5742, h_step_hyp_10628, absDef_184, o₂, g2, h_step_hyp_8922⟩ := d2 j M N b _ H ι' _ _ α' l' 1 r' _ h_step_hyp_55064 Γ' u.hom.1 hn
    (det_lt_lem_14 h_eq_hyp_7434 (by omega)) (fun _ => ex' j) h_step_hyp_21470 la' (.inr rfl) (o'.mono (by omega) le_rfl)
  refine core_arithmetic_prop_lem_2146 (h_step_hyp_8922 k _ (finrankDef_12 j G ι₂ r₂ _ _ _ Γ₂ (d * M') k w.hom.1 mvpolyPolySuppDef_90 h_step_hyp_10628 o₂.IsNormLePred22 (core_arithmetic_eq_lem_17194 G 1 r₂ _ _ _ _ _ _ mvpolyPolySuppDef_90 w.hom.1 o₂.IsNormLePred22
    ⟨_, _, _, finrank_det_le_of_submodule_matrix_lem w.hom.1⟩ o₂.norm_sum_eq_lem_28) o₂.lv (by omega) ⟨mul_pos d0 M0, fun K K0 PolynomialRingsNs1298 x hx x' hx' δ cg e => ?_⟩ o₂.matrixLinearDef_1116)) le_rfl
      ((Finset.single_le_sum (f := fun j => (v + 2) * ((e₂ j + 2) * m j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _))
  have fx := fun x hx => w.IsAbsExistsPred156.le ⟨x, hx, rfl⟩
  obtain ⟨γ, m1, c1, a1, a2, a3⟩ := polynomial_rings_eq_lem_2330 (M' * K) (mul_pos M0 K0) (PolynomialRingsNs1298.mul_left _) _ ⟨_, fx x hx, rfl⟩ _ ⟨_, fx x' hx', rfl⟩ δ
    (mul_assoc d M' K ▸ cg) e
  obtain ⟨γ', log_sum_prod_exists_lem, mvpoly_poly_eq_lem_1986⟩ := g1 γ (core_arithmetic_le_lem_6248 (dvd_mul_right _ _) m1) c1
  have inj : ∀ {D H : PolynomialRingsNs280} {l φ z}, MatrixStruct80 D l H φ z → Function.Injective fun x => coreArithmeticDef_224 φ x + z := fun u =>
    let ⟨_, k⟩ := artin_galois_le_lem_3720 u; Function.LeftInverse.injective (g := fun x => coreArithmeticDef_224 _ x + _) k
  obtain ⟨γ₂, abelian_heights_eq_lem_2914, polynomial_rings_eq_lem_4406⟩ := g2 γ' log_sum_prod_exists_lem (polynomialRingsDef_124 u.hom.1 absDef_184.1 absDef_184.2 (o'.lv.1 log_sum_prod_exists_lem) ((inj u).image_injective (by
    rw [← a1, Set.image_image, Set.image_image]; simp only [mvpoly_poly_eq_lem_1986])) (fx x hx))
  refine ⟨γ₂, abelian_heights_eq_lem_2914, by rw [mul_one, one_mul], (polynomial_rings_eq_lem_90 (o₂.lv.1 abelian_heights_eq_lem_2914)).2, inj w (inj u ?_), fun y hy => ?_⟩
  · exact (congrArg (coreArithmeticDef_224 φ · + _) (polynomial_rings_eq_lem_4406 x)).trans ((mvpoly_poly_eq_lem_1986 _).trans a2)
  · exact (congrArg τ ((congrArg (coreArithmeticDef_224 φ · + _) (polynomial_rings_eq_lem_4406 y)).trans (mvpoly_poly_eq_lem_1986 _))).trans (a3 _ (u.IsAbsExistsPred156.le ⟨_, (fx y hy.1).1, rfl⟩))

theorem gen (cn : IsDiffAbsExistsPred) (mu : IsArtinGaloisIffPred26) (sum_eq_lem_2258 : IsCoprimeMemPred4) (abs_eq_lem_212 : IsAnalyticEqPred) (core_arithmetic_eq_lem_20566 : IsDetNormExistsPred2) (core_arithmetic_eq_lem_20200 : IsMatrixLinearExistsPred276) (matrix_linear_eq_lem_6678 : IsDetAbsExistsPred2) (finrankDef_12 : U.IsMatrixLinearExistsPred270) (inr : IsMatrixLinearLtPred50)
    (c g : ℕ) (q : ℚ) : ∃ w > 0, ∃ e : ℕ, ∀ η D ι X t B (α : Fin 2 → CoreArithmeticNs1920 D.n ℚ → CoreArithmeticNs1920 D.n ℚ) (r : Fin 2 → CoreArithmeticNs1920 D.n ℚ → Fin D.n → AbelianHeightsNs14 g ℚ)
      (τ : Fin 2 → CoreArithmeticNs1920 D.n ℚ → IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g) M k T, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → 0 < M → 3 ∣ M →
      (∀ l T x, (∀ i, SchemesCurvesNs922 D B (t i) (l i)) → IsMatrixLinearExistsPred494 D (coreArithmeticDef_224 ι y₀) t η T l x → ∃ φ, MatrixLinearNs1120 ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) →
      (∀ i l, SchemesCurvesNs922 D B (t i) l → MatrixLinearNs974 D B (α i l) ∧ l * α i l = α i l * t i ∧ ConvexMeasureNs1758 D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧
        (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ T y, coreArithmeticDef_224 l y = y → MatrixLinearReductionNs D T y → ∃ φ, MatrixLinearNs1120 ((X + B + T + 2) ^ c) (τ i l y)
          (τ i (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹) (arithmeticAction γ y)) φ) ∧ IsMatrixExistsPred86 W i (α i l * ι) l (τ i l) (X + B) c) →
      ∀ β : ℝ, ((X + M + k + B + T + 2 : ℕ) : ℝ) ^ e ≤ β → ∃ F, ConvexMeasureNs1988 D (coreArithmeticDef_224 ι y₀) t η (D.core_arithmetic_eq_of_matrix_lem_476 M) B T (w * k) β F := by
  choose π h_eq_hyp_8246 one using mvpoly_poly_eq_lem W matrix_linear_eq_lem_7214 matrix_linear_mem_of_tendsto_lem_2 matrix_linear_eq_lem_5338 C n
  obtain ⟨M₀, m0, h⟩ := matrix_linear_eq_lem_3854 (matrix_linear_eq_lem_3854 (mu g) (matrix_linear_eq_lem_6678 g)) (matrix_linear_eq_lem_3854 (finrankDef_12 g) (inr g))
  obtain ⟨⟨⟨⟨b₁, mvpoly_poly_eq_lem_1986, coreArithmeticDef_2492⟩, -⟩, matrix_linear_eq_lem_6678⟩, finrankDef_12, inr⟩ := h M₀ m0 dvd_rfl
  obtain ⟨p₀, b₀, p0, matrix_linear_eq_lem_4104, abs_eq_lem_212⟩ := abs_eq_lem_212 n g q
  obtain ⟨N, MatrixLinearNs996, core_arithmetic_eq_lem_20566⟩ := core_arithmetic_eq_lem_20566 n g
  replace core_arithmetic_eq_lem_20566 : IsMatrixExistsPred120 n g N := fun D l r τ B q p b 𝒥 a s h u ⟨v, C, C0, e⟩ => core_arithmetic_eq_lem_20566 D l r τ B q p b 𝒥 C a s h v u C0 e
  have pp := mul_pos mvpoly_poly_eq_lem_1986 (Finset.prod_pos fun j (_ : j ∈ Finset.univ) => h_eq_hyp_8246 j)
  choose a matrix_linear_eq_lem_13958 using fun j => (((Finset.dvd_prod_of_mem π (Finset.mem_univ j)).mul_left b₁).mul_left p₀)
  replace coreArithmeticDef_2492 : MatrixLinearNs2340 g M₀ (N * (b₀ * (b₁ * ∏ j, π j))) := fun δ s τ u v w => by
    rw [show N * (b₀ * (b₁ * ∏ j, π j)) = b₁ * (N * b₀ * ∏ j, π j) by ring, ← mul_assoc, pow_mul, coreArithmeticDef_2492 δ s τ u v w, ← pow_mul]
  generalize b₁ * ∏ j, π j = ε at *
  have p1 := mul_pos p0 pp
  obtain ⟨c₁, core_arithmetic_eq_lem_20200⟩ := core_arithmetic_eq_lem_20200 (N * (p₀ * ε)) (N * (b₀ * ε)) n g q
  obtain ⟨c₂, matrix_linear_eq_lem_6678⟩ := matrix_linear_eq_lem_6678 n q (N * (p₀ * ε)) (N * (b₀ * ε)) c₁
  choose e one using fun i => one i g M₀ N q (a i) (b₀ * ε) ((c + 2) * c₂ + c) finrankDef_12 inr core_arithmetic_eq_lem_20566 MatrixLinearNs996 (Nat.pos_of_mul_pos_left (matrix_linear_eq_lem_13958 i ▸ p1))
    (mul_pos matrix_linear_eq_lem_4104 pp) coreArithmeticDef_2492
  simp only [← matrix_linear_eq_lem_13958] at one
  obtain ⟨u, hu⟩ := matrix_linear_le_lem_226 (.X + .X ^ n ^ 2 + (.X + 2) ^ c)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := matrix_linear_le_lem_226 ((.X + 1) * ((.X + 2) ^ u + .X + 2) ^ ((c + 2) * c₂ + c + ∑ i, e i))
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one] at hu core_arithmetic_eq_lem_15176
  refine ⟨_, mul_pos MatrixLinearNs996 p1, v, fun η D ι X t B α r τ M k T s deriv_norm_integral_le_lem_2 complexAnalyticDef_134 ex M0 LinearRecurrenceNs110 combinatoricsGraphDef_234 pl β hβ => ?_⟩
  obtain ⟨Y, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ : ∃ Y, X + M + B ≤ Y ∧ M ^ D.n ^ 2 ≤ Y ∧ (X + B + 2) ^ c ≤ Y ∧
      ∀ j ≤ k + 1, ∀ f ≤ (c + 2) * c₂ + c + ∑ i, e i, (j : ℝ) * ((Y : ℝ) + T + k + 2) ^ f ≤ β := by
    have := hu (X + M + B)
    refine ⟨(X + M + B + 2) ^ u, by omega, le_trans (by gcongr <;> omega) (show (X + M + B) ^ n ^ 2 ≤ _ by omega),
      le_trans (by gcongr; omega) (show (X + M + B + 2) ^ c ≤ _ by omega), fun j a f b => le_trans ?_ hβ⟩
    have : (X + M + B + 2) ^ u ≤ (X + M + k + B + T + 2) ^ u := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast le_trans (by gcongr ?_ * ?_ ^ ?_ <;> omega) (core_arithmetic_eq_lem_15176 (X + M + k + B + T))
  obtain ⟨B₀, fr⟩ := matrixDef_10 (D := D)
  have IsNormLePred22 := fun i l h => core_arithmetic_eq_lem_23796 (pl i l h).2.2.1 core_arithmetic_le_lem_5916
  have h_eq_hyp_7434 := det_lt_lem_14 complexAnalyticDef_134 (show X ≤ Y by omega)
  have : ∀ i l, SchemesCurvesNs922 D B (t i) l → ∃ 𝒥, ArtinGaloisNs2082 (b₀ * ε) (p₀ * ε) D l (τ i l) 𝒥 ∧ (∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), (𝒥 ^ N) y ≠ 0) ∧
      ∀ T y, coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D T y → ∀ T' ≥ (Y + T + 2) ^ c₁,
        coreArithmeticDef_2398 D (τ i l) B₀ (N * (p₀ * ε)) (N * (b₀ * ε)) (𝒥 ^ N) y T' ((T' + 2) ^ c₁) := fun i l h => by
    obtain ⟨𝒥, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := abs_eq_lem_212 D l _ _ _ deriv_norm_integral_le_lem_2 s (IsNormLePred22 i l h)
    obtain ⟨_, _, ld⟩ := matrix_linear_eq_lem_7214 D₀ _ _ _ _ C.matrix_linear_eq_lem_14106.1 (C.inv i).1 (C.inv i).2.1 (W.ok i).1 n
    obtain ⟨H, φ, -, u, -⟩ := ld D ι X _ B _ l s deriv_norm_integral_le_lem_2 complexAnalyticDef_134 (fun _ => ex i) (pl i l h).1 (pl i l h).2.1
    have norm_sum_eq_lem_28 : ∀ ζ : ℂ, ζ ≠ 0 → ArtinGaloisNs2082 (b₀ * ε) (p₀ * ε) D l (τ i l) fun x => ζ * 𝒥 x ^ ε := fun ζ z =>
      ⟨schemes_curves_prop_of_matrix_lem_10 ((CoreArithmeticNs3660 D).algebraMap_mem ζ).1 mvpolyPolyDef_950 ε, ‖ζ‖ ^ 2, by positivity, fun y m => by
        rw [pow_mul, pow_mul, ← core_arithmetic_eq_lem_9840 y m, norm_mul, norm_pow]; ring⟩
    obtain ⟨σ, h_step_hyp_7516, mvpolyPolyDef_504⟩ := core_arithmetic_eq_lem_20200 D l _ _ Y deriv_norm_integral_le_lem_2 s h_eq_hyp_7434.2.2.2.2.1 (IsNormLePred22 i l h) _ B₀ fr (core_arithmetic_eq_lem_20566 D l _ _ _ _ _ _ _ deriv_norm_integral_le_lem_2 s (IsNormLePred22 i l h) ⟨H, φ, _, u⟩
      (norm_sum_eq_lem_28 1 one_ne_zero))
    obtain ⟨ζ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq σ MatrixLinearNs996
    have z := ne_zero_pow MatrixLinearNs996.ne' h_step_hyp_7516
    obtain ⟨_, _, -, -, sg⟩ := (IsNormLePred22 i l h).cen
    refine ⟨_, norm_sum_eq_lem_28 ζ z, fun y m => pow_ne_zero N (mul_ne_zero z (pow_ne_zero _ fun o => (pow_pos (sg y m).1.2.det_pos b₀).ne (by
      rw [← core_arithmetic_eq_lem_9840 y m, o]; simp))), ?_⟩
    simpa only [Pi.pow_def, mul_pow, one_mul] using mvpolyPolyDef_504
  choose! 𝒥 norm_sum_eq_lem_28 ideal_zmod_eventually_lem mvpolyPolyDef_504 using this
  have core_arithmetic_eq_lem_14846 : ∀ i i' l l' γ T y φ, SchemesCurvesNs922 D B (t i) l → SchemesCurvesNs922 D B (t i') l' → γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 → coreArithmeticDef_224 l y = y → coreArithmeticDef_224 l' (arithmeticAction γ y) = arithmeticAction γ y → IsMultiplicativeSpectrumPoint D T y →
      MatrixLinearNs1120 ((X + B + T + 2) ^ c) (τ i l y) (τ i' l' (arithmeticAction γ y)) φ → CoreArithmeticNs86 ((Y + T + 2) ^ ((c + 2) * c₂ + c)) (Sum.elim
        (absMeasurableDef D (τ i' l') M₀ (N * (b₀ * ε)) (𝒥 i' l' ^ N) (arithmeticAction γ y)) (D.detDef_26 (IsAbsPropPred2 D γ) y ^ (N * (p₀ * ε)) •
          absMeasurableDef D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y)) := fun i i' l l' γ T y φ h h' m f f' sp is => by
    have o : (X + B + T + 2) ^ c ≤ (X + B + T + 2) ^ c + (Y + T) := Nat.le_add_right _ _
    refine core_arithmetic_eq_lem_17718 (matrix_linear_eq_lem_6678 D l l' _ _ _ _ ((X + B + T + 2) ^ c + (Y + T)) B₀ _ _ γ φ y deriv_norm_integral_le_lem_2 s (det_lt_lem_14 h_eq_hyp_7434 (by omega)).2.2.2.2.1 fr
      (core_arithmetic_eq_lem_23796 (IsNormLePred22 i l h) (by omega)) (core_arithmetic_eq_lem_23796 (IsNormLePred22 i' l' h') (by omega)) m f f' (abelian_heights_le_lem_1046 sp (by omega)) ⟨is.1, is.2.1.imp fun _ a =>
        ⟨a.1, a.2.1.trans o, a.2.2⟩, is.2.2.1.trans (Nat.cast_le.2 o), is.2.2.2⟩ (ideal_zmod_eventually_lem i l h y ⟨sp.1.1, f⟩)
      (ideal_zmod_eventually_lem i' l' h' _ ⟨(matrix_linear_eq_lem_7406 m sp).1.1, f'⟩) fun T' a => ?_) ?_ one_ne_zero one_ne_zero fun _ => rfl
    · replace a := (Nat.pow_le_pow_left (show Y + T + 2 ≤ _ by omega) c₁).trans a
      exact ⟨mvpolyPolyDef_504 i l h T y f sp T' a, mvpolyPolyDef_504 i' l' h' T _ f' (matrix_linear_eq_lem_7406 m sp) T' a⟩
    · exact_mod_cast matrix_linear_le_lem_4 (t := Y + T) (Nat.pow_le_pow_left (show X + B + T + 2 ≤ _ by omega) c) (Nat.zero_le _) le_rfl (Nat.le_add_right _ c)
  have core_arithmetic_le_lem_1308 := core_arithmetic_le_lem_6248 (D := D) LinearRecurrenceNs110
  have ok : ∀ i l, SchemesCurvesNs922 D B (t i) l → ConvexMeasureSitesNs2 M₀ N (b₀ * ε) ((c + 2) * c₂ + c) (p₀ * ε) q D l (r i l) (τ i l) (𝒥 i l) (D.core_arithmetic_eq_of_matrix_lem_476 M) Y :=
    fun i l h => ⟨IsNormLePred22 i l h, norm_sum_eq_lem_28 i l h, (polynomial_rings_prop_lem_952 M0 LinearRecurrenceNs110).imp_right (.imp_right (le_trans' core_arithmetic_le_lem_5742)), fun γ m a T y f sp => by
      obtain ⟨φ, is⟩ := (pl i l h).2.2.2.1 γ (core_arithmetic_le_lem_1308 m) T y f sp.1
      have := (core_arithmetic_mem_lem_44 (core_arithmetic_le_lem_1308 m) ⟨sp.1.1, f⟩).2
      rw [core_arithmetic_eq_lem_9248 a] at is this
      exact core_arithmetic_eq_lem_14846 i i l l γ T y φ h h (core_arithmetic_le_lem_1308 m) f this sp is⟩
  choose core_arithmetic_ne_zero_lem_632 core_arithmetic_eq_lem_11038 using fun x : MatrixLinearNs2372.MatrixLinearNs1568 g M₀ → ℂ => show ∃ a, x ≠ 0 → a ≠ 0 ∧ ∃ j, a = x j from
    (em (x = 0)).elim (fun o => ⟨0, absurd o⟩) fun o => (Function.ne_iff.1 o).elim fun j h => ⟨_, fun _ => ⟨h, j, rfl⟩⟩
  replace core_arithmetic_eq_lem_11038 := fun i l h y f (sp : IsMultiplicativeSpectrumPoint D T y) => core_arithmetic_eq_lem_11038 (absMeasurableDef D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y) fun o =>
    ((ok i l h).fr 1 (one_mem _) (by simp [matrixMatrixDef_106]) T y f sp).1 (by
    rw [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248, o]; simp)
  have core_arithmetic_le_lem_2382 := (mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_1372 (by positivity) (le_add_of_nonneg_right k.cast_nonneg) le_rfl) k.cast_nonneg).trans
    (core_arithmetic_le_lem_306 k (by omega) _ (Nat.le_add_right _ _))
  refine ⟨fun i l y => core_arithmetic_ne_zero_lem_632 (absMeasurableDef D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y) ^ k, fun l x h kt => ?_, fun i l h => ?_⟩
  · obtain ⟨φ, is⟩ := combinatoricsGraphDef_234 l T x h kt
    have := core_arithmetic_eq_lem_14846 0 1 _ _ 1 T x φ (h 0) (h 1) (one_mem _) (kt.2.1 0) (by rw [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248, kt.2.1]) kt.1 (by rwa [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248])
    rw [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248, show IsAbsPropPred2 D 1 = 1 from matrix_eq_lem_1670, core_arithmetic_eq_lem_21562 cn kt.1.1.1, one_pow, one_smul] at this
    have o := fun i => core_arithmetic_eq_lem_11038 i _ (h i) x (kt.2.1 i) kt.1
    exact core_arithmetic_eq_lem_6486 this k core_arithmetic_le_lem_2382 (Function.ne_iff.2 ⟨0, pow_ne_zero _ (o 0).1⟩) (Fin.forall_fin_two.2
      ⟨(o 0).2.elim fun j a => ⟨.inr j, congrArg (· ^ k) a⟩, (o 1).2.elim fun j a => ⟨.inl j, congrArg (· ^ k) a⟩⟩)
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ := pl i l h
  obtain ⟨m, o, φ, sp, hφ⟩ := one i D ι Y t _ l _ _ _ M k s deriv_norm_integral_le_lem_2 h_eq_hyp_7434 ex ⟨core_arithmetic_le_lem_4728.1, core_arithmetic_le_lem_4728.2.1, matrix_linear_eq_lem_4126 core_arithmetic_le_lem_4728.2.2 (by omega)⟩ core_arithmetic_le_lem_2850 M0 (by omega) (ok i l h)
    fun H φ ι' s B' j l' a b d e f h => (core_arithmetic_le_lem_3792 H φ ι' s B' j l' a b d e f h).imp fun _ => .imp_left (le_trans' (by gcongr <;> omega))
  have core_arithmetic_le_lem_2118 := core_arithmetic_le_lem_306 1 (by omega) _ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  refine ⟨m, φ, le_trans (by exact_mod_cast o.trans (by rw [one_mul]; gcongr; omega)) core_arithmetic_le_lem_2118, sp, fun y f s' => ?_⟩
  obtain ⟨n1, j, a⟩ := core_arithmetic_eq_lem_11038 i l h y f s'
  refine ⟨pow_ne_zero _ n1, core_arithmetic_eq_lem_6486 (hφ T y f s') 1 core_arithmetic_le_lem_2118 (Function.ne_iff.2 ⟨none, pow_ne_zero _ n1⟩) ?_, fun γ m => ?_⟩
  · rintro (_ | j')
    exacts [⟨.inl j, (congrArg (· ^ k) a).trans (pow_one _).symm⟩, ⟨.inr j', (pow_one _).symm⟩]
  obtain ⟨ψ, is⟩ := core_arithmetic_le_lem_3670 γ (core_arithmetic_le_lem_1308 m) T y f s'.1
  have h' := matrix_linear_eq_lem_13144 A.mvpolyPolySumDef sum_eq_lem_2258 s (core_arithmetic_le_lem_1308 m) h
  have f' := (core_arithmetic_mem_lem_44 (core_arithmetic_le_lem_1308 m) ⟨s'.1.1, f⟩).2
  obtain ⟨polynomial_rings_not_lem_24, j', a'⟩ := core_arithmetic_eq_lem_11038 i _ h' _ f' (matrix_linear_eq_lem_7406 (core_arithmetic_le_lem_1308 m) s')
  exact core_arithmetic_eq_lem_6486 (core_arithmetic_eq_lem_14846 i i _ _ γ T y ψ h h' (core_arithmetic_le_lem_1308 m) f f' s' is) k core_arithmetic_le_lem_2382 (Function.ne_iff.2 ⟨0, pow_ne_zero _ polynomial_rings_not_lem_24⟩) (Fin.forall_fin_two.2
    ⟨⟨.inl j', congrArg (· ^ k) a'⟩, .inr j, (congrArg₂ (· * · ^ k) (pow_mul _ _ _) a).trans (mul_pow _ _ _).symm⟩)

omit C in
theorem core_arithmetic_prop_lem_3956 (cn : IsDiffAbsExistsPred) (mu : IsArtinGaloisIffPred26) (sum_eq_lem_2258 : IsCoprimeMemPred4) (core_arithmetic_prop_lem_3660 : IsMatrixLinearExistsPred402) (abs_eq_lem_212 : IsAnalyticEqPred) (core_arithmetic_eq_lem_20566 : IsDetNormExistsPred2) (core_arithmetic_eq_lem_20200 : IsMatrixLinearExistsPred276) (matrix_linear_eq_lem_6678 : IsDetAbsExistsPred2) (finrankDef_12 : U.IsMatrixLinearExistsPred270)
    (inr : IsMatrixLinearLtPred50) : IsMatrixLinearExistsPred560 := fun D₀ y₀ t₀ cr n => by
  obtain ⟨W, core_arithmetic_prop_lem_3660⟩ := core_arithmetic_prop_lem_3660 D₀ y₀ t₀ cr
  obtain ⟨c, q, η, val_fld_3528, core_arithmetic_prop_lem_3660⟩ := core_arithmetic_prop_lem_3660 n
  obtain ⟨_, _, _, _, _, _, C⟩ := cr
  choose w polynomial_rings_lt_lem_158 e h using fun g => gen W matrix_linear_eq_lem_7214 matrix_linear_mem_of_tendsto_lem_2 matrix_linear_eq_lem_5338 C.cut n cn mu sum_eq_lem_2258 abs_eq_lem_212 core_arithmetic_eq_lem_20566 core_arithmetic_eq_lem_20200 matrix_linear_eq_lem_6678 finrankDef_12 inr c g q
  have p := Finset.prod_pos fun g (_ : g ∈ Finset.range (c + 1)) => polynomial_rings_lt_lem_158 g
  refine ⟨(∏ g ∈ Finset.range (c + 1), w g + 1 + 2) * ∑ g ∈ Finset.range (c + 1), e g, ⟨_, η⟩, ⟨p, val_fld_3528⟩,
    fun D ι X t s deriv_norm_integral_le_lem_2 complexAnalyticDef_134 ex M k B T M0 LinearRecurrenceNs110 => ?_⟩
  obtain ⟨g, gc, α, r, τ, combinatoricsGraphDef_234, pl⟩ := core_arithmetic_prop_lem_3660 D ι X t B s deriv_norm_integral_le_lem_2 complexAnalyticDef_134 ex
  replace gc := Finset.mem_range_succ_iff.2 gc
  obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem w gc
  have l : u ≤ ∏ g ∈ Finset.range (c + 1), w g := Nat.le_of_dvd p (Dvd.intro_left _ hu.symm)
  have := matrix_linear_le_lem_4 (x := u * k) (t := X + M + k + B + T) (by
    rw [pow_succ]; exact Nat.mul_le_mul (l.trans (matrix_linear_exists_lem_1464 _ _)) (by omega)) (Nat.zero_le _) le_rfl (Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) gc))
  refine (congrArg (fun a => ∃ F, ConvexMeasureNs1988 D _ t η _ B T a _ F) ((congrArg (· * k) hu).trans (mul_assoc _ _ _))).mpr
    (h g η D ι X t B α r τ M (u * k) T s deriv_norm_integral_le_lem_2 complexAnalyticDef_134 ex M0 LinearRecurrenceNs110 combinatoricsGraphDef_234 pl _ (le_trans ?_ (this.trans_eq (by push_cast; rfl))))
  exact_mod_cast Nat.pow_le_pow_left (by omega) _

end PureShimura.MatrixLinearNs1676.Ab
