import Proofs.MatrixLinear.XMatrixLinearNs612

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H.X
open MvPolynomial W V K
open LinearRecurrenceNs124 (MvpolyPolyStruct30)
open MatrixLinearNs2372.F (AlgebraicNumbers)

abbrev AbelianHeightsNs490 {e : ℕ} (B : ℝ) (k : ℕ) (a : ℂ) (t : Fin e → ℂ) : Prop :=
  CombinatoricsGraphNs12 (Set.univ : Set Unit) B k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
abbrev MatrixLinearNs2282 {e : ℕ} (k : ℕ) (a : ℂ) (t : Fin e → ℂ) : Prop :=
  Int (Set.univ : Set Unit) AlgebraicNumbers k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def ArtinGaloisNs950 (e : ℕ) (c : ℝ) : Prop := ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t → MatrixLinearNs2282 k a t →
  (∀ O, CoreArithmeticNs3740.PolynomialRingsNs234 t O → a ∈ O) → ConvexMeasureNs2124 t 2 (Real.exp B) a → AbelianHeightsNs490 (B + c * k) k a t
def PolynomialRingsNs2058 (c : ℕ) : Prop := ∀ (κ : Type) (t : κ → ℂ) (x : Fin 2 → ℂ) Q f, (∀ i, ArtinGaloisNs2632 Q t (x i)) → ArtinGaloisNs2632 Q x f → ArtinGaloisNs2632 ((Q + 2) ^ c) t f
variable {c₃ h_step_hyp_20200 r r' Q Q' Q₂ w w' ν μ : ℕ} {B a₁ a₂ c₄ : ℝ} {d d' : ℂ}
theorem matrix_linear_prop_of_matrix_lem {e e' m m' : ℕ} (h : e' = e) (pt : MatrixLinearNs2362 e c₃) (cl : ArtinGaloisNs950 e c₄) (rk : PolynomialRingsNs2058 h_step_hyp_20200) {t : Fin e' → ℂ} {x : Fin e → ℂ} {δ} {b : Fin r → ℂ}
    {F : Subfield ℂ} {E : IntermediateField F ℂ} {q} {u G G' K A : ℂ} (du : Dual t δ) (hF : F = mvpolyPolyDef_32 t ⊔ .closure (.range b))
    (hb : ∀ i, ArtinGaloisNs2632 Q t (b i)) (fd : FiniteDimensional F E) (ga : IsGalois F E) (val_iff_lem_160 : Module.finrank F E ∣ ν)
    (hx : ∀ j, x j ∈ E ∧ complexAnalyticDef_58 x (q j) ≠ 0 ∧ (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0) (hu : u ∈ E)
    (matrixLinearDef_900 : MatrixLinearNs1324 q x B w (d * (u / G))) (d0 : d ≠ 0 ∧ CombinatoricsGraphNs186 B d) (h_finrank_le_hyp_128 : d' ≠ 0 ∧ CombinatoricsGraphNs186 B d') (derivSumDef_2 : AbelianHeightsNs490 B m (d * G) x) (h_step_hyp_224 : AbelianHeightsNs490 B m' (d' * G') t)
    (K0 : K ≠ 0) (hK : K = ((Matrix.of fun i j => δ i (x (Fin.cast h j))).det ^ w / G) ^ w' * G' ^ w) (CoreArithmeticNs3418 : 0 < Q₂)
    (r1 : ∀ j y, y = K * (Fin.cons 1 x : Fin (e + 1) → ℂ) j → IsIntegral (mvpolyPolyDef_32 t) y → ArtinGaloisNs2632 Q₂ t y)
    (hμ : μ = (ν * Q.factorial ^ (r + 1)) ^ (e * w)) (x1 : MatrixLinearNs612 a₁ μ) (core_arithmetic_le_lem_5742 : MatrixLinearNs612 a₂ ((Q + (Q₂ + 2) ^ h_step_hyp_20200 + 2) ^ (c₃ * w)))
    (hA : A = (μ * d) ^ w' * d' ^ w * (K * u ^ w')) (r2 : IsIntegral (mvpolyPolyDef_32 t) A → MatrixLinearNs2282 w A t) :
    AbelianHeightsNs490 (w' * (a₁ + (B + a₂)) + w * B + c₄ * w) w A t := by
  subst h
  replace hK : K = ((Matrix.of fun i j => δ i (x j)).det ^ w / G) ^ w' * G' ^ w := hK
  have coeffSumDef_6 := fun j => matrix_linear_le_lem_1998 (matrix_linear_mem_lem_1182 (t := t) j)
  have FS : F ≤ MatrixLinearNs730 t := hF ▸ sup_le matrix_linear_le_lem_1998 (Subfield.closure_le.2 (Set.range_subset_iff.2 fun i =>
    let ⟨_, a, _, c, z⟩ := hb i; matrix_linear_mem_of_mvpoly_poly_lem_150 a (fun m => (c m).2) coeffSumDef_6 z))
  have MatrixLinearNs1036 : ∀ y ∈ E, y ∈ MatrixLinearNs730 t := fun y k => matrix_linear_mem_lem_310 FS ((IsIntegral.of_finite F (⟨y, k⟩ : E)).map E.val)
  have IsCoreArithmeticLtPred36 := fun j => MatrixLinearNs1036 _ (hx j).1
  have IsZmodEqPred32 : (Matrix.of fun i j => δ i (x j)).det ∈ MatrixLinearNs730 t := by
    rw [Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ =>
      ArtinGaloisNs2218.artin_galois_exists_of_submodule_lem _ (fun a k => ⟨matrix_linear_le_lem_1998 k, matrix_linear_le_lem_1998 (ArtinGaloisNs2218.artin_galois_mem_lem_474 du _ a k)⟩) (IsCoreArithmeticLtPred36 j) (matrix_linear_iff_lem_276.1 (IsCoreArithmeticLtPred36 j)))
  have CoreArithmeticNs1442 : K ∈ MatrixLinearNs730 t := hK ▸ mul_mem (pow_mem (div_mem (pow_mem IsZmodEqPred32 _)
    (matrix_linear_mem_lem_414 derivSumDef_2 (Set.mem_univ ()) d0 (Fin.cases (one_mem _) IsCoreArithmeticLtPred36))) _) (pow_mem (matrix_linear_mem_lem_414 h_step_hyp_224 (Set.mem_univ ()) h_finrank_le_hyp_128 (Fin.cases (one_mem _) coeffSumDef_6)) _)
  obtain ⟨p1, p2⟩ := pt r Q _ w ν B t x δ b F E q _ du hF hb fd ga val_iff_lem_160 (fun j => ⟨(hx j).1, rk _ t ![K * x j, K] Q₂ _ (Fin.forall_fin_two.2
    ⟨r1 j.succ _ rfl (matrix_linear_iff_lem_276.1 (mul_mem CoreArithmeticNs1442 (IsCoreArithmeticLtPred36 j))), r1 0 _ (mul_one K).symm (matrix_linear_iff_lem_276.1 CoreArithmeticNs1442)⟩) (poly_nat_deg_eq_lem_22 0 1 K0 (by simp) CoreArithmeticNs3418), (hx j).2⟩) matrixLinearDef_900
  have i := r2 (matrix_linear_iff_lem_276.1 (hA ▸ mul_mem (mul_mem (pow_mem (mul_mem (natCast_mem _ _) (matrix_linear_le_lem_2246 (matrixMatrixDef_106 d0.2.1))) _) (pow_mem (matrix_linear_le_lem_2246 (matrixMatrixDef_106 h_finrank_le_hyp_128.2.1)) _))
    (mul_mem CoreArithmeticNs1442 (pow_mem (MatrixLinearNs1036 _ hu) _))))
  rw [← hμ] at p1
  have eA : A = (μ * (d * (u / G) * (Matrix.of fun i j => δ i (x j)).det ^ w)) ^ w' * (d' * G') ^ w := by rw [hA, hK]; ring
  obtain ⟨l1, sqrtNormIntegralDef⟩ := polynomial_rings_prop_lem_1936 h_step_hyp_224 (Set.mem_univ ())
  have h_mem_hyp_1224 : ∀ O, CoreArithmeticNs3740.PolynomialRingsNs234 t O → ∀ j, 1 * t j ∈ O := fun O o j => by
    simpa using (ArtinGaloisNs2218.absDef_14 o (X j) 1).2 fun μ => by rw [coeff_X]; split_ifs <;> simp
  generalize d * (u / G) * (Matrix.of fun i j => δ i (x j)).det ^ w = g at *
  refine cl t w _ A ((PolynomialRingsNs132.propIndicator du).restrictScalars (algebraMap ℚ AlgebraicNumbers).injective) i (fun O o => eA ▸ mul_mem (pow_mem (p1 O o) _)
    (pow_mem (by simpa using l1 O 1 (Fin.cases (by simp) (h_mem_hyp_1224 O o))) _)) fun σ => (p2 σ).imp fun S => And.imp_right fun k φ a b c => ?_
  have linear_recurrence_eq_lem_486 : ‖φ g‖ ≤ Real.exp (B + a₂) := (k φ a b c).trans (by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast core_arithmetic_le_lem_5742.2) (Real.exp_pos _).le)
  have linear_recurrence_eq_lem_500 : ‖φ (d' * G')‖ ≤ Real.exp B := (sqrtNormIntegralDef φ).trans (mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 (Fin.cases (by simp) fun j => (norm_le_pi_norm (φ ∘ t) j).trans b))))
  have linear_recurrence_eq_lem_320 := x1.2
  rw [eA, map_mul, map_pow, map_pow, map_mul φ (μ : ℂ), map_natCast, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_natCast, Real.exp_add,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_add]
  gcongr

theorem matrix_abs_lt_lem_76 {A : Type} {Y : Set A} {e k : ℕ} {G : A → ℂ} {s : A → Fin (e + 1) → ℂ} {y} (h : CombinatoricsGraphNs12 Y B k (fun y => d * G y) s) (m : y ∈ Y)
    (n : s y 0 ≠ 0) : AbelianHeightsNs490 B k (d * (G y / s y 0 ^ k)) (artinGaloisDef_1592 (s y)) :=
  matrix_linear_eq_lem_8410 h m (s y 0)⁻¹ (by ring) fun j => (sum_ne_zero_lem_96 n j).trans (div_eq_inv_mul _ _)
theorem polynomial_rings_prop_of_norm_abs_lem {e e' k : ℕ} (h : e' = e) (pt : MatrixLinearNs2362 e c₃) (cl : ArtinGaloisNs950 e c₄) (rk : PolynomialRingsNs2058 h_step_hyp_20200) {z : Fin r → ℂ} {z' : Fin r' → ℂ}
    {A : Fin (e + 1) → Fin r → ℂ} {A' : Fin (e' + 1) → Fin r' → ℂ} {s s'} (a : ∀ j i, A j i ∈ AlgebraicNumbers) (a' : ∀ j i, A' j i ∈ AlgebraicNumbers)
    (u : ∀ j, s j = ∑ i, A j i * z i) (u' : ∀ j, s' j = ∑ i, A' j i * z' i) (s0 : s 0 ≠ 0) (h_step_hyp_57694 : s' 0 ≠ 0) {J W W' l l' : ℂ}
    (ξ : Fin e' → Derivation ℚ ℂ ℂ) (ConvexMeasureNs1902 : J ≠ 0) (matrixLinearDef_936 : l * W ^ w ≠ 0) (h_step_hyp_38706 : l' * W' ^ (k + 1) ≠ 0)
    (v : absDef_16 (fun j => s (j.cast (congrArg (· + 1) h))) (fun j a => ξ a (s (j.cast (congrArg (· + 1) h)))) = J * W)
    (v' : absDef_16 s' (fun j a => ξ a (s' j)) = W') (co : ∃ E : IntermediateField (matrix_linear_exists_lem z') ℂ, FiniteDimensional (matrix_linear_exists_lem z') E ∧ IsGalois (matrix_linear_exists_lem z') E ∧
      Module.finrank (matrix_linear_exists_lem z') E ∣ ν ∧ matrix_linear_exists_lem z ≤ E.toSubfield) (hb : ∀ i, ArtinGaloisNs2632 Q' (artinGaloisDef_1592 s') (z' i / s' 0)) {q} (q0 : ∀ j, complexAnalyticDef_58 (artinGaloisDef_1592 s) (q j) ≠ 0)
    (det_eq_lem_342 : ∀ j, (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0) {i}
    (matrixLinearDef_900 : MatrixLinearNs1324 q (artinGaloisDef_1592 s) B w (d * (z i * s 0 ^ (w * (e + 1)) / (l * W ^ w)))) (d0 : d ≠ 0 ∧ CombinatoricsGraphNs186 B d) (h_finrank_le_hyp_128 : d' ≠ 0 ∧ CombinatoricsGraphNs186 B d')
    (derivSumDef_2 : AbelianHeightsNs490 B (w * (e + 1) + 1) (d * (l * W ^ w / s 0 ^ (w * (e + 1) + 1))) (artinGaloisDef_1592 s))
    (h_step_hyp_224 : AbelianHeightsNs490 B ((k + 1) * (e' + 1) + 1) (d' * (l' * W' ^ (k + 1) / s' 0 ^ ((k + 1) * (e' + 1) + 1))) (artinGaloisDef_1592 s')) (CoreArithmeticNs3418 : 0 < Q₂)
    (r1 : ∀ j f, f = l' ^ w / l ^ (k + 1) * ((J ^ w * s 0) ^ k * (J ^ w * s j)) / s' 0 ^ w → IsIntegral (mvpolyPolyDef_32 (artinGaloisDef_1592 s')) f → ArtinGaloisNs2632 Q₂ (artinGaloisDef_1592 s') f)
    (hμ : μ = (ν * (Q + Q').factorial ^ (r' + 1)) ^ (e * w)) (x1 : MatrixLinearNs612 a₁ μ) (core_arithmetic_le_lem_5742 : MatrixLinearNs612 a₂ ((Q + Q' + (Q₂ + 2) ^ h_step_hyp_20200 + 2) ^ (c₃ * w))) {f : ℂ}
    (hf : f = (μ * d) ^ (k + 1) * d' ^ w * (l' ^ w / l ^ (k + 1) * (J ^ w * z i) ^ (k + 1)))
    (r2 : IsIntegral (mvpolyPolyDef_32 (artinGaloisDef_1592 s')) (f / s' 0 ^ w) → MatrixLinearNs2282 w (f / s' 0 ^ w) (artinGaloisDef_1592 s')) :
    CombinatoricsGraphNs12 (Set.univ : Set Unit) ((k + 1 : ℕ) * (a₁ + (B + a₂)) + w * B + c₄ * w) w (fun _ => f) fun _ => s' := by
  obtain ⟨F, fd, ga, nu, le⟩ := co
  obtain ⟨δ, du, hK⟩ := det_sum_exists_lem (l' := l') (w' := k + 1) h ξ s0 h_step_hyp_57694 v v' matrixLinearDef_936 (ne_zero_pow k.succ_ne_zero (right_ne_zero_of_mul h_step_hyp_38706))
  obtain ⟨a1, a2, -⟩ := convex_measure_eq_of_zmod_lem_38 a z u s0
  have convexMeasureDef_642 := left_ne_zero_of_mul matrixLinearDef_936
  have h_step_hyp_50664 := left_ne_zero_of_mul h_step_hyp_38706
  rw [show z i * s 0 ^ (w * (e + 1)) / (l * W ^ w) = z i / s 0 / (l * W ^ w / s 0 ^ (w * (e + 1) + 1)) by
    rw [div_div_div_eq, pow_succ', mul_left_comm, mul_div_mul_left _ _ s0]] at matrixLinearDef_900
  exact matrix_linear_eq_lem_8410 (matrix_linear_prop_of_matrix_lem h pt cl rk du (convex_measure_eq_of_zmod_lem_38 a' z' u' h_step_hyp_57694).2.2 (fun i => convex_measure_le_lem_1734 (hb i) (Nat.le_add_left Q' Q)) fd ga nu
    (fun j => ⟨le (a2 j), q0 j, (det_eq_lem_342 j).1.trans (Nat.le_add_right Q Q'), (det_eq_lem_342 j).2⟩) (le (a1 i)) matrixLinearDef_900 d0 h_finrank_le_hyp_128 derivSumDef_2 h_step_hyp_224 (by
      simp [ConvexMeasureNs1902, convexMeasureDef_642, h_step_hyp_50664, s0, h_step_hyp_57694]) hK CoreArithmeticNs3418 (fun j f u => r1 j f (by rw [u, sum_ne_zero_lem_96 s0]; field_simp; ring)) hμ x1 core_arithmetic_le_lem_5742 (by
      rw [hf, mul_div_assoc, div_mul_eq_mul_div (_ * _), mul_assoc (_ / _), ← mul_pow, mul_assoc (J ^ w), mul_div_cancel₀ _ s0]) r2)
    (Set.mem_univ ()) (s' 0) (mul_div_cancel₀ _ (pow_ne_zero _ h_step_hyp_57694)).symm fun j => by rw [sum_ne_zero_lem_96 h_step_hyp_57694, mul_div_cancel₀ _ h_step_hyp_57694]
variable {D D' : PolynomialRingsNs280} {M M' M'' L Δ : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {z' : IsPolynomialRingsEqPred490 D'.n ℝ → Fin r' → ℂ} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ}
  {β' : Fin (deriv_eq_zero_lem D') → IsPolynomialRingsEqPred490 D'.n ℂ} {lam h_step_hyp_60558 : ℂ}
theorem artin_galois_eq_lem_2916 {κ : Type} {a} {s : _ → κ → ℂ} (h : D.ComplexAnalyticNs154 a) (h' : ∀ j, D.ComplexAnalyticNs154 (s · j)) (o : Option κ) : D.ComplexAnalyticNs154 fun x => o.elim (a x) (s x) := by
  cases o
  exacts [h, h' _]
theorem sum_eq_of_matrix_lem_268 {κ κ' : Type} {s : _ → κ → ℂ} {s' : _ → κ' → ℂ} (h : ∀ j, D.ComplexAnalyticNs154 (s · j)) (h' : ∀ j, D.ComplexAnalyticNs154 (s' · j)) (o) :
    D.ComplexAnalyticNs154 fun x => Sum.elim (s x) (s' x) o := by
  cases o
  exacts [h _, h' _]
theorem artin_galois_eq_lem_10396 {cd} (lam : ℂ) (A) (c : MatrixLinearNs1998 D β cd) (E : CoreArithmeticNs40 D M w z Δ) (o : Option (Fin r)) :
    D.ComplexAnalyticNs154 fun x => o.elim (lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) x ^ w) (z x) :=
  artin_galois_eq_lem_2916 ((submoduleMatrixDef D).mul_mem ((submoduleMatrixDef D).algebraMap_mem lam) ((submoduleMatrixDef D).pow_mem (c.sum_prod_eq_lem_110 fun j => (witt_subspace_eq_lem_2006 E A j).1.1) w)) (fun i => (E.polynomial_rings_iff_lem_218 i).1.1) o
theorem artin_galois_eq_lem_4172 {s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ} {y} {ξ : Fin (deriv_eq_zero_lem D) → Derivation ℚ ℂ ℂ} (h : ∀ a j, ξ a (s y j) = matrix_eq_lem_36 D (β a) (s · j) y) :
    absDef_16 (s y) (fun j a => ξ a (s y j)) = deriv_dvd_lem D β s y := congrArg (absDef_16 _) (funext₂ fun j a => h a j)
theorem artin_galois_prop_lem_1532 {cd h_step_hyp_36872 A A' q q' π J} (derivDef_58 : PolynomialRingsStruct108) (c : MatrixLinearNs1998 D β cd) (c' : MatrixLinearNs1998 D' β' h_step_hyp_36872) (E : CoreArithmeticNs40 D M w z Δ) (E' : CoreArithmeticNs40 D' M' w' z' Δ)
    (pt : MatrixLinearNs2362 (deriv_eq_zero_lem D) c₃) (cl : ArtinGaloisNs950 (deriv_eq_zero_lem D) c₄) (rk : PolynomialRingsNs2058 h_step_hyp_20200) (l : MvpolyPolyStruct158 D w z (fun y => lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) y ^ w) Q B A q d)
    (l' : MvpolyPolyStruct158 D' w' z' (fun y => h_step_hyp_60558 * deriv_dvd_lem D' β' (coreArithmeticDef_2880 z' A') y ^ w') Q' B A' q' d') (val_iff_lem_160 : M * L ∣ M'') (CoreArithmeticNs3418 : 0 < Q₂)
    (IsMvpolyPolyCoeffNeZeroPred : ∀ a y, D'.ArtinGaloisNs1316 M'' (w' * w) a → MatrixLinearNs838 D'.X (fun x (o : Option _) => o.elim (a x) (coreArithmeticDef_2880 z' A' x)) y → ∀ f, f = a y / coreArithmeticDef_2880 z' A' y 0 ^ w →
      IsIntegral (mvpolyPolyDef_32 (artinGaloisDef_1592 (coreArithmeticDef_2880 z' A' y))) f → ArtinGaloisNs2632 Q₂ (artinGaloisDef_1592 (coreArithmeticDef_2880 z' A' y)) f ∧ MatrixLinearNs2282 w f (artinGaloisDef_1592 (coreArithmeticDef_2880 z' A' y)))
    (hμ : μ = (ν * (Q + Q').factorial ^ (r' + 1)) ^ (deriv_eq_zero_lem D * w)) (x1 : MatrixLinearNs612 a₁ μ) (core_arithmetic_le_lem_5742 : MatrixLinearNs612 a₂ ((Q + Q' + (Q₂ + 2) ^ h_step_hyp_20200 + 2) ^ (c₃ * w)))
    (T : SchemesCurvesNs116 D D' β β' π J L) (co : MatrixLinearNs510 D'.X (fun y => z (π y)) z' ν) (i : Fin r) :
    CombinatoricsGraphNs12 D'.X (w' * (a₁ + (B + a₂)) + w * B + c₄ * w + w * B) w
      (fun y => (μ * d) ^ w' * d' ^ w * (h_step_hyp_60558 ^ w / lam ^ w' * (J y ^ w * z (π y) i) ^ w')) z' := by
  obtain ⟨h, hw⟩ := T.wr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero E'.pos.2.2.2.1.ne'
  have fs := witt_subspace_eq_lem_2006 E A
  have hs' := fun j => (witt_subspace_eq_lem_2006 E' A' j).1.1
  have hG := artin_galois_eq_lem_10396 lam A c E
  have hG' := artin_galois_eq_lem_10396 h_step_hyp_60558 A' c' E'
  obtain ⟨d0, ⟨-, a, -⟩, abs_lt_lem_58, det_eq_lem_342, matrixLinearDef_900⟩ := l
  obtain ⟨h_finrank_le_hyp_128, ⟨-, a', core_arithmetic_eq_lem_10620⟩, h_step_hyp_35186, -, h_step_hyp_7124⟩ := l'
  have u : ∀ x j, coreArithmeticDef_2880 z A x j = ∑ i, A j i * z x i := fun _ _ => rfl
  have u' : ∀ x j, coreArithmeticDef_2880 z' A' x j = ∑ i, A' j i * z' x i := fun _ _ => rfl
  generalize coreArithmeticDef_2880 z A = s at *
  generalize coreArithmeticDef_2880 z' A' = s' at *
  have hs := sum_eq_of_matrix_lem_268 (s := fun x => s (π x)) (fun j => T.artin_galois_prop_lem_1672.2.2 _ (fs j).1.1) hs'
  have linear_recurrence_eq_lem_96 := sum_mem_lem_1720 ((μ * d) ^ (k + 1) * d' ^ w) (sum_mem_lem_1720 (h_step_hyp_60558 ^ w / lam ^ (k + 1)) (mvpoly_poly_weighted_homog_eq_lem_16 (witt_subspace_eq_lem_1516 (T.polynomial_rings_iff_lem_218 _ _ _ (E.polynomial_rings_iff_lem_218 i)) val_iff_lem_160) (k + 1)))
  have f1 := fun j => witt_subspace_eq_lem_1516 (sum_mem_lem_1720 (h_step_hyp_60558 ^ w / lam ^ (k + 1)) (witt_subspace_eq_lem_688 (mvpoly_poly_weighted_homog_eq_lem_16 (T.polynomial_rings_iff_lem_218 _ _ _ (fs 0)) k) (T.polynomial_rings_iff_lem_218 _ _ _ (fs j)))) val_iff_lem_160
  rw [← add_one_mul] at f1
  have hp : ∀ p : Fin r × Fin r', D'.ComplexAnalyticNs154 fun x => z (π x) p.1 * z' x p.2 := fun p =>
    (submoduleMatrixDef D').mul_mem (T.artin_galois_prop_lem_1672.2.2 _ (E.polynomial_rings_iff_lem_218 _).1.1) (E'.polynomial_rings_iff_lem_218 _).1.1
  obtain ⟨y, ⟨v1, v2⟩, ⟨v3, matrix_linear_le_lem_1238⟩, primeSpectrumIdealPrimeDef_4, v6⟩ := (((matrix_linear_eq_lem_6178 fun o => T.artin_galois_prop_lem_1672.2.2 _ (hG o)).core_arithmetic_eq_lem_264 (matrix_linear_eq_lem_6178 hG')).core_arithmetic_eq_lem_264
    (((matrix_linear_eq_lem_6178 (artin_galois_eq_lem_2916 linear_recurrence_eq_lem_96.1.1 hs')).core_arithmetic_eq_lem_264 (matrix_linear_eq_lem_5472 fun j => artin_galois_eq_lem_2916 (f1 j).1.1 hs')).core_arithmetic_eq_lem_264 ((matrix_linear_eq_lem_6178 hs).core_arithmetic_eq_lem_264 (matrix_linear_eq_lem_6178 hp)))).ex c'
  have m := v2.1
  obtain ⟨matrixLinearDef_936, s0, q0, matrixLinearDef_900⟩ := matrixLinearDef_900 _ (matrix_linear_prop_lem_1514 T.on v1)
  obtain ⟨h_step_hyp_38706, h_step_hyp_57694, -, h_step_hyp_7124⟩ := h_step_hyp_7124 _ v2
  choose ξ hξ using deriv_sum_eq_of_coeff_lem derivDef_58 c' hs primeSpectrumIdealPrimeDef_4
  have mvpoly_poly_eq_lem_1986 := (artin_galois_eq_lem_4172 (s := fun x j => s (π x) (j.cast (congrArg (· + 1) h))) fun a j => hξ a (.inl _)).trans
    (hw s (fun j => (fs j).1.1) y m)
  have polynomial_rings_eq_lem_4406 := artin_galois_eq_lem_4172 (s := s') fun a j => hξ a (.inr j)
  have polynomial_rings_eq_lem_3516 := matrix_abs_lt_lem_76 abs_lt_lem_58 (T.on.1 m) s0
  have polynomial_rings_exists_lem_690 := matrix_abs_lt_lem_76 h_step_hyp_35186 m h_step_hyp_57694
  have core_arithmetic_le_lem_4402 := fun j f u v => (IsMvpolyPolyCoeffNeZeroPred _ y (f1 j) (matrix_linear_le_lem_1238 j) f u v).1
  have val_fld_2500 := fun v => (IsMvpolyPolyCoeffNeZeroPred _ y linear_recurrence_eq_lem_96 v3 _ rfl v).2
  have := polynomial_rings_prop_of_norm_abs_lem h pt cl rk a a' (u (π y)) (u' y) s0 h_step_hyp_57694 ξ (T.artin_galois_prop_lem_1672.1 y m) matrixLinearDef_936 h_step_hyp_38706 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 (co.2 y m (matrix_linear_subset_lem_18 v6)) (fun i => (h_step_hyp_7124 i).1) q0 det_eq_lem_342
    (matrixLinearDef_900 i).2 ⟨d0.1, d0.2.1⟩ ⟨h_finrank_le_hyp_128.1, h_finrank_le_hyp_128.2.1⟩ polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 CoreArithmeticNs3418 core_arithmetic_le_lem_4402 hμ x1 core_arithmetic_le_lem_5742 rfl val_fld_2500
  simpa only [mul_one] using (LinearRecurrenceNs124.exp_norm_le_lem_38 _ _ _ _ _ B _ 1 _ _ z' one_pos (matrix_linear_prop_lem_1886 v3 this)).1 core_arithmetic_eq_lem_10620
def mvpoly_poly_eq_lem_1986 (e : ℕ) (Y : ℝ) : ℝ := e * Y * (Y + (Y + 1) * ((Y + Y) * (Y + Y)))
def polynomial_rings_eq_lem_4406 (c₂ c₃ h_step_hyp_20200 : ℕ) (Y : ℝ) : ℝ := c₃ * Y * (Y + Y + h_step_hyp_20200 * (c₂ * (Y + (Y + (Y + Y)) + 1 + Y + 1 + 2 + 1) + 2 + 1) + 1 + 2 + 1)
def polynomial_rings_eq_lem_3516 (a₁ a₂ c Y : ℝ) : ℝ := Y * (a₁ + (Y + a₂)) + Y * Y + c * Y + Y * Y
theorem exp_le_lem_62 (h : MatrixLinearNs596 D M w z β lam Q B) (l : Q' ≤ Q) : MatrixLinearNs596 D M w z β lam Q' B :=
  let ⟨a, b, S, c, d⟩ := h; ⟨a, b, S, ⟨c.1, fun k u => c.2 k (u.trans l)⟩, d⟩
theorem det_eq_lem_278 (polynomial_rings_prop_lem_342 : IsMvpolyPolyValIffPred2) (derivDef_58 : PolynomialRingsStruct108) (cl : CoreArithmeticNs3740.IsExpExistsPred16) (artin_galois_eq_lem_5576 : IsPolynomialRingsNeZeroPred46) (pt : ∀ e, ∃ c, MatrixLinearNs2362 e c) (mvpoly_poly_le_of_submodule_lem : IsCardTotDegValExistsPred) : IsDetExistsPred32 := fun n => by
  choose c₃ pt using pt
  choose c₄ cl using cl
  obtain ⟨h_step_hyp_20200, rk⟩ := MatrixLinearNs1874.matrix_linear_eq_lem_4214 2
  obtain ⟨c₁, mvpoly_poly_le_of_submodule_lem⟩ := mvpoly_poly_le_of_submodule_lem n
  obtain ⟨c₂, IsMvpolyPolyCoeffNeZeroPred⟩ := artin_galois_eq_lem_5576 n
  obtain ⟨c, hc⟩ := deriv_norm_eventually_lem (P := fun e c => c₁ ≤ c ∧ ∀ x : ℝ, x ≥ 0 → |polynomial_rings_eq_lem_3516 (mvpoly_poly_eq_lem_1986 e ((x + 2) ^ c₁ + x)) (polynomial_rings_eq_lem_4406 c₂ (c₃ e) h_step_hyp_20200 ((x + 2) ^ c₁ + x)) |c₄ e|
      ((x + 2) ^ c₁ + x)| ≤ (x + 2) ^ c) (fun e => (Filter.eventually_ge_atTop c₁).and (show CoreArithmeticNs226 _ by
    simp only [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516]
    with_reducible_and_instances repeat' first | exact CoreArithmeticNs226.polynomial_rings_eq_lem_6 | exact CoreArithmeticNs226.const _ | apply CoreArithmeticNs226.add | apply CoreArithmeticNs226.mul | apply CoreArithmeticNs226.pow)) n
  refine ⟨c, fun D D' r r' M M' w w' z z' Δ β β' lam h_step_hyp_60558 B L ν hn hn' hM hM' constantZero h_eq_hyp_7516 h_lt_hyp_206 E E' la la' => ?_⟩
  obtain ⟨h1, h2⟩ := hc (deriv_eq_zero_lem D) (((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn)
  obtain ⟨Q, A, q, d, l⟩ := mvpoly_poly_le_of_submodule_lem D r M w z Δ hn hM E β lam B constantZero (exp_le_lem_62 la (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨Q', A', q', d', l'⟩ := mvpoly_poly_le_of_submodule_lem D' r' M' w' z' Δ hn' hM' E' β' h_step_hyp_60558 B constantZero (exp_le_lem_62 la' (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨cd, k⟩ := ex polynomial_rings_prop_lem_342 la.1
  obtain ⟨h_step_hyp_36872, k'⟩ := ex polynomial_rings_prop_lem_342 la'.1
  have p0 : 0 ≤ Real.log (L * ν) := by exact_mod_cast Real.log_natCast_nonneg (L * ν)
  have p1 : ((L * ν : ℕ) : ℝ) = Real.exp (Real.log (L * ν)) := by rw [Real.exp_log (by positivity), Nat.cast_mul]
  generalize Real.log (L * ν) = u at *
  have CoreArithmeticNs646 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have p2 : (Δ + B + 2) ^ c₁ ≤ (Δ + B + u + 2) ^ c₁ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have core_arithmetic_ne_zero_lem_70 : 0 ≤ (Δ + B + 2) ^ c₁ := by positivity
  replace h2 := (le_abs_self _).trans (h2 (Δ + B + u) (by positivity))
  generalize (Δ + B + 2) ^ c₁ = B₁ at *
  obtain ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ : B₁ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧ Δ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧
    u ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) := ⟨by linarith, by linarith, by linarith⟩
  generalize (Δ + B + u + 2) ^ c₁ + (Δ + B + u) = Y at *
  have IsWittSubspaceLtPred50 : ∀ {a : ℕ}, a ≤ Δ → (a : ℝ) ≤ Y := fun h => (Nat.cast_le.2 h).trans y2
  have h_eventually_hyp_96 : MatrixLinearNs612 Y (L * ν) := ⟨p0.trans h_val_hyp_172, p1.trans_le (Real.exp_le_exp.2 h_val_hyp_172)⟩
  have h_eq_hyp_5448 : ((Q + Q' : ℕ) : ℝ) ≤ Y + Y := (Nat.cast_add _ _).trans_le (add_le_add (l.d0.2.2.trans core_arithmetic_le_lem_1694) (l'.d0.2.2.trans core_arithmetic_le_lem_1694))
  have coreArithmeticDef_2608 := IsWittSubspaceLtPred50 (le_self_add.trans E.pos.2.2.2.2)
  have h_eq_hyp_3122 := IsWittSubspaceLtPred50 (le_self_add.trans E'.pos.2.2.2.2)
  have h_step_hyp_39538 : ∀ a : ℕ, ((a * w : ℕ) : ℝ) ≤ a * Y := fun a => (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left coreArithmeticDef_2608 a.cast_nonneg)
  have x1 : MatrixLinearNs612 (mvpoly_poly_eq_lem_1986 (deriv_eq_zero_lem D) Y) _ := ((h_eventually_hyp_96.le (Nat.le_mul_of_pos_left ν h_eq_hyp_7516)).mul ((MatrixLinearNs612.computable_abs_exists_lem h_eq_hyp_5448).pow ((Nat.cast_succ r').trans_le
    (add_le_add_left (IsWittSubspaceLtPred50 (le_add_self.trans E'.pos.2.2.2.2)) 1)))).pow (h_step_hyp_39538 _)
  have core_arithmetic_le_lem_5742 : MatrixLinearNs612 (polynomial_rings_eq_lem_4406 c₂ (c₃ (deriv_eq_zero_lem D)) h_step_hyp_20200 Y) _ := ((MatrixLinearNs612.convexMeasureDef_16 h_eq_hyp_5448).add (((((MatrixLinearNs612.convexMeasureDef_16 y2).add ((MatrixLinearNs612.convexMeasureDef_16 (IsWittSubspaceLtPred50 hM')).mul ((MatrixLinearNs612.convexMeasureDef_16 (IsWittSubspaceLtPred50 hM)).mul
    (h_eventually_hyp_96.le (Nat.le_mul_of_pos_right L h_lt_hyp_206))))).add (.convexMeasureDef_16 coreArithmeticDef_2608)).IsCoreArithmeticEqPred2.pow le_rfl).IsCoreArithmeticEqPred2.pow le_rfl)).IsCoreArithmeticEqPred2.pow (h_step_hyp_39538 _)
  have matrix_linear_mem_lem_1776 := x1.1
  have matrix_linear_ne_zero_lem_38 := core_arithmetic_le_lem_5742.1
  have matrix_linear_mem_lem_616 := h_eventually_hyp_96.1
  have polynomialRingsDef_754 := abs_nonneg (c₄ (deriv_eq_zero_lem D))
  refine ⟨_, ?_, MatrixLinearNs852.mono (MatrixLinearNs852.mul (MatrixLinearNs852.pow (MatrixLinearNs852.mul x1.IsAbsMvpolyPolyEqZeroPred l.d0.2.1) w') (MatrixLinearNs852.pow l'.d0.2.1 w)) (.trans ?_ h2), fun π J T co i =>
    artin_galois_eq_lem_3634 (artin_galois_prop_lem_1532 derivDef_58 k k' E E' (pt _) (cl _) rk l l' (dvd_mul_left _ M') (Nat.pow_pos (Nat.succ_pos _)) (fun a y f v _ e => e ▸
      (IsMvpolyPolyCoeffNeZeroPred D' r' M' w' z' Δ hn' hM' E' A' _ w a y l'.lin.1 (Nat.mul_pos E'.pos.2.1 (Nat.mul_pos E.pos.2.1 h_eq_hyp_7516)) (dvd_mul_right _ _) f v).2.2)
      rfl x1 core_arithmetic_le_lem_5742 T co i) (.trans ?_ h2)⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pow_pos (Nat.mul_pos h_lt_hyp_206 (Nat.pow_pos (Nat.factorial_pos _)))).ne')
      l.d0.1)) (pow_ne_zero _ l'.d0.1)
  · exact (add_le_add (mul_le_mul h_eq_hyp_3122 (by linarith) (by linarith) matrix_linear_mem_lem_616) (mul_le_mul coreArithmeticDef_2608 core_arithmetic_le_lem_1694 core_arithmetic_ne_zero_lem_70 matrix_linear_mem_lem_616)).trans
      ((le_add_of_nonneg_right (mul_nonneg polynomialRingsDef_754 matrix_linear_mem_lem_616)).trans (le_add_of_nonneg_right (mul_nonneg matrix_linear_mem_lem_616 matrix_linear_mem_lem_616)))
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul h_eq_hyp_3122 (by linarith) (by linarith) matrix_linear_mem_lem_616) (mul_le_mul coreArithmeticDef_2608 core_arithmetic_le_lem_1694 core_arithmetic_ne_zero_lem_70 matrix_linear_mem_lem_616))
      (mul_le_mul (le_abs_self _) coreArithmeticDef_2608 w.cast_nonneg polynomialRingsDef_754)) (mul_le_mul coreArithmeticDef_2608 core_arithmetic_le_lem_1694 core_arithmetic_ne_zero_lem_70 matrix_linear_mem_lem_616)

end PureShimura.PolynomialRingsNs1568.H.X
