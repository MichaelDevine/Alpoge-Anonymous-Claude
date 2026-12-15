import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.ProjectiveVarietiesMono

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial NumberField Module
open SmoothHypersurfaces (PolynomialRingsNs56 PolynomialRingsNs10)
open SmoothHypersurfaces.EffectiveForm (IsMvpolyPolyCardExistsPred10 IsLogExpLePred10)
open SmoothHypersurfaces.MatrixLinearNs1876 (val_eq_lem_84)

namespace PolynomialRingsNs1874
theorem cont_measurable_norm_eq_lem {m u Z : ℝ} (u1 : 1 ≤ u) (MatrixLinearSysNs : 1 ≤ Z) (e : u ^ 2 = m + 1) (l : m ≤ Z * u) : u ≤ (2 : ℕ) * Z := by
  have : u ≤ Z + 1 := le_of_mul_le_mul_left (a := u) (by nlinarith) (by linarith)
  push_cast
  linarith

theorem prod_mem_of_submodule_lem_12 {c r c₀ : ℕ} {X H : ℝ} (l : r ≤ c₀) (MatrixLinearNs766 : 0 ≤ X) (H1 : 1 ≤ H) : IsMvpolyPolyCardExistsPred10 c r (X * H) ≤ IsMvpolyPolyCardExistsPred10 c r X * H ^ (2 * c₀) ^ c := by
  rw [IsMvpolyPolyCardExistsPred10, IsMvpolyPolyCardExistsPred10, ← mul_assoc, mul_pow (2 * X)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H1 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 l) c)) (by positivity)

theorem matrix_linear_prop_of_matrix_lem (o : CoreArithmeticNs14) (matrixLinearDef_486 : IsLogExpLePred10) {s N n d a b : ℕ} {K : Type} [Field K] [NumberField K] {F : PolynomialRingsNs1434 s N K} (hF : ComplexAnalyticNs74 n d a b F)
    {r σ q c₁ c₂ cm c₆ M c : ℕ} {matrixDef_284 : ℕ → ℕ} {Δ : ℝ} (r1 : 1 ≤ r) (h_le_hyp_3108 : r ≤ σ) (a2 : 1 ≤ Δ) (hM : 0 < M) (q0 : 0 < q)
    (hG : MatrixLinearNs2764 M fun O => IsMatrixLinearEqPred534 n d a b O F)
    (hq : ∀ F' : PolynomialRingsNs1434 s N K, ComplexAnalyticNs74 n d a b F' → MatrixLinearNs2764 q fun O => IsMatrixLinearEqPred534 n d a b O F' → ArtinGaloisNs3078 (N - (n + 1)) d O F')
    (core_arithmetic_eq_lem_23628 : ∀ F' : PolynomialRingsNs1434 s N K, ComplexAnalyticNs74 n d a b F' → ∀ H : ℝ, 1 ≤ H → (∀ α, PolynomialRingsNs10 H (F'.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c₆ * H ^ c₆ ∧
      ∀ α, PolynomialRingsNs56 (c₆ * H ^ c₆) ((C ((t : K) ^ ((s + 1) * d)) * F').coeff α))
    (h2 : ∀ F' : PolynomialRingsNs1434 s N K, ComplexAnalyticNs74 n d a b F' → ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (MatrixLinearNs2764 M fun O => ArtinGaloisNs3078 (N - (n + 1)) d O F') →
      (∀ α, PolynomialRingsNs10 H (F'.coeff α)) → ∃ c₀ ≤ c₂, σ ≤ c₀ ∧ ∀ H' : ℝ, 1 ≤ H' → H ≤ H' ^ (2 * (2 * c₀) ^ matrixDef_284 c₀) →
        IdealFinrankCoeffStruct (c₀ * r) (IsMvpolyPolyCardExistsPred10 c₂ r (M * Δ) * H') F')
    (h1 : ∀ c₀, σ ≤ c₀ → ∀ H : ℝ, 1 ≤ H → IdealFinrankCoeffStruct (c₀ * r) H F → ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ IsMvpolyPolyCardExistsPred10 c₁ r Δ ∧
      IsValMemPred4 (M * t) 1 g ∧ ∀ α, PolynomialRingsNs10 (IsMvpolyPolyCardExistsPred10 (matrixDef_284 c₀) r (M * Δ * H)) ((matrixSumMatrixDef_20 g.val F).coeff α))
    (hm : ∀ c ≤ c₂, matrixDef_284 c ≤ cm) (hc : 2 * c₆ + 2 * cm + 2 * c₂ + q + c₁ + 11 ≤ c) :
    ∃ g : GL (Fin N) K, ∀ α, PolynomialRingsNs56 (IsMvpolyPolyCardExistsPred10 c r (M * Δ)) ((matrixSumMatrixDef_20 g.val F).coeff α) := by
  have coreArithmeticDef_2492 := o.matrixSumMatrixDef_20
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hX : (1 : ℝ) ≤ M * Δ := one_le_mul_of_one_le_of_one_le a1 a2
  have l1 : ∀ c (H : ℝ), 1 ≤ H → H ≤ IsMvpolyPolyCardExistsPred10 c r H := fun c H h => (matrixLinearDef_486 c 0 r r 0 H H r1 h).1
  have sqrtNormIntegralDef : ∀ k : ℕ, (k : ℝ) ≤ IsMvpolyPolyCardExistsPred10 k r (M * Δ) := fun k => (matrixLinearDef_486 0 0 r r k _ 1 r1 hX).2.1
  have core_arithmetic_le_lem_1308 : ∀ {c c' : ℕ} {H H' : ℝ}, 1 ≤ H → c ≤ c' → H ≤ H' → IsMvpolyPolyCardExistsPred10 c r H ≤ IsMvpolyPolyCardExistsPred10 c' r H' := fun h l l' => (matrixLinearDef_486 _ _ r r 0 _ _ r1 h).2.2.1 l le_rfl l'
  have WittSubspaceNs1172 : ∀ c, 1 ≤ IsMvpolyPolyCardExistsPred10 c r (M * Δ) := fun c => hX.trans (l1 c _ hX)
  have artin_galois_le_lem_818 : ∀ {c c' : ℕ} {x y : ℝ}, 0 ≤ y → x ≤ IsMvpolyPolyCardExistsPred10 c r (M * Δ) → y ≤ IsMvpolyPolyCardExistsPred10 c' r (M * Δ) → x * y ≤ IsMvpolyPolyCardExistsPred10 (c + c' + 1) r (M * Δ) := fun sumDef_200 h h' =>
    (mul_le_mul h h' sumDef_200 (zero_le_one.trans (WittSubspaceNs1172 _))).trans (matrixLinearDef_486 _ _ r r 0 _ 1 r1 hX).2.2.2.1
  have cp : ∀ {c c' c'' : ℕ} {x : ℝ}, 1 ≤ x → x ≤ IsMvpolyPolyCardExistsPred10 c' r (M * Δ) → c ≤ c'' → IsMvpolyPolyCardExistsPred10 c r x ≤ IsMvpolyPolyCardExistsPred10 (c'' * (1 + 1) + c' + 1) r (M * Δ) := fun x1 h l =>
    (core_arithmetic_le_lem_1308 x1 l h).trans ((matrixLinearDef_486 _ _ r r 1 _ 1 r1 hX).2.2.2.2.2.2.1 (one_mul r).ge).1
  have tensorPower : ∀ (c k : ℕ), IsMvpolyPolyCardExistsPred10 c r (M * Δ) ^ k ≤ IsMvpolyPolyCardExistsPred10 (c + k) r (M * Δ) := fun c k => (matrixLinearDef_486 c 0 r r k _ 1 r1 hX).2.2.2.2.1
  obtain ⟨m, ⟨g, t, t0, t1, polynomial_rings_eq_lem_4404, sz⟩, mvpolyPolySumDef_62⟩ := WellFounded.has_min wellFounded_lt {m : ℕ | ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
      (t : ℝ) ≤ IsMvpolyPolyCardExistsPred10 c₁ r Δ ∧ IsValMemPred4 (M * t) 1 g ∧ ∀ α, PolynomialRingsNs10 (m + 1 : ℕ) ((matrixSumMatrixDef_20 g.val F).coeff α)} (by
    obtain ⟨m, h⟩ := PolynomialRingsNs1586.all (matrixSumMatrixDef_20 (1 : GL (Fin N) K).val F)
    refine ⟨m, 1, 1, one_pos, Nat.cast_one.trans_le (a2.trans (l1 _ _ a2)), fun O _ i j => ?_, h⟩
    rw [inv_one, and_self, Nat.cast_one, one_mul, Units.val_one, Matrix.one_apply]
    split_ifs
    exacts [O.one_mem, O.zero_mem])
  have hF' : ComplexAnalyticNs74 n d a b (matrixSumMatrixDef_20 g.val F) := (((o.val_fld_1050 s N n d a b K F).1 hF).1 g).1
  have m1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
  obtain ⟨c₀, convexMeasureDef_642, h_step_hyp_50664, h2⟩ := h2 _ hF' (q * (M * t)) _ (Nat.mul_pos q0 (Nat.mul_pos hM t0)) m1 (fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := val_eq_lem_84 O _ _ (natCast_mem O q) (natCast_mem O _) hO
    have i := polynomial_rings_eq_lem_4404 O v2
    rw [Nat.cast_mul] at v2
    have f := ((o.val_fld_288 s N n d a b K O F hF.matrix_linear_eq_zero_lem_420).2.2 (hG O (val_eq_lem_84 O _ _ (natCast_mem O M) (natCast_mem O t) v2).1)).2.1 1 g
      (map_one _) fun k l => by simpa only [Nat.cast_one, one_mul] using i k l
    rw [C_1, one_mul] at f
    exact hq _ hF' O v1 f) sz
  obtain ⟨H, H1, coreArithmeticDef_776⟩ : ∃ H : ℝ, 1 ≤ H ∧ H ^ (2 * (2 * c₀) ^ matrixDef_284 c₀) = (m + 1 : ℕ) :=
    ⟨_, Real.one_le_rpow m1 (by positivity), Real.rpow_inv_natCast_pow (by positivity) (mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega)))⟩
  obtain ⟨L, _, _, _, g₁, hL, hS⟩ := h2 H H1 coreArithmeticDef_776.ge
  have H0 : 0 ≤ H := zero_le_one.trans H1
  have mvpoly_poly_eq_lem_1986 : ((q * (M * t) : ℕ) : ℝ) * Δ ≤ IsMvpolyPolyCardExistsPred10 (q + c₁ + 1 + 0 + 1) r (M * Δ) :=
    (show ((q * (M * t) : ℕ) : ℝ) * Δ = q * t * (M * Δ) by push_cast; ring).trans_le (artin_galois_le_lem_818 (c := q + c₁ + 1) (c' := 0) (zero_le_one.trans hX)
      (artin_galois_le_lem_818 t.cast_nonneg (sqrtNormIntegralDef q) (t1.trans (core_arithmetic_le_lem_1308 a2 le_rfl (le_mul_of_one_le_left (zero_le_one.trans a2) a1)))) (l1 0 _ hX))
  have polynomial_rings_eq_lem_4406 : (1 : ℝ) ≤ ((q * (M * t) : ℕ) : ℝ) * Δ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos q0 (Nat.mul_pos hM t0)) a2
  obtain ⟨e, he, WittSubspaceNs1126⟩ : ∃ e, e = 2 * c₂ + q + c₁ + 3 ∧ IsMvpolyPolyCardExistsPred10 c₂ r (((q * (M * t) : ℕ) : ℝ) * Δ) ≤ IsMvpolyPolyCardExistsPred10 e r (M * Δ) :=
    ⟨_, by omega, cp (c'' := c₂) polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986 le_rfl⟩
  obtain ⟨g', t', u0, u1, h_integrable_hyp_112, sz'⟩ := h1 c₀ h_step_hyp_50664 (IsMvpolyPolyCardExistsPred10 e r (M * Δ) * H) (one_le_mul_of_one_le_of_one_le (WittSubspaceNs1172 e) H1)
    ⟨L, inferInstance, inferInstance, inferInstance, Matrix.GeneralLinearGroup.map (algebraMap K L) g * g₁, hL, fun α => by
      have := hS α
      rw [((coreArithmeticDef_2492 s N K F).2.2.2.2.2.1 L _).1, (coreArithmeticDef_2492 s N L _).2.1] at this
      exact PolynomialRingsNs1586.mono this (mul_le_mul_of_nonneg_right WittSubspaceNs1126 H0)⟩
  have h_le_hyp_7826 : 1 ≤ M * Δ * IsMvpolyPolyCardExistsPred10 e r (M * Δ) := one_le_mul_of_one_le_of_one_le hX (WittSubspaceNs1172 e)
  have core_arithmetic_eq_lem_20322 : 1 ≤ H ^ (2 * c₀) ^ matrixDef_284 c₀ := one_le_pow₀ H1
  obtain ⟨z, hz, CoreArithmeticNs1616⟩ : ∃ z, z = 2 * cm + e + 2 ∧ IsMvpolyPolyCardExistsPred10 (matrixDef_284 c₀) r (M * Δ * (IsMvpolyPolyCardExistsPred10 e r (M * Δ) * H)) ≤ IsMvpolyPolyCardExistsPred10 z r (M * Δ) * H ^ (2 * c₀) ^ matrixDef_284 c₀ := by
    refine ⟨cm * (1 + 1) + (0 + e + 1) + 1, by omega, ?_⟩
    rw [← mul_assoc]
    exact (prod_mem_of_submodule_lem_12 (h_le_hyp_3108.trans h_step_hyp_50664) (zero_le_one.trans h_le_hyp_7826) H1).trans (mul_le_mul_of_nonneg_right
      (cp h_le_hyp_7826 (artin_galois_le_lem_818 (zero_le_one.trans (WittSubspaceNs1172 e)) (l1 0 _ hX) le_rfl) (hm _ convexMeasureDef_642)) (zero_le_one.trans core_arithmetic_eq_lem_20322))
  rw [mul_comm 2, pow_mul] at coreArithmeticDef_776
  generalize H ^ (2 * c₀) ^ matrixDef_284 c₀ = u at coreArithmeticDef_776 core_arithmetic_eq_lem_20322 CoreArithmeticNs1616
  have le : (m : ℝ) ≤ IsMvpolyPolyCardExistsPred10 z r (M * Δ) * u := (Nat.le_floor_iff (mul_nonneg (zero_le_one.trans (WittSubspaceNs1172 z)) (zero_le_one.trans core_arithmetic_eq_lem_20322))).1 (not_lt.1 (mvpolyPolySumDef_62 _
    ⟨g', t', u0, u1, h_integrable_hyp_112, fun α => PolynomialRingsNs1586.mono (sz' α) (CoreArithmeticNs1616.trans (by rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le))⟩))
  have fin : ((m + 1 : ℕ) : ℝ) ≤ IsMvpolyPolyCardExistsPred10 (2 + z + 1 + 2) r (M * Δ) := coreArithmeticDef_776.ge.trans ((pow_le_pow_left₀ (zero_le_one.trans core_arithmetic_eq_lem_20322)
    ((cont_measurable_norm_eq_lem core_arithmetic_eq_lem_20322 (WittSubspaceNs1172 z) (coreArithmeticDef_776.trans (Nat.cast_succ m)) le).trans (artin_galois_le_lem_818 (zero_le_one.trans (WittSubspaceNs1172 z)) (sqrtNormIntegralDef 2) le_rfl)) 2).trans (tensorPower _ 2))
  obtain ⟨w, polynomial_rings_lt_lem_158, -, hT⟩ := core_arithmetic_eq_lem_23628 _ hF' _ (WittSubspaceNs1172 _) fun α => PolynomialRingsNs1586.mono (sz α) fin
  have abelianHeightsDef_260 : (w : K) ≠ 0 := Nat.cast_ne_zero.2 polynomial_rings_lt_lem_158.ne'
  rw [← ((coreArithmeticDef_2492 s N K _).2.2.2.1 d hF.matrix_linear_eq_zero_lem_420).2.1] at hT
  exact ⟨⟨(w : K) • g.val, (w : K)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ abelianHeightsDef_260, one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ abelianHeightsDef_260, one_smul, Units.inv_mul]⟩, fun α => ArtinGaloisNs448.mono (hT α)
      ((artin_galois_le_lem_818 (pow_nonneg (zero_le_one.trans (WittSubspaceNs1172 _)) _) (sqrtNormIntegralDef c₆) (tensorPower _ c₆)).trans (core_arithmetic_le_lem_1308 hX (by omega) le_rfl))⟩
end PolynomialRingsNs1874

theorem polynomial_rings_le_lem_776 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsComputableMonoExistsPred → IsAbelianHeightsLtPred30 → IsMatrixCoeffExistsPred2 → IsDiscrFinrankComputableExistsPred10 → IsDiscrFinrankComputableExistsPred12 → IsDiscrFinrankCoeffExistsPred2 fun b r σ => 0 < b ∧ r ≤ σ := by
  rintro o e mvpolyPolyDef_182 ⟨q, matrix_linear_prop_of_prime_lem_26, hq⟩ ⟨c₆, polynomial_rings_prop_lem_1164, core_arithmetic_eq_lem_23628⟩ ge ⟨c₁, c1, matrixDef_284, cr, h1⟩
  have ad := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((e.val_fld_2690 f g).2 a b).1
  have mu := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((e.val_fld_2690 f g).2 a b).2.1
  have two : Computable fun _ : ℕ => 2 := Computable.const 2
  obtain ⟨c₂, c2, h2⟩ := ge (fun c => 2 * (2 * c) ^ matrixDef_284 c) (mu two ((e.val_fld_2690 _ matrixDef_284).2 (mu two Computable.id) cr).2.2.1)
  obtain ⟨g₁, a1, m1, l1⟩ := mvpolyPolyDef_182 c₁ c1
  obtain ⟨matrixDef_32, matrixLinearDef_978, submodule_iff_lem_122, lR⟩ := mvpolyPolyDef_182 matrixDef_284 cr
  refine ⟨fun σ => 2 * c₆ σ + 2 * matrixDef_32 (c₂ σ) + 2 * c₂ σ + q σ + g₁ σ + 11,
    ad (ad (ad (ad (ad (mu two polynomial_rings_prop_lem_1164) (mu two (matrixLinearDef_978.comp c2))) (mu two c2)) matrix_linear_prop_of_prime_lem_26) a1) (Computable.const 11), ?_⟩
  rintro σ s N n d a b K _ _ F l ha hF ⟨hb, h_le_hyp_3108⟩ M hM hG
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  have : c₁ N ≤ g₁ σ := (l1 N).trans (m1 (by omega))
  exact PolynomialRingsNs1874.matrix_linear_prop_of_matrix_lem (c₁ := c₁ N) (cm := matrixDef_32 (c₂ σ)) o e.val_fld_5762 hF finrank_pos h_le_hyp_3108 a2 hM (hq σ s N n d a b K F l ha hF).1 hG (fun F' h => (hq σ s N n d a b K F' l ha h).2)
    (fun F' h H H1 => (core_arithmetic_eq_lem_23628 σ s N n d a b K F' l ha h H H1).2) (fun F' h => h2 σ s N n d a b K F' l ha h hb h_le_hyp_3108)
    (fun c₀ l' H H1 => h1 c₀ s N n d a b K F (l.trans l') ha hF hb M H hM H1 hG) (fun c h => (lR c).trans (submodule_iff_lem_122 h))
    (Nat.add_le_add_right (Nat.add_le_add_left this _) 11)

end ProjectiveVarieties.E
