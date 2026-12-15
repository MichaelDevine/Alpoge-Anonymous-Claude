import Proofs.MatrixLinear.MatrixLinearNs2280AbsEq1002
import Proofs.CombinatoricsGraph.WTotDegAbs
import Proofs.PolynomialRings.PolynomialRingsNs1156ArtinGalois34

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.PolynomialRingsNs1156
open Matrix MvPolynomial PureShimura.W.PolynomialRingsNs1122 PureShimura.PolynomialRingsNs1568.K
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 CombinatoricsGraphNs12 CoreArithmeticNs146 CoreArithmeticNs1166)
theorem polynomial_rings_eq_lem_1742 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {g a b : ℕ} (_ : g ≤ submoduleAbsDef_18) (_ : a ≤ submoduleAbsDef_18) (_ : b ≤ submoduleAbsDef_18) : PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 (PureShimuraBounds.A 12 submoduleAbsDef_18) fun x => (1 + x) * (4 * ((2 * x ^ 2 + 2 * x) ^ a + x + x ^ g) + x) ^ b +
    (x * (x ^ g + x) ^ b + 2 * x ^ 2) := by
  have matrix_linear_le_lem_512 : ∀ j, PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 (PureShimuraBounds.A j submoduleAbsDef_18) fun _ => 4 := fun j => PureShimuraBounds.MatrixLinearNs1368.suppCoeffSumDef_2 abs_lt_lem_418 (a := 4) (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))
  repeat' first | (with_reducible first | apply PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_60 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.pm abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.tensorPower abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.matrixLinearDef_1376 abs_lt_lem_418 | exact matrix_linear_le_lem_512 _ | exact PureShimuraBounds.MatrixLinearNs1368.submoduleAbsDef_2 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_192 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_ne_zero_lem_70 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.suppCoeffSumDef_2 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | (apply PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred; assumption) | assumption) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)
theorem polynomial_rings_eq_lem_3534 (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) {n c₁ c₃ c : ℕ} (li : PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : W.NcardNormAbsStruct => h n) c₁) {c₂ : ℕ → ℕ} (matrix_linear_iff_lem_120 : ∀ e, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : W.MvpolyPolyStruct108 => h e) (c₂ e))
    (cl : ∀ e ≤ n, c₂ e ≤ c₃) (hc : ∀ x : ℝ, 2 ≤ x → (1 + x) * (4 * ((2 * x ^ 2 + 2 * x) ^ c₁ + x + x ^ (1 + n ^ 2 + 2 * n)) + x) ^ c₃ +
      (x * (x ^ (1 + n ^ 2 + 2 * n) + x) ^ c₃ + 2 * x ^ 2) ≤ x ^ c) : PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : W.CoreArithmeticNs1856 => h n) c := by
  replace li := fun D => li D
  refine fun D r M w z Δ deriv_norm_integral_le_lem_2 h_step_hyp_56924 E k k' m m' r' a b u S B constantZero linear_recurrence_eq_lem_476 h_step_hyp_51258 h_step_hyp_52758 polynomial_rings_eq_lem_2330 fa fb val_eq_of_prime_lem_22 sp it ⟨I, ib⟩ matrix_linear_eq_lem_4104 hS => ?_
  obtain ⟨β, hβ⟩ := (matrix_linear_le_of_matrix_lem_2 D).1
  obtain ⟨cd, ch⟩ := ex matrix_linear_le_of_matrix_lem_2 hβ
  have M0 := E.pos.2.1
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have en : W.deriv_eq_zero_lem D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans deriv_norm_integral_le_lem_2
  replace cl := cl _ en
  have IsConvexMeasureExistsPred82 : ∀ j ≤ (Δ + 2) ^ 2, Δ * M ^ D.n ^ 2 * j ^ W.deriv_eq_zero_lem D ≤ (Δ + 2) ^ (1 + n ^ 2 + 2 * n) := fun j l => by
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left deriv_norm_integral_le_lem_2 2)))) ((Nat.pow_le_pow_left l _).trans (Nat.pow_le_pow_right (by positivity) en))
  generalize 1 + n ^ 2 + 2 * n = g at hc IsConvexMeasureExistsPred82
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h0 : (Δ + 2) * ((Δ + 2) ^ g + (Δ + 2)) ^ c₃ + 2 * (Δ + 2) ^ 2 ≤ (Δ + 2) ^ c := by
    exact_mod_cast (le_add_of_nonneg_left (by positivity)).trans (hc (Δ + 2) (by linarith))
  have h1 := (le_add_of_nonneg_right (by positivity)).trans (hc (Δ + B + 2) (by linarith))
  have sqrtDef_2 : (Δ + 2 : ℝ) ≤ Δ + B + 2 := by linarith
  have h_mem_hyp_196 : B ≤ Δ + B + 2 := by linarith
  generalize Δ + B + 2 = T at h1 sqrtDef_2 h_mem_hyp_196 ⊢
  have MatrixLinearNs2180 : 0 ≤ T := constantZero.trans h_mem_hyp_196
  have coreArithmeticDef_1264 : (((Δ + 2) ^ g : ℕ) : ℝ) ≤ T ^ g := by push_cast; gcongr
  have IsCoreArithmeticLePred110 : k * k' + 1 ≤ (Δ + 2) ^ 2 := by have := Nat.mul_le_mul (show k ≤ Δ by omega) (show k' ≤ Δ by omega); nlinarith
  have matrixLinearDef_580 : ∀ l, D.ArtinGaloisNs1316 M (k * k') (u · l) := fun l => (sp _).2 ⟨Pi.single l 1, by simp⟩
  have h_le_hyp_4554 : (r' : ℝ) ≤ T ^ g := (Nat.cast_le.2 ((E.dim M _ r' (fun l y => u y l) M0 matrixLinearDef_580 val_eq_of_prime_lem_22).trans (IsConvexMeasureExistsPred82 _ IsCoreArithmeticLePred110))).trans coreArithmeticDef_1264
  have p1 : 0 ≤ (2 * T ^ 2 + 2 * T) ^ c₁ := by positivity
  have p2 : 0 ≤ T ^ g := by positivity
  have line : ∀ k₁ k₂ m (a : _ → Fin m → ℂ), k₂ * k₁ = k * k' → k₂ + m ≤ Δ → (∀ i, D.ArtinGaloisNs1316 M k₁ (a · i)) → (∀ y ∈ D.X, a y ≠ 0) →
      (∀ y ∈ S, CoreArithmeticNs86 B (a y)) → ∃ (l : ℂ) (α : Fin m → Fin r' → ℂ), l ≠ 0 ∧ (∀ j i, CombinatoricsGraphNs186 ((2 * T ^ 2 + 2 * T) ^ c₁) (α j i)) ∧
        ∀ y ∈ D.X, ∀ j, l * a y j ^ k₂ = α j ⬝ᵥ u y := fun k₁ k₂ m a e l fa a0 hp => by
    have n : ∀ y ∈ D.X, (fun j => a y j ^ k₂) ≠ 0 := fun y v z => a0 y v (funext fun j => (pow_eq_zero_iff'.1 (congrFun z j)).1)
    have l : (k₂ + m : ℝ) ≤ Δ := by exact_mod_cast l
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have m1 : (0 : ℝ) ≤ k₂ := k₂.cast_nonneg
    obtain ⟨c, α, c0, h, q⟩ := li D r M w z Δ deriv_norm_integral_le_lem_2 h_step_hyp_56924 E _ r' m u (fun y j => a y j ^ k₂) (fun y j => a y j ^ k₂) (k * k') S (T * T) (by positivity)
      ⟨polynomial_rings_eq_lem_2330.1, fun j v => polynomial_rings_eq_lem_2330.2 j (by omega)⟩ matrixLinearDef_580 val_eq_of_prime_lem_22 (fun j => ⟨e ▸ mvpoly_poly_weighted_homog_eq_lem_16 (fa j) k₂, (sp _).1 (e ▸ mvpoly_poly_weighted_homog_eq_lem_16 (fa j) k₂)⟩)
      (fun y v => ⟨n y v, 1, (one_smul _ _).symm⟩) ⟨_, sumDef_200, n _ sumDef_200⟩ fun y v => ⟨(hS y v).2.2.imp_right (.imp fun _ h => h.imp_right fun h i =>
        W.MatrixLinearNs852.mono (h i) (by nlinarith)), fun z => ⟨z, (hp y v).2.elim fun s h => ⟨s ^ k₂, pow_ne_zero _ h.1, fun i =>
          W.MatrixLinearNs852.mono (mul_pow s _ _ ▸ W.MatrixLinearNs852.pow (h.2 i) k₂) (mul_le_mul (by linarith) h_mem_hyp_196 constantZero MatrixLinearNs2180)⟩⟩⟩
    have : ((k * k' : ℕ) : ℝ) ≤ T ^ 2 := (Nat.cast_le.2 (Nat.le_of_succ_le IsCoreArithmeticLePred110)).trans (by push_cast; gcongr)
    exact ⟨c, α, c0, fun j i => W.MatrixLinearNs852.mono (h j i) (pow_le_pow_left₀ (by positivity) (by linarith [pow_two T]) _), q⟩
  obtain ⟨l, γ, convexMeasureDef_642, hγ, eγ⟩ := line k' k m' b rfl (by omega) fb matrix_linear_eq_lem_4104 fun y v => (hS y v).2.1
  obtain ⟨l', α, h_step_hyp_50664, hα, eα⟩ := line k k' m a (mul_comm _ _) (by omega) fa (fun y v z => matrix_linear_eq_lem_4104 y v (funext fun j => (pow_eq_zero_iff'.1
    (polynomial_rings_eq_zero_lem_48 (polynomial_rings_prop_lem_1876 (fun i => (it i).1) convexMeasureDef_642 fun y v => eγ y v j) h_step_hyp_51258 v z)).1)) fun y v => (hS y v).1
  obtain ⟨ρ, h_eq_hyp_9594⟩ := IsAlgClosed.exists_pow_nat_eq (l' / l) h_step_hyp_51258
  have eα : ∀ y ∈ D.X, ∀ j, l * (ρ • a y) j ^ k' = α j ⬝ᵥ u y := fun y v j => by
    rw [← eα y v, Pi.smul_apply, smul_eq_mul, mul_pow, h_eq_hyp_9594]; field_simp
  have ia := fun i => polynomial_rings_eq_lem_942 (it i).1 (ρ := ρ) fun z => div_ne_zero h_step_hyp_50664 convexMeasureDef_642 (by rw [← h_eq_hyp_9594, z, zero_pow h_step_hyp_51258.ne'])
  have fa : ∀ i, D.ArtinGaloisNs1316 M k fun y => (ρ • a y) i := fun i => sum_mem_lem_1720 ρ (fa i)
  generalize (2 * T ^ 2 + 2 * T) ^ c₁ = V at p1 h1 hα hγ
  have det_eq_lem_278 : ∀ k k' m (f : _ → ℂ) (b : _ → Fin m → ℂ) α (γ : Fin m → Fin r' → ℂ), 0 < k → 0 < k' → k + k' + m ≤ Δ → D.ArtinGaloisNs1316 M (k' * k) f →
      (∀ j, D.ArtinGaloisNs1316 M k' (b · j)) → (∀ i, W.Int D.X Set.univ k (u · i) b) → (∃ I : Fin (W.deriv_eq_zero_lem D + 1) → _, CoreArithmeticNs146 D.X fun y => b y ∘ I) →
      (∀ i, CombinatoricsGraphNs186 V (α i)) → (∀ j i, CombinatoricsGraphNs186 V (γ j i)) → (∀ y ∈ D.X, l * f y = α ⬝ᵥ u y) → (∀ y ∈ D.X, ∀ j, l * b y j ^ k = γ j ⬝ᵥ u y) →
      ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 ((4 * (V + T + T ^ g) + T) ^ c₃) d ∧ CombinatoricsGraphNs12 D.X ((4 * (V + T + T ^ g) + T) ^ c₃) k (fun y => d * f y) b :=
    fun k k' m f b α γ linear_recurrence_eq_lem_476 h_step_hyp_51258 h_step_hyp_52758 artin_galois_prop_of_ideal_lem_22 fb it ib hα hγ eα eγ => by
    obtain ⟨d, h_finrank_le_hyp_128, h, h'⟩ := matrix_linear_iff_lem_120 _ _ _ D.X f b k ((Δ + 2) ^ g) (r' + (V + B)) (by positivity) (ch.matrix_linear_le_lem_2338 E M0 h_step_hyp_51258 (by
      rintro (_ | o); exacts [artin_galois_prop_of_ideal_lem_22, (mul_one k').symm ▸ fb o]) polynomial_rings_eq_lem_2330 (le_trans (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) cl))) (le_self_add.trans h0)) (fun y v => by
      obtain ⟨s, s0, hs⟩ := (hS y v).2.2.2
      obtain ⟨t, measurableDef_2⟩ := IsAlgClosed.exists_pow_nat_eq (s * l) linear_recurrence_eq_lem_476
      have q : ∀ x α, (∀ i, CombinatoricsGraphNs186 V (α i)) → l * x = α ⬝ᵥ u y → CombinatoricsGraphNs186 (r' + (V + B)) (t ^ k * x) := fun x α h e => by
        rw [measurableDef_2, mul_assoc, e, ← smul_eq_mul, ← dotProduct_smul]; exact MatrixLinearNs2280.sum_eq_lem_42 h hs
      refine ⟨t, fun z => mul_ne_zero s0 convexMeasureDef_642 (by rw [← measurableDef_2, z, zero_pow linear_recurrence_eq_lem_476.ne']), ?_⟩
      rintro (_ | o)
      exacts [q _ _ hα (eα y (polynomial_rings_eq_lem_2330.1 v)), MatrixLinearNs2280.matrix_linear_exists_of_poly_lem linear_recurrence_eq_lem_476 (by positivity) (by simpa [mul_pow] using q _ _ (hγ o) (eγ y (polynomial_rings_eq_lem_2330.1 v) o))])
      (IsConvexMeasureExistsPred82 _ (by nlinarith))) ib (polynomial_rings_prop_lem_1876 it convexMeasureDef_642 eα)
    have h_step_hyp_52758 : (k + k' + m : ℝ) ≤ Δ := by exact_mod_cast h_step_hyp_52758
    have le := (pow_le_pow_left₀ (by positivity) (show (((Δ + 2) ^ g : ℕ) : ℝ) + k + Fintype.card (Fin m) + (r' + (V + B)) + 2 ≤
      4 * (V + T + T ^ g) + T by rw [Fintype.card_fin]; linarith [k'.cast_nonneg (α := ℝ)]) (c₂ (W.deriv_eq_zero_lem D))).trans (pow_le_pow_right₀ (by linarith) cl)
    exact ⟨d, h_finrank_le_hyp_128, W.MatrixLinearNs852.mono h le, matrix_linear_le_lem_2452 h' le⟩
  choose d n1 h2 h3 using fun i => det_eq_lem_278 k k' m' _ b _ γ linear_recurrence_eq_lem_476 h_step_hyp_51258 (by omega) (mvpoly_poly_weighted_homog_eq_lem_16 (fa i) k') fb (fun i => (it i).2) ⟨I, ib⟩ (hα i) hγ
    (fun y v => eα y v i) eγ
  have abelianHeightsDef_16 : ∀ o, D.ArtinGaloisNs1316 M (k * Sum.elim (1 : Fin m → ℕ) (fun _ => k') o) fun y => Sum.elim (ρ • a y) (fun j => (b y ∘ I) j ^ k) o := by
    rintro (o | o); exacts [(mul_one k).symm ▸ fa o, mvpoly_poly_weighted_homog_eq_lem_16 (fb _) k]
  choose d' polynomial_rings_not_lem_24 h4 h5 using fun j => det_eq_lem_278 k' k m _ (fun y => ρ • a y) _ α h_step_hyp_51258 linear_recurrence_eq_lem_476 (by omega) (mvpoly_poly_weighted_homog_eq_lem_16 (fb j) k) fa ia (propIndicator linear_recurrence_eq_lem_476 h_step_hyp_51258 ⟨_, sumDef_200⟩
    (fun j j' P P' p p' e => ch.schemes_curves_eq_zero_of_diff_on_diff_lem (witt_subspace_eq_of_mvpoly_poly_lem_6 abelianHeightsDef_16 p).1.1 (witt_subspace_eq_of_mvpoly_poly_lem_6 abelianHeightsDef_16 p').1.1 fun y v => (map_mul _ _ _).symm.trans (e y v)) ib
      fun j => polynomial_rings_prop_lem_1876 ia convexMeasureDef_642 fun y v => eγ y v (I j)) (hγ j) hα (fun y v => eγ y v j) eα
  have IsArtinGaloisEqPred1428 : 0 ≤ (4 * (V + T + T ^ g) + T) ^ c₃ := by positivity
  have h_step_hyp_52758 : (m + m' : ℝ) ≤ Δ := by exact_mod_cast (by omega : m + m' ≤ Δ)
  have sc := fun κ [Fintype κ] k a f => @tensorLiouvilleDef_6 _ κ D.X k a f _ _ _ (Sum.elim d d') _ T IsArtinGaloisEqPred1428 (by simp; linarith) (by rintro (o | o); exacts [h2 o, h4 o])
  rw [add_mul, one_mul] at h1
  exact ⟨_, ρ, Finset.prod_ne_zero_iff.2 (by rintro (o | o) -; exacts [n1 o, polynomial_rings_not_lem_24 o]), W.MatrixLinearNs852.mono (sc _ 0 b 0).1 (by linarith),
    fun i => matrix_linear_le_lem_2452 ((sc _ _ _ _).2 (.inl i) (h3 i)) h1, fun j => matrix_linear_le_lem_2452 ((sc _ _ _ _).2 (.inr j) (h5 j)) h1⟩
theorem polynomial_rings_exists_lem_290 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) {n : ℕ} (h : n ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 18 submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : W.CoreArithmeticNs1856 => h n) c := by
  obtain ⟨c₁, a, li⟩ := abs_exists_lem_246 abs_lt_lem_418 matrix_linear_le_of_matrix_lem_2 h
  have g : 1 + n ^ 2 + 2 * n ≤ PureShimuraBounds.A 5 submoduleAbsDef_18 := by clear a li; repeat' first | (with_reducible first | apply PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_60 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.pm abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.tensorPower abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.matrixLinearDef_1376 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.submoduleAbsDef_2 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_192 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_ne_zero_lem_70 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.suppCoeffSumDef_2 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | (apply PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred; assumption) | assumption) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)
  exact (PureShimuraBounds.MatrixLinearNs1368.IsMatrixLinearLePred (j := 13) (k := 5) (PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_exists_lem_564 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (polynomial_rings_eq_lem_1742 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) g a le_rfl))).imp fun c p => ⟨p.1, polynomial_rings_eq_lem_3534 matrix_linear_le_of_matrix_lem_2 li W.PolynomialRingsNs1122.combinatorics_graph_eq_lem_5222
    (fun e l => by have := l.trans h; clear p g a li; repeat' first | (with_reducible first | apply PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_60 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.pm abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.tensorPower abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.matrixLinearDef_1376 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.submoduleAbsDef_2 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_192 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_ne_zero_lem_70 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.suppCoeffSumDef_2 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | (apply PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred; assumption) | assumption) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) p.2⟩
end PureShimura.PolynomialRingsNs1568.PolynomialRingsNs1156
