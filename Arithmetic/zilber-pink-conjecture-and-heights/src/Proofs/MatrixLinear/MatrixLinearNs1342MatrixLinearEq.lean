import Proofs.MatrixLinear.MatrixLinearNs1342CoreArithmeticNs2402
import Proofs.CoreArithmetic.MatrixLinearNs1342
import Proofs.MatrixLinear.MatrixLinearNs1342PolynomialRingsLe
import Proofs.MatrixLinear.MCoreArithmeticNs42
import Proofs.ArtinGalois.AArtinGaloisIff
import Proofs.MatrixLinear.UGaloisMem4

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1342
open Matrix Complex Finset Lie
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsPolynomialRingsNeZeroPred)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6 MatrixStruct80 ContainsSpecialLinear ArtinGaloisNs1596)
open LT.A (LinearRecurrenceNs94 polynomial_rings_eq_lem_2986 artin_galois_eq_lem_8808)
variable {n r : ℕ} {L : MatrixMatrixSumStruct n} {J : IsPolynomialRingsEqPred490 n ℝ} {E : CoreArithmeticNs2402} {A : Matrix (Fin r) (Fin r) ℤ}

theorem matrix_linear_eq_lem_7858 (P : MatrixLinearNs946 L J E A ⊤) (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (cm : CombinatoricsGraphNs366 E) (σ : LinearRecurrenceNs94) : IsAbsLePred64 A (P.μ σ) := by
  rintro _ ⟨i, m, o, rfl⟩
  have matrix_linear_iff_lem_120 := (LT.M.MatrixLinearNs1132.matrix_linear_iff_lem_120 P cm σ).2
  have k : ∀ (w : LT.M.G L) (c : ℂ), ad L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ w = (I * c) • w ↔ ⁅show LT.M.G L from (2 : ℂ) • mvpoly_poly_eq_lem_10 J, w⁆ = (c * (2 * I)) • w :=
    fun w c => (smul_right_injective (IsPolynomialRingsEqPred490 n ℂ) (two_ne_zero' ℂ)).eq_iff.symm.trans (Eq.congr
      ((smul_mulVec _ _ _).symm.trans (congrArg (· *ᵥ w) (PureShimura.L.matrix_linear_eq_zero_lem_1314 _ _).symm)) ((smul_smul _ _ _).trans (congrArg (· • w) (by ring))))
  obtain ⟨w, z, -, e⟩ : LT.M.MatrixLinearNs1740 (LT.M.G L) (show LT.M.G L from (2 : ℂ) • mvpoly_poly_eq_lem_10 J) (P.μ σ i * (2 * I)) A (fun i => σ ∘ P.e i)
      (fun i => σ ∘ P.f i) (P.μ σ) (A i) m := by
    induction o with
    | z => exact ⟨_, Top.U.MatrixLinearNs1132.matrix_linear_ne_zero_of_matrix_lem_2 P σ i, fun j => (matrix_linear_iff_lem_120.he i j).trans (by rw [zero_vecMul, sub_zero]; exact (Int.cast_smul_eq_zsmul ℂ (A i j) (σ ∘ P.e i)).symm),
        ((k _ _).1 (P.matrix_linear_eq_lem_5466 σ i)).trans (by simp)⟩
    | s m j _ ih => exact ih.s matrix_linear_iff_lem_120 P.matrix_linear_le_lem_378.1.two (Top.U.MatrixLinearNs1132.matrix_linear_ne_zero_of_matrix_lem_2 P σ) (fun i => ⟨(k _ _).1 (P.matrix_linear_eq_lem_5466 σ i),
        neg_mul (P.μ σ i : ℂ) _ ▸ (k _ _).1 (mul_neg I (P.μ σ i : ℂ) ▸ LT.M.MatrixLinearNs1132.coreArithmeticDef_20 P cm σ i)⟩) j
  rw [← sub_mul, ← k, ← Int.cast_sub] at e
  rw [sub_dotProduct, single_dotProduct, one_mul]
  generalize P.μ σ i - m ⬝ᵥ P.μ σ = t at e
  change IsPolynomialRingsEqPred490 n ℂ at w
  replace e : ad L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ w = (I * t) • w := e
  have b := congrArg (· *ᵥ w) (PureShimura.L.matrix_linear_eq_lem_2648 matrix_eq_zero_lem_168)
  simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at b
  have d : ((t * ((t - 1) * (t + 1)) : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination I * smul_left_injective ℂ z b - ((t : ℂ) ^ 3 * (I * I - 1) + t) * I_mul_I
  simp only [Int.cast_eq_zero, mul_eq_zero] at d
  exact abs_le.2 (by omega)
theorem det_eq_lem_278 (cm : CombinatoricsGraphNs366 E) : ∃ p : LinearRecurrenceNs94 → Prop, ∀ σ τ : LinearRecurrenceNs94, ((∀ x ∈ E, τ x = σ x) → (p τ ↔ p σ)) ∧
    ((∀ x ∈ E, τ x = star (σ x)) → (p τ ↔ ¬ p σ)) := by
  obtain ⟨a, m, z⟩ := cm.2.1
  refine ⟨fun σ => 0 < (σ a).im, fun σ τ => ⟨fun h => by simp only [h a m], fun h => ?_⟩⟩
  have : (σ a).im ≠ 0 := fun e => z (conj_eq_iff_im.1 (σ.injective ((cm.2.2 σ a m).2.trans (conj_eq_iff_im.2 e))))
  simp [h a m, this.le_iff_lt]
def convexMeasureDef_866 (P : MatrixLinearNs946 L J E A ⊤) (e : Fin r ≃ Fin r) : MatrixLinearNs946 L J E (A.submatrix e e) ⊤ :=
  ⟨P.e ∘ e, P.f ∘ e, P.c ∘ e, fun σ => P.μ σ ∘ e, ⟨⟨fun i => P.matrix_linear_le_lem_378.1.two _, fun i j h => P.matrix_linear_le_lem_378.1.neg _ _ (e.injective.ne h),
    let ⟨d, a, b⟩ := P.matrix_linear_le_lem_378.1.pos; ⟨d ∘ e, fun i => a _, (congrArg PosDef (Matrix.ext fun i j => by simp)).mp (b.submatrix e.injective)⟩,
    fun S a b => Set.eq_univ_of_forall fun i => e.injective.mem_set_image.1 ((P.matrix_linear_le_lem_378.1.con (e '' S) (a.image e)
      (Set.forall_mem_image.2 fun i m => e.surjective.forall.2 fun j z => ⟨j, b i m j z, rfl⟩)).ge trivial)⟩, P.matrix_linear_le_lem_378.2⟩,
    fun i => P.mem _, fun i j => (P.rel _ _).imp_right fun h k => h (e.injective.ne k), fun σ i => P.matrix_linear_eq_lem_5466 σ _,
    fun σ i j => P.tor σ _ _, ⟨⟨P.gen.1.1, fun σ i => P.gen.1.2 σ _⟩, fun _ h => P.gen.2 ⟨h.1, fun σ =>
      e.surjective.forall.2 (h.2 σ)⟩⟩, fun W a b σ i j => P.polyIdealPrimeDef W a (e.surjective.forall.2 b) σ _ _⟩
theorem IsSumEqZeroPred6 (mv : PolynomialRingsStruct36) (tb : IsSubmoduleMatrixExistsPred) {D : PolynomialRingsNs280} (a : IsPolynomialRingsNeZeroPred D) (b : ArtinGaloisNs1596 D) : ∃ J ∈ D.X, ∃ (E : CoreArithmeticNs2402) (r : ℕ)
    (A : Matrix (Fin r) (Fin r) ℤ) (P : MatrixLinearNs946 D.L J E A ⊤), CombinatoricsGraphNs366 E ∧ P.Full ∧ AbelianHeightsNs136 A (Set.range P.μ) := by
  classical
  obtain ⟨J, x, E, r, A, P, cm, F, IsMatrixSumEqPred2, r2⟩ := b
  have x' := connectedComponentIn_subset _ _ x
  have coreArithmeticDef_1180 : D.X = matrix_linear_prop_of_mvpoly_poly_lem_2 D.L J := connectedComponentIn_eq x
  obtain ⟨p, hp⟩ := det_eq_lem_278 cm
  have matrix_linear_eq_lem_8260 : ∀ σ, ¬ p σ → -P.μ σ ∈ P.μ '' {σ | p σ} := fun σ h =>
    ⟨σ.trans LT.A.val_lt_lem_128, ((hp σ _).2 fun _ _ => rfl).2 h, artin_galois_eq_lem_8808 P fun _ _ => rfl⟩
  obtain ⟨σ, z⟩ := Top.U.matrix_linear_exists_lem_1004 P x' fun z => a.1 (by
    obtain ⟨Y, -, -, e⟩ := (L.matrix_linear_eq_lem_10916 _ _ J x').2.2.2.2.2.1 _ (coreArithmeticDef_1180.le (mem_connectedComponentIn D.mem))
    rw [e, z, mulVec_zero])
  obtain ⟨e, f, h, t⟩ := tb r A (P.μ '' {σ | p σ}) P.matrix_linear_le_lem_378.1 IsMatrixSumEqPred2 r2 (Set.forall_mem_image.2 fun σ _ => matrix_linear_eq_lem_7858 P x' cm σ)
    ((em (p σ)).elim (fun k => ⟨_, ⟨σ, k, rfl⟩, z⟩) fun k => ⟨_, matrix_linear_eq_lem_8260 σ k, neg_ne_zero.2 z⟩)
  obtain ⟨J', y, P', F', m⟩ := mv _ _ J x' E r _ (convexMeasureDef_866 P e) cm (fun σ => (F σ).imp_right fun h i j => h _ _)
    (fun σ => if p σ then f (P.μ σ) else -f (-P.μ σ)) (fun σ => by
      split_ifs with k
      exacts [h _ ⟨σ, k, rfl⟩, (congrArg (IsMatrixLinearExistsPred280 _ · _) (neg_neg _)).mp (Top.U.core_arithmetic_eq_lem_12706 (h _ (matrix_linear_eq_lem_8260 σ k)))]) fun σ τ k => by
      by_cases q : p σ <;> simp [(hp σ τ).2 k, q, artin_galois_eq_lem_8808 P k]
  refine ⟨J', coreArithmeticDef_1180.ge y, E, r, _, P', cm, F', m ▸ t.pm ?_ (Set.forall_mem_range.2 fun σ => ?_)⟩
  · rintro _ ⟨_, ⟨σ, k, rfl⟩, rfl⟩
    exact ⟨σ, if_pos k⟩
  · split_ifs with k
    exacts [.inl ⟨_, ⟨σ, k, rfl⟩, rfl⟩, .inr ⟨_, matrix_linear_eq_lem_8260 σ k, (neg_neg _).symm⟩]
theorem sum_eq_lem_1332 {D : PolynomialRingsNs280} {m : ℕ} {ϱ : Fin D.n → CoreArithmeticNs1920 m ℚ} {q : ℚ} (h : ∀ x, (matrix_linear_eq_lem_5424 ϱ x * matrix_linear_eq_lem_5424 ϱ x).trace = q * (x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ x))
    (v : IsPolynomialRingsEqPred490 D.n ℝ) : ((∑ k, v k • artin_galois_iff_lem_86 (ϱ k)) ^ 2).trace = q * (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) := ofReal_injective (by
  rw [ofReal_mul, LT.A.matrix_inj_exists_lem_10, ofReal_ratCast, ← h]
  simp [sq, trace, mul_apply, matrix_linear_eq_lem_5424, polynomial_rings_eq_of_matrix_lem_166, artin_galois_iff_lem_86, mvpoly_poly_eq_lem_10, Matrix.sum_apply])

theorem matrix_linear_eq_lem_5930 : IsMatrixLinearEqPred1352 := by
  intro mv tb lv IsAbsExistsPred256 psi polynomial_rings_exists_lem_154 cut sub matrix_linear_eq_lem_11710 core_arithmetic_prop_lem_290 gen threeSiteGhzOrWittVar D h_step_hyp_36044 derivDef_20 coeffDef_22
  classical
  obtain ⟨J, matrix_eq_zero_lem_168, E, r, A, P, cm, F, ϖ, s, col, I', β₀, π, t⟩ := IsSumEqZeroPred6 mv tb h_step_hyp_36044 coeffDef_22
  obtain ⟨p, hp⟩ := det_eq_lem_278 cm
  choose! N hN using fun μ m => (t.mu μ m).2
  obtain ⟨n, n1, polynomial_rings_not_lem_24⟩ : ∃ n : LinearRecurrenceNs94 → ℤ, (∀ σ τ : LinearRecurrenceNs94, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) →
      n τ = -n σ - 1)) ∧ ∀ i σ, ∀ q ∈ CoreArithmeticNs3786 s (I' i) (π i), q.1 ⬝ᵥ P.μ σ = n σ ∨ q.1 ⬝ᵥ P.μ σ = n σ + 1 := by
    refine ⟨fun σ => if p σ then N (P.μ σ) else -N (-P.μ σ) - 1, fun σ τ => ⟨fun k => by simp only [(hp σ τ).1 k, polynomial_rings_eq_lem_2986 P k],
      fun k => by by_cases q : p σ <;> simp [(hp σ τ).2 k, q, artin_galois_eq_lem_8808 P k]⟩, fun i σ q m => ?_⟩
    have a := hN _ ⟨σ, rfl⟩ i q q.2 (mem_filter.1 m).2
    have b := hN _ ⟨σ.trans LT.A.val_lt_lem_128, artin_galois_eq_lem_8808 P (σ := σ) fun _ _ => rfl⟩ i q q.2 (mem_filter.1 m).2
    rw [dotProduct_neg] at b
    dsimp only
    omega
  obtain ⟨η, hη, ρ, m, β, ϱ, ψ, a, z, M⟩ := polynomial_rings_exists_lem_154 D J E r A P ϖ s col n matrix_eq_zero_lem_168 cm F t.ws n1
  have IsMvpolyPolyCardExistsPred10 := fun σ => (t.mu _ ⟨σ, rfl⟩).1
  obtain ⟨-, -, l1, sqrtNormIntegralDef⟩ := lv r A ϖ s col E η P.μ t.ws hη IsMvpolyPolyCardExistsPred10
  replace IsAbsExistsPred256 := IsAbsExistsPred256 r A ϖ s col E η P.μ t.ws hη IsMvpolyPolyCardExistsPred10
  replace psi := psi r A ϖ s col E η P.μ t.ws hη IsMvpolyPolyCardExistsPred10
  let h := fun p : s => ∏ i, (η i : ℂ) ^ p.1 i
  let ν := fun σ (p : s) => p.1 ⬝ᵥ P.μ σ
  have two : ∀ ρ (β : Matrix s (Fin m) ℂ) (K K' : CombinatoricsGraphNs978 s), MatrixLinearNs1644 J E h ν (complexAnalyticDef_6 A ϖ s col univ) ρ β ϱ ψ a z n →
      IsPolynomialRingsEqZeroPred E h ν (complexAnalyticDef_6 A ϖ s col univ) K K' → ∀ i, MatrixLinearNs1644 J E h ν (complexAnalyticDef_6 A ϖ s col univ) (![ρ, val_lt_lem_128 ρ K K'] i) (![β, K' * β] i) ϱ ψ a z n :=
    fun ρ β K K' M o => Fin.forall_fin_two.2 ⟨M, (matrix_linear_eq_lem_11710 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M).1 K K' o⟩
  obtain ⟨K, K', linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := IsAbsExistsPred256 univ I' β₀ π t.matrix_linear_le_lem_368
  obtain ⟨τ, c, a0, a1⟩ := (cut _ _ _ _ _ _ _ _ M.separable_eq_lem_16.1).2 _ _ K K' (fun i => (sqrtNormIntegralDef _ _ _ t.matrix_linear_le_lem_368 i (π i)).1) (linear_recurrence_eq_lem_486 _ subset_rfl) linear_recurrence_eq_lem_320 h_step_hyp_36044 derivDef_20 coeffDef_22
  have ArtinGaloisNs2070 := two ρ β K K' M (linear_recurrence_eq_lem_486 _ subset_rfl)
  have ad : ∀ i, MatrixLinearNs2008 (![ρ, val_lt_lem_128 ρ K K'] i) (absMeasurableDef (CoreArithmeticNs3786 s (I' i) (π i))) (τ i) := Fin.forall_fin_two.2 ⟨a0, a1⟩
  choose e he using fun i => (matrix_linear_eq_lem_11710 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ArtinGaloisNs2070 i)).2.1 (idealSumDef (CoreArithmeticNs3786 s (I' i) (π i))) fun p q => by
    rw [idealSumDef, diagonal_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  obtain ⟨o, N₀, MatrixLinearNs996, ho⟩ := t.pr
  have p1 := fun i => core_arithmetic_prop_lem_290 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ArtinGaloisNs2070 i) _ _ _ _ N₀ _ (sqrtNormIntegralDef _ _ _ t.matrix_linear_le_lem_368 i (π i)).1 (ad i) (c.inv i).1
    (c.inv i).2.2.2 (he i) (l1 _) (polynomial_rings_not_lem_24 i) ((ho i).2 ▸ (sqrtNormIntegralDef _ _ _ t.matrix_linear_le_lem_368 i (π i)).2 o (ho i).1)
  obtain ⟨-, -, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := matrix_linear_eq_lem_11710 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M
  obtain ⟨g1, g2⟩ := gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ K K' τ e (linear_recurrence_eq_lem_486 _ subset_rfl) (linear_recurrence_eq_lem_844 col t) a0 a1 (he 0) (he 1)
  obtain ⟨q, q0, hq⟩ := M.matrix_linear_mem_lem_2370
  have WittSubspaceWeightNs10 : 0 < #{m ∈ s | wt A ϖ m o = 1} := card_pos.2 ((t.ws.tot_deg_le_lem_164 o).imp fun _ => mem_filter.2)
  generalize #{m ∈ s | wt A ϖ m o = 1} = N' at p1 WittSubspaceWeightNs10
  have pr : 0 < q * N₀ / N' ∧ ∀ i, ∀ y ∈ D.X, coreArithmeticDef_224 (τ i) y = y → ∀ v ∈ D.pp y, coreArithmeticDef_224 (τ i) v = v →
      ((∑ k, v k • artin_galois_iff_lem_86 (ϱ k)) ^ 2 * artin_galois_iff_lem_86 (e i)).trace = (q * N₀ / N' : ℚ) * (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) := ⟨by positivity, fun i y u1 core_arithmetic_eq_lem_20322 v wittMvpolyPolyDef_84 u4 => by
    rw [eq_div_of_mul_eq (by positivity) (((p1 i).2.2 y u1 core_arithmetic_eq_lem_20322).2 v wittMvpolyPolyDef_84 u4), sum_eq_lem_1332 hq]
    push_cast
    ring⟩
  refine ⟨J, τ, m, ϱ, ψ, a, z, e, ⟨c, ⟨⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, fun i => ⟨(c.inv i).1, (c.inv i).2.1, (c.inv i).2.2.1, (p1 i).1⟩, fun i y u v =>
    ((p1 i).2.2 y u v).1, ⟨_, Rat.cast_pos.2 pr.1, pr.2⟩, g1.1, g1.2, J, matrix_eq_zero_lem_168, fun i => (c.inv i).2.2.2, c.tr⟩, matrix_linear_ne_zero_lem_334⟩, core_arithmetic_exists_lem_1208,
    fun i => (p1 i).2.1, g2, fun i => ?_⟩, polynomial_rings_eq_lem_2634, _, pr⟩
  have lv := (sqrtNormIntegralDef _ _ _ t.matrix_linear_le_lem_368 i (π i)).1
  obtain ⟨H, φ, c₀, J', s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, R⟩ := sub _ _ _ _ _ _ _ _ (ArtinGaloisNs2070 i).separable_eq_lem_16.1 _ _ _ lv (ad i) (c.inv i).1 (c.inv i).2.2.2 derivDef_20
  obtain ⟨k, g, β', t1, t2⟩ := t.sum_eq_lem_2258 i
  obtain ⟨G, G', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -⟩ := IsAbsExistsPred256 _ _ β' 0 t1
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := cut _ _ _ _ _ _ _ _ R
  obtain ⟨τ', c', matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := core_arithmetic_eq_lem_20322 _ _ G G' (fun j => (sqrtNormIntegralDef _ _ _ t1 j 0).1) (linear_recurrence_eq_lem_486 _ subset_rfl) linear_recurrence_eq_lem_320 s1.hom.1 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180
  obtain ⟨U', un⟩ := psi _ _ _ g t2 (t1.sub 0).2
  have M' := two _ _ G G' (ArtinGaloisNs2070 i) (linear_recurrence_eq_lem_486 _ (subset_univ _))
  have matrix_linear_eq_zero_lem_1192 := he i
  generalize ![ρ, val_lt_lem_128 ρ K K'] i = ρ at M' R u1 matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986
  generalize ![β, K' * β] i = β at M' matrix_linear_eq_zero_lem_1192
  have all : ∀ j, ArtinGaloisNs912 H J' E h ν (complexAnalyticDef_6 A ϖ s col (I' i)) (![ρ, val_lt_lem_128 ρ G G'] j ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 φ).mulVecLin) ∧ MatrixLinearNs2008 (![ρ, val_lt_lem_128 ρ G G'] j ∘ₗ
      (polynomial_rings_eq_of_matrix_lem_166 φ).mulVecLin) (absMeasurableDef (CoreArithmeticNs3786 s (univ.image g) 0)) (τ' j) ∧ ArtinGaloisNs3170 (![β, G' * β] j) (idealSumDef (CoreArithmeticNs3786 s (I' i) (π i))) (e i) := by
    refine Fin.forall_fin_two.2 ⟨⟨R, matrix_linear_eq_lem_4104, matrix_linear_eq_zero_lem_1192⟩, u1 G G' (linear_recurrence_eq_lem_486 _ subset_rfl), mvpoly_poly_eq_lem_1986, ?_⟩
    have core_arithmetic_le_lem_4728 := (linear_recurrence_eq_lem_486 _ subset_rfl).inv.1
    show G' * β * polynomial_rings_eq_of_matrix_lem_166 (e i) = idealSumDef (CoreArithmeticNs3786 s (I' i) (π i)) * (G' * β)
    rw [Matrix.mul_assoc, show β * polynomial_rings_eq_of_matrix_lem_166 (e i) = _ from matrix_linear_eq_zero_lem_1192, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_one (G' * _), ← core_arithmetic_le_lem_4728, ← mul_assoc, mul_assoc G', linear_recurrence_eq_lem_500 _ lv.matrix_linear_le_lem_2338.2.2, ← mul_assoc,
      mul_eq_one_comm.1 core_arithmetic_le_lem_4728, one_mul]
  refine ⟨H, φ, c₀, J', τ', s1, c', fun j => ?_⟩
  obtain ⟨R', b, r'⟩ := all j
  obtain ⟨H', φ', c₁, val_fld_1388, v1, -, -, -, R''⟩ := sub _ _ _ _ _ _ _ _ R' _ _ _ (sqrtNormIntegralDef _ _ _ t1 j 0).1 b (c'.inv j).1 (c'.inv j).2.2.2 witt_subspace_eq_lem_2272
  obtain ⟨e', abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := threeSiteGhzOrWittVar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (M' j) H H' φ (φ * φ') J' val_fld_1388 _ _ _ U' (e i) R' (by
    rwa [show polynomial_rings_eq_of_matrix_lem_166 (φ * φ') = polynomial_rings_eq_of_matrix_lem_166 φ * polynomial_rings_eq_of_matrix_lem_166 φ' from Matrix.map_mul (f := Rat.castHom ℂ), mulVecLin_mul]) un r'
  exact ⟨H', φ', c₁, e', v1, abelianHeightsDef_260, complexAnalyticDef_38, s2.symm ▸ complexAnalyticDef_128⟩

end PureShimura.MatrixLinearNs1342
