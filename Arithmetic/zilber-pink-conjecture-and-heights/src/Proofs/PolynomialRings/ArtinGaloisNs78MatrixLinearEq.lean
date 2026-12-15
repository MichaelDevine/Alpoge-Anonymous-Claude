import Proofs.PolynomialRings.ArtinGaloisNs78Det12
import Proofs.PolynomialRings.ArtinGaloisNs78SubmoduleEq242
import Proofs.MatrixLinear.ConvexMeasureNs386MvpolyPolyMem
import Proofs.MatrixLinear.MatrixLinearNs2150Indicator
import Proofs.MatrixLinear.MatrixLinearNs746MatrixLinearLe
import Proofs.CombinatoricsGraph.BAbsIff140

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix Complex MvPolynomial PureShimura MixedShimura MixedShimura.ConvexMeasureNs386 MixedShimura.S CoreArithmeticNs3622
open OptimalSubvarieties (co matrixLinearDef_1370 matrixMatrixDef_14)
open PureShimura.CombinatoricsGraphNs1064 (matrixMatrixDef_4)
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {e : CoreArithmeticNs40 D μ₀ r B 𝔲} {W : Set (B.P r)}

theorem matrix_linear_eq_lem_4970 (a : CoreArithmeticStruct268) (w : W ⊆ B.X r) (M : ℕ) (k) : CombinatoricsGraphNs1064 W fun z => co M z.1 k := fun _ _ Φ v h m =>
  (((a.b.hB1 g r).1 _ (w m.self_of_nhds).1).2.2.1 _).comp (f := fun v i j => (Φ v).1 i j)
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h (.inl (i, j)))
theorem polynomial_rings_eq_lem_3226 (y : CoreArithmeticStruct38) (w : W ⊆ B.X r) {f} (hf : B.D.ComplexAnalyticNs154 f) : CombinatoricsGraphNs1064 W fun z => f z.2 := fun _ _ Φ v h m =>
  let ⟨_, p, q⟩ := ((y.matrix_linear_eq_lem_3836 B.D).2.1 f hf).2.1
  ((p _ ⟨_, (w m.self_of_nhds).2, rfl⟩).comp (f := fun v => B.D.co B.D.y₀ (Φ v).2)
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 h (.inr i))).congr (m.mono fun _ m => (q _ (w m).2).symm)
def matrix_linear_le_lem_2338 (T : MatrixLinearNs2372.ArtinGaloisNs1088 (g + r)) : ℝ := ∑ p : Fin r × Fin r, |(matrixLinearDef_1370 T p.1 p.2).im|
theorem exp_norm_sum_exists_lem_2 (a : CoreArithmeticStruct268) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (fx : ArtinGaloisStruct624) (im : IsNormAbsSumExistsPred2) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) {q σ} (N : ArtinGaloisNs2462 e q σ) {b δ k : ℕ} (sr : MatrixLinearNs1250 e b) {Γ}
    {s : Finset (IsPolynomialRingsEqPred490 n ℚ)} {f : IsPolynomialRingsEqPred490 n ℚ → MatrixLinearNs718 D μ₀ → ℂ} (hf : ∀ χ ∈ s, AbelianHeightsNs252 δ χ ∧ IsForm D μ₀ Γ k χ (f χ)) : ∃ C c : ℝ, ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∃ F,
      IsFrame D μ₀ μ F ∧ ‖∑ χ ∈ s, f χ F‖ ≤ C * Real.exp (matrix_linear_le_lem_2338 (e.σ μ).1) ^ (8 * b * δ * b) ∧
        ‖schemesCurvesDef_666 σ (of F)‖ ^ 2 * (detDef_12 (e.σ μ).1 * matrixMatrixDef_4 B.D (e.σ μ).2 ^ q) = c := by
  have m₀ : μ₀ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨_, _, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, IsFrame D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! C hC using fun χ m => (hf χ m).2.bdd _ _ f1
  refine ⟨(∑ χ ∈ s, C χ) * Real.exp (matrix_linear_le_lem_2338 (e.σ μ₀).1) ^ (8 * b * δ * b), ‖schemesCurvesDef_666 σ (of F)‖ ^ 2 * (detDef_12 (e.σ μ₀).1 * matrixMatrixDef_4 B.D (e.σ μ₀).2 ^ q),
    fun μ m => ?_⟩
  obtain ⟨A, t, a1, a2, a3, -, polynomial_rings_le_lem_1056⟩ := (hi μ m).2
  obtain ⟨polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := polynomial_rings_le_lem_1056 F f1
  have c := (G D ℂ 2).smul_mem I (PolynomialRingsNs96 a2)
  have sh := MatrixLinearNs746.shift e a.G.f.val_fld_574 a.l.val_fld_388 a.l.val_fld_5166 artinGaloisDef_260 h₀ polynomial_rings_le_lem_1128.1 c
  rw [add_mulVec, one_mulVec, PureShimura.L.matrix_eq_lem_1910, MatrixLinearNs2150.polynomial_rings_le_lem_6 e a.l.val_fld_5166 polynomial_rings_le_lem_1128.1 a.l.val_fld_388 a.G.f.val_fld_574 c, neg_neg, ← a3] at sh
  obtain ⟨s1, s2, -, witt_subspace_eq_lem_2272⟩ := sh
  refine ⟨_, polynomial_rings_le_lem_1056, ?_, ?_⟩
  swap
  · erw [N.idx _ _ polynomial_rings_le_lem_1128 _ (neg_mem c), detDef_12, s1, s2]
    exact N.nm _ _ f1 _ (matrix_linear_eq_lem_110 a1) _ polynomial_rings_le_lem_1128.1 (by erw [mulVec_mulVec, mul_eq_one_comm.1 (MatrixLinearNs746.matrix_eq_lem_588 a1).2, one_mulVec])
  have p : ∀ T : MatrixLinearNs2372.ArtinGaloisNs1088 (g + r), 0 ≤ matrix_linear_le_lem_2338 T := fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p' : ∀ (T : MatrixLinearNs2372.ArtinGaloisNs1088 (g + r)) i j, |(matrixLinearDef_1370 T i j).im| ≤ matrix_linear_le_lem_2338 T := fun T i j =>
    Finset.single_le_sum (f := fun p : Fin r × Fin r => |(matrixLinearDef_1370 T p.1 p.2).im|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))
  have tb := sr.2.2.2 t a2 _ (add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)) fun i j => by
    have k : ∀ i j, |MatrixLinearNs746.artin_galois_le_lem_2234 (MatrixLinearNs746.convexMeasureDef_652 e ℝ t) i j| ≤ matrix_linear_le_lem_2338 (e.σ μ₀).1 + matrix_linear_le_lem_2338 (e.σ μ).1 := fun i j => by
      have u := congrArg Complex.im (congrFun₂ witt_subspace_eq_lem_2272 i j)
      have v := congrFun₂ (MatrixLinearNs746.matrix_linear_mem_lem_2748 e a.G.f.val_fld_574 a.l.val_fld_388 a.l.val_fld_5166 a1 m₀) i j
      rw [map_smul, show MatrixLinearNs746.convexMeasureDef_652 e ℂ (mvpoly_poly_eq_lem_10 t) = _ from (MatrixLinearNs746.matrix_eq_lem_2812 e ofRealHom.toAddMonoidHom t).symm] at u
      rw [show MatrixLinearNs746.artin_galois_le_lem_2234 (MatrixLinearNs746.convexMeasureDef_652 e ℝ t) i j = (matrixLinearDef_1370 (e.σ μ).1 i j).im - (matrixLinearDef_1370 (e.σ μ₀).1 i j).im by
        rw [u, ← show _ = (matrixLinearDef_1370 (e.σ μ₀).1 i j).im from v]; simp [MatrixLinearNs746.artin_galois_le_lem_2234, matrixMatrixDef_14]]
      exact (abs_sub _ _).trans ((add_le_add (p' _ i j) (p' _ i j)).trans_eq (add_comm _ _))
    rw [show ∑ l, _ = MatrixLinearNs746.convexMeasureDef_652 e ℝ t i j by simp [MatrixLinearNs746.convexMeasureDef_652, Fintype.linearCombination_apply, Matrix.sum_apply, mvpolyPolyMvpolyDef_106],
      MatrixLinearNs746.matrix_linear_le_lem_12.1 ((MatrixLinearNs746.matrix_mem_lem_236 e t).symm.trans ((congrArg _ a2).trans (map_smul _ _ _)))]
    have := add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)
    obtain ⟨i | i | i, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective j <;>
      simp [OptimalSubvarieties.linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, k, this]
  rw [mul_assoc, ← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ u => ?_)
  erw [(hf χ u).2.index _ (neg_mem c) _ _ polynomial_rings_le_lem_1128, norm_mul, mul_comm]
  refine mul_le_mul (hC χ u _ (matrix_linear_eq_lem_110 a1)) ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
    ((norm_nonneg _).trans (hC χ u _ a1))
  have S0 := add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)
  generalize matrix_linear_le_lem_2338 (e.σ μ₀).1 + matrix_linear_le_lem_2338 (e.σ μ).1 = S at tb S0
  rw [norm_mul, show ((8 * b * δ * b : ℕ) : ℝ) * S = 8 * (b * (δ * (b * S))) by push_cast; ring]
  have z : ∀ i, ‖MixedShimura.matrix_det_eq_lem_2 ℂ χ i * (-(I • mvpoly_poly_eq_lem_10 t)) i‖ ≤ δ * (b * S) := fun i => by
    rw [norm_mul]
    refine mul_le_mul ?_ (by simpa [mvpoly_poly_eq_lem_10] using tb i) (norm_nonneg _) δ.cast_nonneg
    rw [MixedShimura.matrix_det_eq_lem_2, norm_ratCast]
    exact_mod_cast PureShimuraBounds.B.abs_exists_lem_40 ((hf χ u).1 i)
  refine mul_le_mul (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_le_four]) ((norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => z i).trans ?_)) (norm_nonneg _) (by norm_num)
  rw [nsmul_eq_mul, Finset.card_fin]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 sr.1) (by positivity)

theorem artin_galois_le_lem_1608 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (fx : ArtinGaloisStruct624) (im : IsNormAbsSumExistsPred2) (norm_sum_eq_lem_28 : MatrixLinearNs2598) : DynamicalSetting := by
  intro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 abs_lt_lem_418 l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 sr fs sc lw sp δ F ⟨k, kl, s, f, linear_recurrence_eq_lem_96, f2⟩ μ₁ m₁ artinGaloisDef_144
  obtain ⟨q, σ, N⟩ := norm_sum_eq_lem_28 n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨f, hf, f2⟩ : ∃ f : IsPolynomialRingsEqPred490 n ℚ → MatrixLinearNs718 D μ₀ → ℂ, (∀ χ ∈ s, AbelianHeightsNs252 δ χ ∧ IsForm D μ₀ Γ k χ (f χ)) ∧
      ∀ μ F', IsFrame D μ₀ μ F' → (F μ = 0 ↔ ∑ χ ∈ s, f χ F' = 0) :=
    ⟨f, fun χ m => let ⟨u, v, _⟩ := linear_recurrence_eq_lem_96 χ m; ⟨u, v.1, v.2, v.3, v.4, v.5⟩, f2⟩
  obtain ⟨l, _, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨C₀, c₀, fb⟩ := exp_norm_sum_exists_lem_2 a artinGaloisDef_260 fx im h₀ N sr hf
  choose! F₁ f1 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 using fb
  have X : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, IsFrame D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * schemesCurvesDef_666 σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (OptimalSubvarieties.matrixLinearDef_1292 z.1, mvpoly_poly_eq_lem_10 z.2)))) ^ q * schemesCurvesDef_666 σ (of (F₁ (l (OptimalSubvarieties.matrixLinearDef_1292 z.1, mvpoly_poly_eq_lem_10 z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).2.wt μ F h u u0, ← Finset.sum_mul, u1, N.wt, show F₁ μ = (of F * u :) from u1]
    ring
  obtain ⟨k₁, linear_recurrence_eq_lem_486, h, h1, h2, C₁, h3⟩ := fs.submodule_mem_lem_284 _ (X _ m₁).1
  obtain ⟨⟨C₂, abelianHeightsDef_260⟩, C₃, complexAnalyticDef_38⟩ := And.intro fs.low sc.low
  obtain ⟨a2, ideal_zmod_eventually_lem, matrix_eq_zero_lem_168, ht⟩ := sc.artin_galois_prop_lem_1672
  have a1 := fs.law.1
  have n0 : ∀ z ∈ B.X r, co M z.1 ≠ 0 ∧ t z.2 ≠ 0 ∧ 𝒥 z.2 ≠ 0 := fun z m => ⟨fun o => (abelianHeightsDef_260 _ m.1).not_gt (by simp [o]),
    fun o => (complexAnalyticDef_38 _ m.2).not_gt (by simp [o, a2.ne']), fun o => (complexAnalyticDef_38 _ m.2).not_gt (by simp [o])⟩
  have n1 : ∀ z ∈ B.X r, artin_galois_exists_lem_240 (co M) t z ≠ 0 := fun z m => norm_pos_iff.1
    ((mul_pos (norm_pos_iff.2 (n0 z m).1) (norm_pos_iff.2 (n0 z m).2.1)).trans_le (norm_eq_lem_276 _ _))
  obtain ⟨c, c0⟩ := Function.ne_iff.1 (n1 _ (X _ m₁))
  replace c0 := mul_ne_zero_iff.1 c0
  have w : e.σ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ ⊆ B.X r := Set.image_subset_iff.2 X
  obtain ⟨N₀, MatrixLinearNs996⟩ : ∃ N, N = 8 * b * δ * b * (q * (a₁ * j)) := ⟨_, rfl⟩
  obtain ⟨d₁, d1⟩ : ∃ N, N = 2 * (k * a₁ * j) + k₁ * (r * r * N₀) := ⟨_, rfl⟩
  obtain ⟨d₂, d2⟩ : ∃ N, N = a₂ * (q * (k * a₁)) := ⟨_, rfl⟩
  refine ⟨d₁ + d₂ + 1, fun z => ψ z ^ (a₁ * j) / 𝒥 z.2 ^ (q * (k * a₁)) *
    (eval (co M z.1) h ^ (r * r * N₀) * (co M z.1 c.1 ^ (d₂ + 1) * t z.2 c.2 ^ (d₁ + 1))), Nat.succ_pos _, ?_, fun ι _ Φ v u m => ?_,
    ⟨?_, C₀ ^ (q * (a₁ * j)) * C₁ ^ (r * r * N₀) * √((c₀ * C₂) ^ (k * a₁ * j) * C₃ ^ (q * (k * a₁))), ?_⟩, ?_, fun μ m o => ?_⟩
  · have mvpoly_poly_eq_lem_1986 : ∀ {x i}, x ≤ b → CoreArithmeticNs1418.Le i (δ + b) x := fun h => .coreArithmeticDef_56 (h.trans le_add_self)
    have polynomial_rings_eq_lem_4406 : ∀ {x i}, x ≤ δ → CoreArithmeticNs1418.Le i (δ + b) x := fun h => .coreArithmeticDef_56 (h.trans le_self_add)
    have polynomial_rings_eq_lem_3516 : ∀ {i}, CoreArithmeticNs1418.Le (i + 1) (δ + b) q := ((mvpoly_poly_eq_lem_1986 sr.2.1).add .abelian_heights_le_lem_14).core_arithmetic_le_lem_78 N.le.2
    rw [d1, d2, MatrixLinearNs996]
    exact CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 (abs_lt_lem_418.mono le_add_self) (.add (.add (.add (.mul .abelian_heights_le_lem_14 (.mul (.mul (polynomial_rings_eq_lem_4406 kl) (mvpoly_poly_eq_lem_1986 l1)) (mvpoly_poly_eq_lem_1986 core_arithmetic_le_lem_1308))) (.mul (mvpoly_poly_eq_lem_1986 linear_recurrence_eq_lem_486) (.mul
      (.mul (mvpoly_poly_eq_lem_1986 sr.2.1) (mvpoly_poly_eq_lem_1986 sr.2.1)) (.mul (.mul (.mul (.mul .abelian_heights_le_lem_14 (mvpoly_poly_eq_lem_1986 le_rfl)) (polynomial_rings_eq_lem_4406 le_rfl)) (mvpoly_poly_eq_lem_1986 le_rfl)) (.mul polynomial_rings_eq_lem_3516 (.mul (mvpoly_poly_eq_lem_1986 l1) (mvpoly_poly_eq_lem_1986 core_arithmetic_le_lem_1308)))))))
        (.mul (mvpoly_poly_eq_lem_1986 sqrtNormIntegralDef) (.mul polynomial_rings_eq_lem_3516 (.mul (polynomial_rings_eq_lem_4406 kl) (mvpoly_poly_eq_lem_1986 l1))))) .abelian_heights_le_lem_14)
  · exact (((matrix_linear_eq_lem_4426 fx h₀ (fun χ m => (hf χ m).2) p u m).pow _).div ((polynomial_rings_eq_lem_3226 y w matrix_eq_zero_lem_168 ι Φ v u m).pow _)
      (pow_ne_zero _ (n0 _ (w m.self_of_nhds)).2.2)).mul (((OptimalSubvarieties.MatrixLinearNs1428.P.mvpoly_poly_eq_lem_680 (analyticAt_pi_iff.2 fun k => matrix_linear_eq_lem_4970 a w M k ι Φ v u m) h).pow _).mul
        (((matrix_linear_eq_lem_4970 a w M _ ι Φ v u m).pow _).mul ((polynomial_rings_eq_lem_3226 y w (ht _) ι Φ v u m).pow _)))
  · rintro _ ⟨μ, m, rfl⟩ _ ⟨μ', m', rfl⟩ s₀ o
    obtain ⟨γ, u, rfl⟩ := sp μ m μ' m' ⟨s₀, fun z => n1 _ (X _ m') (by rw [o, z, zero_smul]), o⟩
    obtain ⟨u0, β, u1, δ, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := lw γ u
    obtain ⟨v1, v2⟩ := N.law _ _ (f1 _ m') γ β δ (fs.law.2 β u1).1 (sc.law δ core_arithmetic_eq_lem_20322).1 wittMvpolyPolyDef_84 u4 μ m rfl
    obtain ⟨s₁, e1, e2⟩ := (fs.law.2 β u1).2 _ (X μ m).1
    obtain ⟨s₂, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := (sc.law δ core_arithmetic_eq_lem_20322).2 _ (X μ m).2
    have ConvexMeasureNs1902 := (n0 _ (X _ m')).2.2
    simp only [p _ _ (f1 _ m'), p _ _ ((matrix_linear_mem_lem_1144 u0 m).2 (f1 _ m'))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).2.inv γ u _ _ (f1 _ m'), ← v2]
    rw [v1] at o ConvexMeasureNs1902 ⊢
    obtain rfl : s₀ = s₁ * s₂ := smul_left_injective ℂ (n1 _ (X μ m)) (o.symm.trans (funext fun i => by
      simp only [artin_galois_exists_lem_240, matrix_linear_eq_lem_120, e1, matrix_linear_eq_lem_9940, Pi.smul_apply, smul_eq_mul]; ring))
    simp only [matrix_linear_eq_lem_120, e1, matrix_linear_eq_lem_9940, submodule_eq_lem_242 h1, Pi.smul_apply, smul_eq_mul] at ConvexMeasureNs1902 ⊢
    rw [← mul_assoc (_ ^ (d₁ + d₂ + 1)), ← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ ConvexMeasureNs1902) (pow_ne_zero _ (n0 _ (X μ m)).2.2)]
    have : ∀ A S d J x x' H U V : ℂ, s₁ ^ (2 * a₁) = d ^ a₁ → s₂ ^ a₂ * x' = J ^ j * x →
        (A ^ q * (S * d * J ^ q) ^ k) ^ (a₁ * j) * ((s₁ ^ k₁ * H) ^ (r * r * N₀) * ((s₁ * U) ^ (d₂ + 1) * (s₂ * V) ^ (d₁ + 1))) * x ^ (q * (k * a₁)) =
        (s₁ * s₂) ^ (d₁ + d₂ + 1) * (A ^ q * S ^ k) ^ (a₁ * j) * (H ^ (r * r * N₀) * (U ^ (d₂ + 1) * V ^ (d₁ + 1))) * x' ^ (q * (k * a₁)) :=
      fun A S d J x x' H U V e2 matrix_linear_eq_lem_662 => calc
        _ = (A ^ q * S ^ k) ^ (a₁ * j) * ((s₁ ^ k₁ * H) ^ (r * r * N₀) * ((s₁ * U) ^ (d₂ + 1) * (s₂ * V) ^ (d₁ + 1))) *
          ((d ^ a₁) ^ (k * j) * (J ^ j * x) ^ (q * (k * a₁))) := by ring
        _ = _ := by rw [← e2, ← matrix_linear_eq_lem_662, d1, d2]; ring
    exact this _ _ _ _ _ _ _ _ _ e2 matrix_linear_eq_lem_662
  · rintro _ ⟨μ, m, rfl⟩
    have x := X μ m
    have mvpoly_poly_eq_lem_1986 := abelian_heights_le_lem_14 (x := k * a₁) (norm_nonneg _) (norm_nonneg _) (norm_ne_zero_iff.2 (n0 _ x).2.2) (linear_recurrence_eq_lem_836 μ m) (abelianHeightsDef_260 _ x.1) (complexAnalyticDef_38 _ x.2)
    have polynomial_rings_eq_lem_4406 := pow_le_pow_left₀ (norm_nonneg _) (linear_recurrence_eq_lem_228 μ m) (q * (a₁ * j))
    have polynomial_rings_eq_lem_3516 := Finset.prod_le_prod₀ (s := .univ) (fun (p : Fin r × Fin r) _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun p _ => h3 _ x.1 p.1 p.2
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← matrix_linear_le_lem_2338, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at polynomial_rings_eq_lem_3516
    have polynomial_rings_exists_lem_690 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (co M (e.σ μ).1) c.1) (d₂ + 1))
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (t (e.σ μ).2) c.2) (d₁ + 1)) (by positivity) (by positivity)
    have core_arithmetic_le_lem_4402 := pow_le_pow_left₀ (by positivity) (norm_eq_lem_276 (co M (e.σ μ).1) (t (e.σ μ).2)) (d₁ + d₂ + 1)
    have p0 : 0 ≤ C₀ := le_of_mul_le_mul_right ((zero_mul _).trans_le ((norm_nonneg _).trans (linear_recurrence_eq_lem_228 μ m))) (pow_pos (Real.exp_pos _) _)
    have PolynomialRingsNs498 := norm_pos_iff.2 (n0 _ x).1
    rw [mul_pow, ← pow_mul (Real.exp _), ← MatrixLinearNs996] at polynomial_rings_eq_lem_4406
    simp only [p _ _ (f1 μ m), norm_mul, norm_div, norm_pow]
    generalize matrix_linear_le_lem_2338 (e.σ μ).1 = S, eval (co M (e.σ μ).1) h = H, schemesCurvesDef_666 σ (of (F₁ μ)) = V, ∑ χ ∈ s, f χ (F₁ μ) = φ at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 ⊢
    replace polynomial_rings_eq_lem_3516 := pow_le_pow_left₀ (by positivity) polynomial_rings_eq_lem_3516 N₀
    have p1 : 0 ≤ C₁ ^ (r * r * N₀) := le_of_mul_le_mul_right ((zero_mul _).trans_le (le_of_le_of_eq (le_trans (by positivity) polynomial_rings_eq_lem_3516)
      (by rw [← pow_mul, mul_pow]))) (pow_pos (pow_pos PolynomialRingsNs498 k₁) (r * r * N₀))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left core_arithmetic_le_lem_4402 (by positivity))
    refine le_of_eq_of_le ?_ ((mul_le_mul (mul_le_mul ((mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_4406 (pow_nonneg (norm_nonneg H) (r * r * N₀))).trans
      (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_3516 (pow_nonneg p0 (q * (a₁ * j)))))) mvpoly_poly_eq_lem_1986 (by positivity) ?_) polynomial_rings_exists_lem_690 (by positivity) ?_).trans_eq ?_)
    · ring
    · ring
    · rw [← pow_mul, mul_pow]; positivity
    · rw [← pow_mul, mul_pow C₁]; positivity
    · rw [d1, d2]; ring
  · simp [p _ _ (f1 _ m₁), ← f2 _ _ (f1 _ m₁), artinGaloisDef_144, N.ne _ _ (f1 _ m₁), (n0 _ (X _ m₁)).2.2, h2, c0.1, c0.2]
  · simp [p _ _ (f1 _ m), (f2 _ _ (f1 _ m)).1 o, N.le.1.ne', a1.ne', ideal_zmod_eventually_lem.ne']
end MixedShimuraBounds.ArtinGaloisNs78
