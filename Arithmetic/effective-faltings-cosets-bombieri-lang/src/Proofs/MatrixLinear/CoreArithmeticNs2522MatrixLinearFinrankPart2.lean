import Proofs.ArtinGalois.CoreArithmeticNs2522SumProdNePart2
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixSurj

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Module NumberField Height MvPolynomial

variable {K : schemesCurvesDef_174} [NumberField K] {A : SchemesCurvesStruct128 K} {e : ArtinGaloisStruct462 →+* ℂ} {g k m n B : ℕ}
    {F : SchemesCurvesNs684 A e g}
  {X : CombinatoricsGraphNs30 g k (SchemesCurvesGaloisNs2 A (e.comp (algebraMap K ArtinGaloisStruct462))) (schemesCurvesDef_498 (e '' K))} {ω c : ℂ}

theorem matrix_linear_prop_of_finrank_lem_10 (frames : IsSchemesCurvesExistsPred94) (linear : SchemesCurvesNs18)
    (convex_measure_prop_lem_264 : IsArtinGaloisIffPred42)
    (IsConvexMeasureLePred50 : IsSubmoduleMemPred6) (cover : F.AbelianHeightsNs8 X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n)
      (hK : finrank ℚ K ≤ n)
    (polynomial_rings_eq_zero_of_inj_lem_4 : ∀ z ∈ K, IsPrimeLtPred12 n z) (good : IsArtinGaloisLePred30 g n A) (c₀ : c ≠ 0)
      (h : X.CombinatoricsGraphNs2 (abelianHeightsDef_582 g k) B ω)
    (low : ∀ b, X.MatrixLinearNs2268 (abelianHeightsDef_582 g k) B (c • X.matrix_linear_prop_lem_16 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (abelianHeightsDef_582 g k • x) = 0 → σ (c * X.matrix_linear_prop_lem_16 b x) = c * X.matrix_linear_prop_lem_16 b x)
    (hD : IsAbelianHeightsNeZeroPred42 b n k B + n * B * (2 * abelianHeightsDef_582 b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : ArtinGaloisNs2698 g k m, C.CoreArithmeticModelNs K n ∧
      C.ConvexMeasurePermNs ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.ArtinGaloisNs138 A ∧ (∀ a, X.map (wittSubspaceDef_170 (coreArithmeticDef_2590 a)) = 0 → a ∈ C.classes) ∧
        ∀ l a, core_arithmetic_nonempty_lem (16 * k) X.Ω (core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k) (coreArithmeticDef_2590 l)) a = c⁻¹ * e
          (C.table l a) := by
  have k₀ := X.ne_zero
  have M₀ : abelianHeightsDef_582 g k ≠ 0 := by
    unfold abelianHeightsDef_582 wittSubspaceDef_174
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    CombinatoricsGraphNs30.matrix_linear_prop_lem_998 M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.matrix_linear_exists_lem_94
  obtain ⟨A', ch, iso, origin, points⟩ :=
    abelian_heights_exists_lem_34 frames linear cover s model fun i => (hψ i).core_arithmetic_prop_lem_1492
  have zero : X.map (abelianHeightsDef_582 g k • 0) = 0 := by simp
  choose o ho using fun i =>
    abelian_heights_mem_lem_104 (K := K) e ((hψ i).low 0 zero).polynomial_rings_eq_lem_8 fun σ => by
    simpa using s.matrix_linear_eq_lem_2868 σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := abelian_heights_le_lem_1034 (N := 16 * k) (by omega) hg
  have T₀ : artinGaloisDef_112 g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (abelianHeightsDef_582 g k • core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k) l) = 0 := by
    rw [core_arithmetic_eq_lem_118, show abelianHeightsDef_582 g k = k * artinGaloisDef_112 g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (artinGaloisDef_112 g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀),
        X.exponent]
  obtain ⟨L₀, _, -, convexMeasureDef_172, mem⟩ := finrank_exists_of_ncard_lem e h.low.polynomial_rings_eq_lem_8 h.orbit
  obtain ⟨L, _, le, deg, table⟩ :=
    X.abs_le_lem_1108 (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).polynomial_rings_eq_lem_8 fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).polynomial_rings_eq_lem_8 fun σ q =>
    ((s.matrix_linear_eq_lem_2868 σ i).core_arithmetic_eq_lem_7988 M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.mvpoly_poly_exists_lem_122 M₀ dvd_rfl h hψ
  have t0 : core_arithmetic_eq_lem_118 (ν := Fin g) (artinGaloisDef_112 g k) 0 = 0 := by ext <;> simp [core_arithmetic_eq_lem_118, wittSubspaceDef_170]
  have matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (a : CoreArithmeticStruct10 (Fin g) 8) (a') (q : coreArithmeticDef_2590 a' = (2 * k) • coreArithmeticDef_2590 a) :
    e (w 0 a') = c * matrixMatrixDef_44 8 X.Ω a := by
    have : matrixDef_680 a' = matrixDef_680 a := by
      rw [core_arithmetic_eq_lem_22874, core_arithmetic_eq_lem_22874, q,
        ← natCast_zsmul, core_arithmetic_eq_zero_lem_986, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, witt_subspace_eq_lem_3402 X.absDef_314, complex_analytic_prop_lem_48, wittSubspaceDef_82, matrix_linear_ne_zero_lem_794,
      matrixMatrixDef_44, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : CoreArithmeticStruct10 (Fin g) 8 =>
    (⟨_, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [coreArithmeticDef_2590])⟩ : ∃ y, e y = c * matrixMatrixDef_44 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : CoreArithmeticStruct10 (Fin g) (16 * k * artinGaloisDef_112 g k) =>
    core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k) (coreArithmeticDef_2590 l)
  have col (a) (d : TorusFourierNs6 X.map.ker ((16 : ℝ) • matrixDef_680 a)) :
    (e ∘ fun l => w (coreArithmeticDef_2590 l) a) = c • R (X.matrix_linear_prop_lem_16 a) :=
    funext fun l => (w₂ _ _).trans (by
      rw [witt_subspace_eq_lem_3402 X.absDef_314, CombinatoricsGraphNs30.matrix_linear_prop_lem_16, ite_eq_left d]; rfl)
  have val (i) : (e ∘ fun l => v i (coreArithmeticDef_2590 l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → ArtinGaloisStruct462) (z : Fin m → ArtinGaloisStruct462) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : PolynomialRingsRepresentsNs e y (matrixMatrixDef_44 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : CoreArithmeticStruct10 (Fin g) (16 * k * artinGaloisDef_112 g k)) (a : CoreArithmeticStruct10 (Fin g) k)
    (ha : X.map (wittSubspaceDef_170 (coreArithmeticDef_2590 a)) = 0) (t)
      (q : coreArithmeticDef_2590 l = (4 * artinGaloisDef_112 g k) • (coreArithmeticDef_2590 a + k • t)) (i j)
        (γ : primeDef_36 K)
      (p : ∀ P : SchemesCurvesStruct194 A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (coreArithmeticDef_2590 l) / v j (coreArithmeticDef_2590 l)) = v i (coreArithmeticDef_2590 l) / v j
        (coreArithmeticDef_2590 l) := by
    have z (i) := cover.finrank_abs_zmod_ne_zero_lem (s.matrix_linear_eq_lem_2868 · i) (x := wittSubspaceDef_170 (coreArithmeticDef_2590 a + k • t)) (by
      rw [core_arithmetic_lt_lem_298, ← natCast_zsmul, core_arithmetic_eq_zero_lem_986, Int.cast_natCast,
        Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (coreArithmeticDef_2590 l)).trans (congrArg _ (by
        rw [q, core_arithmetic_eq_lem_118, ← natCast_zsmul, core_arithmetic_eq_zero_lem_986, smul_smul,
          ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (wittSubspaceDef_170 (coreArithmeticDef_2590 a)) = 0}, fun l => w (coreArithmeticDef_2590 l), y,
    fun i l => v i (coreArithmeticDef_2590 l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [wittSubspaceDef_170, coreArithmeticDef_2590])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.absDef_314, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_,
        fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((convex_measure_prop_lem_264 K A e g F _ k n y hn k₀ cover.abelian_heights_eq_lem_2338 rep).1 good).1, fun l a ha t q i j =>
        abelian_heights_prop_lem_610 hn polynomial_rings_eq_zero_of_inj_lem_4 good.2 (fix l a ha t q i j)⟩, ?_, ?_, fun _ ha => ha,
      fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩
  · rintro _ ⟨i, rfl⟩
    refine submodule_mem_lem_432 e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (IsConvexMeasureLePred50 _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : TorusFourierNs6 X.map.ker ((16 : ℝ) • matrixDef_680 a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.abelian_heights_eq_zero_lem_90 a).1 d, rfl⟩, col a d⟩))
    · rw [CombinatoricsGraphNs30.matrix_linear_prop_lem_16, ite_eq_right d]
      exact zero_mem _
  · rintro _ ⟨a, d, rfl⟩
    refine submodule_mem_lem_432 e (col a ((X.abelian_heights_eq_zero_lem_90 a).2 d) ▸ Submodule.smul_mem _ _
      (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (s.matrix_linear_eq_zero_of_matrix_sum_lem a))))
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, val i⟩
  · have hom : (∑ μ, C (e (u μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial _ ℂ).IsHomogeneous _ :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul
        (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := AbelianHeightsNs520.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).matrix_linear_iff_lem_10) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.matrix_linear_eq_zero_of_card_lem_4 X.absDef_314 (.mul_right (by decide) _) T₀ (by
      simp [artinGaloisDef_112]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have matrix_linear_mem_of_mvpoly_poly_lem_134 : (m ^ wittSubspaceDef_174 g (16 * k)) ^ 2 *
      (abelianHeightsDef_662 B (wittSubspaceDef_174 g (16 * k) * abelianHeightsDef_662 B B) + 1) *
        finrank ℚ K ≤ IsAbelianHeightsNeZeroPred42 b n k B := by
      rw [IsAbelianHeightsNeZeroPred42, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold abelianHeightsDef_662
        gcongr
    have small : m ≤ IsAbelianHeightsNeZeroPred42 b n k B ∧ n ≤ IsAbelianHeightsNeZeroPred42 b n k B ∧
      abelianHeightsDef_662 B B ≤ IsAbelianHeightsNeZeroPred42 b n k B := by
      have := Nat.le_mul_of_pos_right (abelianHeightsDef_662 B B) (two_pos.trans_le hn)
      unfold IsAbelianHeightsNeZeroPred42
      omega
    have core_arithmetic_eq_of_matrix_lem_476 : artinGaloisDef_112 g k ≤ abelianHeightsDef_582 b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D :=
      (deg.trans (Nat.mul_le_mul (convexMeasureDef_172.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left core_arithmetic_eq_of_matrix_lem_476 _)))).trans (hD ▸ le_add_right le_add_self)
    replace len :=
      len.trans ((Nat.le_self_pow two_ne_zero _).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans matrix_linear_mem_of_mvpoly_poly_lem_134)))
    have hB : IsAbelianHeightsNeZeroPred42 b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : ArtinGaloisNs2078 D (e z)) := artin_galois_exists_lem_144 (algebraMap L ArtinGaloisStruct462) ⟨z, p⟩ deg
      ((ArtinGaloisNs2078.log_height_finrank_le_lem_36 (i := e.comp (algebraMap L ArtinGaloisStruct462)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)),
      fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i =>
        le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono
        (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ artin_galois_exists_lem_144 (algebraMap K ArtinGaloisStruct462) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((matrix_linear_mem_of_mvpoly_poly_lem_134.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine ArtinGaloisNs2698.ArtinGaloisNs138.schemes_curves_prop_lem_350 ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.absDef_314.complex_analytic_eq_lem_676
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.sum_exists_lem_64 s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a
        q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.sum_prod_eq_zero_of_mvpoly_poly_lem M₀ dvd_rfl h hψ (e.comp (algebraMap K ArtinGaloisStruct462))
      (fun _ => abelian_heights_mem_lem_104 e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans
      ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination ArtinGaloisStruct462 fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q =>
        hz Q q) ((ker _).1 u₀))))

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix MvPolynomial PolynomialRingsNs254

variable {K : schemesCurvesDef_174} {e : ArtinGaloisStruct462 →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C]
    [AddCommGroup C']
  {Y : PolynomialRingsNs254 g q m C (schemesCurvesDef_498 (e '' K))} {Y' : PolynomialRingsNs254 g q m' C'
    (schemesCurvesDef_498 (e '' K))} {c : ArtinGaloisNs2698 g k m}
  {c' : ArtinGaloisNs2698 g k m'}

private theorem sum_eq_lem_276 {R R' κ I : Type} [Field R] [Field R'] [Fintype κ] (φ : R →+* R')
    (P : I → Prop)
    (A : κ → I → R) (r : κ → R) {x : κ → R'} (hx : ∀ i, P i → ∑ j, x j * φ (A j i) = 0)
    (h : ∑ j, x j * φ (r j) ≠ 0) : ∃ y : κ → R, (∀ i, P i → ∑ j, y j * A j i = 0) ∧ ∑ j,
      y j * r j ≠ 0 := by
  by_contra! ne
  refine h ((ArtinGaloisNs1422.sum_eq_zero_lem_28 φ P A _).2 (fun y hy => ?_) x hx)
  simpa only [map_sum, map_mul, map_zero] using congrArg φ (ne y hy)

private theorem sum_eq_lem_1592 {R α β : Type} [Field R] [Fintype α] [DecidableEq α] [Fintype β]
    (x : α × β → R) (i : α)
    (f : β → R) : ∑ j, x j * (if j.1 = i then f j.2 else 0) = ∑ μ, x (i, μ) * f μ := by
  simp [Fintype.sum_prod_type_right]

private theorem abelian_heights_prop_of_mvpoly_poly_lem_34 {s : ℕ} (hs : s ≠ 0) (x : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (l : CoreArithmeticStruct10 (Fin g) s) (t : (Fin g → ℤ) × (Fin g → ℤ)), coreArithmeticDef_2590 l = x + s • t := by
  have := NeZero.mk hs
  obtain ⟨r, hr⟩ := core_arithmetic_exists_lem_252 (m := s) x
  obtain ⟨t, ht⟩ := hr 0
  rw [show coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 (Fin g) s) = 0 from rfl, zero_add, zero_add,
    natCast_zsmul] at ht
  exact ⟨r, -t, by rw [ht, smul_neg, add_neg_cancel_right]⟩

private theorem polynomial_rings_eq_lem_7100 (l : PolynomialRingsStruct432 g k) :
    polynomialRingsDef_378 l = ((16 * artinGaloisDef_112 g k : ℕ) : ℝ)⁻¹ • wittSubspaceDef_170 (coreArithmeticDef_2590 l) := by
  rw [polynomialRingsDef_378, core_arithmetic_eq_lem_118, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem polynomial_rings_exists_lem_406 (k₀ : k ≠ 0) (l : PolynomialRingsStruct432 g k) : ∃ l' : PolynomialRingsStruct432 g k,
    (∃ t, coreArithmeticDef_2590 l' = 2 • (coreArithmeticDef_2590 l + (8 * k * artinGaloisDef_112 g k) • t)) ∧
      ∀ {m C} [AddCommGroup C] {Γ}
      (Y : PolynomialRingsNs254 g q m C Γ), q ∣ k →
        Y.cover.map (polynomialRingsDef_378 l') = Y.cover.map (2 • polynomialRingsDef_378 l) := by
  obtain ⟨l', t, h⟩ := abelian_heights_prop_of_mvpoly_poly_lem_34 (s := 16 * k * artinGaloisDef_112 g k)
    (by have := polynomial_rings_ne_zero_lem_168 (g := g) k₀; positivity) (2 • coreArithmeticDef_2590 l)
  refine ⟨l', ⟨t, ?_⟩, fun Y hq => ?_⟩
  · rw [h, smul_add, smul_smul, ← mul_assoc, ← mul_assoc, show 2 * 8 = 16 from rfl]
  · rw [polynomial_rings_eq_lem_1268 k₀ hq h, polynomial_rings_eq_lem_7100, two_smul, two_smul, core_arithmetic_lt_lem_298, smul_add]

variable {U : MatrixStruct42 (Fin g) ≃ₗ[ℝ] MatrixStruct42 (Fin g)}

private theorem PolynomialRingsNs254.PolynomialRingsNs2152.congr {U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)}
    (h : Y.PolynomialRingsNs2152 Y' U) {a b : MatrixStruct42 (Fin g)}
    (e : Y.cover.map a = Y.cover.map b) : Y'.cover.map (U a) = Y'.cover.map (U b) := by
  rw [← sub_eq_zero, ← map_sub] at e ⊢
  rw [← map_sub]
  exact h.kernel _ e

private theorem PolynomialRingsNs254.PolynomialRingsNs2152.polynomial_rings_eq_zero_lem_4 {U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)}
    (h : Y.PolynomialRingsNs2152 Y' U) {a : MatrixStruct42 (Fin g)} {r : ℕ}
    (e : r • Y.cover.map a = 0) : r • Y'.cover.map (U a) = 0 := by
  rw [← map_nsmul] at e ⊢
  rw [← map_nsmul]
  exact h.kernel _ e

variable (Y Y') in
private def absDef_100 (k : ℕ) (U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)) :
    Set (PolynomialRingsStruct432 g k × PolynomialRingsStruct432 g k) :=
  {p | (16 * artinGaloisDef_112 g k) • Y.cover.map (polynomialRingsDef_378 p.1) = 0 ∧
    Y'.cover.map (U (polynomialRingsDef_378 p.1)) = Y'.cover.map (polynomialRingsDef_378 p.2)}

private theorem polynomial_rings_eq_lem_3786 (h : Y.PolynomialRingsNs2152 Y' U) (h' : Y'.PolynomialRingsNs2152 Y U.symm) :
    Prod.swap ⁻¹' absDef_100 Y Y' k U = absDef_100 Y' Y k U.symm := Set.ext fun _ =>
  ⟨fun hp => ⟨hp.2 ▸ h.polynomial_rings_eq_zero_lem_4 hp.1, by simpa using (h'.congr hp.2).symm⟩,
    fun hp => ⟨hp.2 ▸ h'.polynomial_rings_eq_zero_lem_4 hp.1, by simpa using (h.congr hp.2).symm⟩⟩

private theorem polynomial_rings_prop_lem_1520 (v : c.CoreArithmeticModelNs K n) (dvd : q ∣ k) (t : Y.PolynomialRingsNs412 e c)
    (t' : Y'.PolynomialRingsNs412 e c')
    {U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)} (h : Y.PolynomialRingsNs2152 Y' U) (forms : ∃ G,
      Y.IsArtinGaloisExistsPred326 Y' d (Y.matrix_linear_prop_lem_2 Y' U) G) :
    c.PolynomialRingsNs640 c' q d (absDef_100 Y Y' k U) := by
  have k₀ := v.ne_zero
  have M₀ := polynomial_rings_ne_zero_lem_168 (g := g) k₀
  refine ⟨fun l ⟨x, hx⟩ => ?_, ?_⟩
  · have z : (16 * artinGaloisDef_112 g k) • Y.cover.map (polynomialRingsDef_378 l) = 0 := by
      rw [← map_nsmul, polynomial_rings_eq_lem_7100, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by
        positivity), hx,
        show wittSubspaceDef_170 (q • x) = q • wittSubspaceDef_170 x from map_nsmul (IsMatrixLinearNeZeroPred10 g) q x]
      exact Y.cover.exponent x
    obtain ⟨l', hl'⟩ := polynomial_rings_eq_lem_1048 k₀ dvd (h.polynomial_rings_eq_zero_lem_4 z)
    exact ⟨l', z, hl'.symm⟩
  obtain ⟨G, hG, ⟨i₀, h₀⟩, send⟩ := forms
  choose w hw using fun i => ArtinGaloisNs3196 (hG i)
  have := NeZero.mk (show 16 * k * artinGaloisDef_112 g k ≠ 0 by positivity)
  have origin : ∀ i, Y.mvpolyPolyDef_1202 0 i = e (c.origin i) := fun i => by
    rw [← (v.zero 0 rfl).1 i, ← t.mvpolyPolyDef_1202, polynomial_rings_eq_lem_7100,
      show coreArithmeticDef_2590 (0 : PolynomialRingsStruct432 g k) = 0 from rfl,
      core_arithmetic_eq_zero_lem_726, smul_zero]
  obtain ⟨y, hy, y₀⟩ := sum_eq_lem_276 e (fun z : _ × Fin m' × Fin m' => z.1 ∈ absDef_100 Y Y' k U)
    (fun (j : Fin m' × (Fin d → Fin m)) z =>
      (if j.1 = z.2.1 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.2 z.1.2 else 0) -
        if j.1 = z.2.2 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.1 z.1.2 else 0)
    (fun j => if j.1 = i₀ then ∏ s, c.origin (j.2 s) else 0) (x := fun j => w j.1 j.2)
    (fun ⟨p, i, j⟩ hp => by
      obtain ⟨a, ha⟩ := send (polynomialRingsDef_378 p.1) (polynomialRingsDef_378 p.2) ⟨_, Prod.ext rfl hp.2⟩
      simp only [hw, t.mvpolyPolyDef_1202, t'.mvpolyPolyDef_1202] at ha
      simp only [map_sub, apply_ite e, map_zero, map_mul, map_prod, mul_sub, Finset.sum_sub_distrib]
      rw [sum_eq_lem_1592 _ i fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value j p.2),
        sum_eq_lem_1592 _ j fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value i p.2)]
      simp only [← mul_assoc, ← Finset.sum_mul, ha]
      ring)
    (by
      simp only [apply_ite e, map_zero, map_prod, ← origin]
      rwa [sum_eq_lem_1592 _ i₀ fun μ : Fin d → Fin m => ∏ s, Y.mvpolyPolyDef_1202 0 (μ s), ← hw])
  refine ⟨fun i μ => y (i, μ), ⟨i₀, by
    rwa [sum_eq_lem_1592 _ i₀ fun μ : Fin d → Fin m => ∏ s, c.origin (μ s)] at y₀⟩,
    fun p hp i j => ?_⟩
  have z := hy (p, i, j) hp
  simp only [mul_sub, Finset.sum_sub_distrib] at z
  rw [sum_eq_lem_1592 _ i fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value j p.2,
    sum_eq_lem_1592 _ j fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value i p.2,
      sub_eq_zero] at z
  simpa only [← mul_assoc, ← Finset.sum_mul] using z

private theorem polynomial_rings_prop_lem_666 (t : Y.PolynomialRingsNs412 e c) {s : RingAut ArtinGaloisStruct462}
    {σ : schemesCurvesDef_498 (e '' K)}
    (hσ : ∀ a, σ.1 (e a) = e (s a)) {l l' : PolynomialRingsStruct432 g k}
    (h : Y.action σ (Y.cover.map (polynomialRingsDef_378 l)) = Y.cover.map (polynomialRingsDef_378 l')) :
      c.CoreArithmeticNs3616 s l l' := by
  obtain ⟨a, ha⟩ := polynomial_rings_eq_lem_858.1 h
  simp only [t.mvpolyPolyDef_1202, hσ] at ha
  exact fun i j => e.injective (by rw [map_mul, map_mul, ha, ha, mul_right_comm])

theorem ArtinGaloisNs2698.polynomial_rings_prop_lem_212 (v : c.CoreArithmeticModelNs K n) (v' : c'.CoreArithmeticModelNs K n') (dvd : q ∣ k)
    (t : Y.PolynomialRingsNs412 e c)
    (t' : Y'.PolynomialRingsNs412 e c') {U : MatrixStruct42 (Fin g) ≃ₗ[ℝ] MatrixStruct42 (Fin g)} (h : Y.PolynomialRingsNs2152 Y' U)
      (h' : Y'.PolynomialRingsNs2152 Y U.symm)
    (forms : ∃ G, Y.IsArtinGaloisExistsPred326 Y' d (Y.matrix_linear_prop_lem_2 Y' U) G) (h_exists_hyp_254 : ∃ G,
      Y'.IsArtinGaloisExistsPred326 Y d (Y'.matrix_linear_prop_lem_2 Y U.symm) G) :
    c.CoreArithmeticStruct220 c' K q d := by
  have k₀ := v.ne_zero
  have M₀ := polynomial_rings_ne_zero_lem_168 (g := g) k₀
  have := NeZero.mk (show 16 * k * artinGaloisDef_112 g k ≠ 0 by positivity)
  refine ⟨absDef_100 Y Y' k U, ⟨0, ?_, rfl, rfl⟩, fun p hp => ?_, fun s p hp => ?_,
    polynomial_rings_prop_lem_1520 v dvd t t' h forms, ?_⟩
  · have z : polynomialRingsDef_378 (0 : PolynomialRingsStruct432 g k) = 0 := by
      rw [polynomial_rings_eq_lem_7100, show coreArithmeticDef_2590 (0 : PolynomialRingsStruct432 g k) = 0 from rfl, core_arithmetic_eq_zero_lem_726,
        smul_zero]
    simp [absDef_100, z]
  · obtain ⟨l, h₁, h₂⟩ := polynomial_rings_exists_lem_406 (q := q) k₀ p.1
    obtain ⟨l', k₁, k₂⟩ := polynomial_rings_exists_lem_406 (q := q) k₀ p.2
    refine ⟨(l, l'), ⟨?_, ?_⟩, h₁, k₁⟩
    · rw [h₂ Y dvd, map_nsmul, smul_comm, hp.1, smul_zero]
    · rw [h.congr (h₂ Y dvd), k₂ Y' dvd, map_nsmul, map_nsmul, map_nsmul, hp.2]
  · obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_3644 e s.1
    let τ : schemesCurvesDef_498 (e '' K) := ⟨σ, by
      rintro _ ⟨z, hz, rfl⟩
      rw [hσ, s.2 z hz]⟩
    have z : (16 * artinGaloisDef_112 g k) • Y.action τ (Y.cover.map (polynomialRingsDef_378 p.1)) = 0 := by
      rw [← map_nsmul, hp.1, map_zero]
    obtain ⟨l, hl⟩ := polynomial_rings_eq_lem_1048 k₀ dvd z
    obtain ⟨l', hl'⟩ := polynomial_rings_eq_lem_1048 k₀ dvd (h.polynomial_rings_eq_zero_lem_4 (hl ▸ z))
    have act := h.action τ (16 * artinGaloisDef_112 g k) _ _ (by
      positivity) ((map_nsmul _ _ _).trans hp.1) hl.symm
    exact ⟨(l, l'), ⟨hl ▸ z, hl'.symm⟩, polynomial_rings_prop_lem_666 t hσ hl.symm,
      polynomial_rings_prop_lem_666 t' hσ (by rw [← hp.2, act, hl'])⟩
  · rw [polynomial_rings_eq_lem_3786 h h']
    exact polynomial_rings_prop_lem_1520 v' dvd t' t h' h_exists_hyp_254

end CoreArithmeticNs2522

end
