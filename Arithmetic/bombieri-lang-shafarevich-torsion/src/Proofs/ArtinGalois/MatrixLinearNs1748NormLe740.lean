import Proofs.MatrixLinear.MatrixLinearNs1748Iff74

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs1748
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set
variable {k Ω R L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : κ → R} {D : κ → Derivation Ω R R}
  {D' : τ ⊕ κ → Derivation k R R}

theorem norm_le_lem_740 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (rel : UniformBounds.MvpolyPolyStruct108) (pow : UniformBounds.ArtinGaloisStruct596) (diag : UniformBounds.IsMatrixLinearEqPred1074) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    (h_step_hyp_28236 : ArtinGaloisNs1316 t D₀) (artinGaloisDef_1580 : ArtinGaloisNs1316 y D) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 Ω R) (gt : GeneralType Ω R) {O : ValuationSubring R} {u : τ → Ω} {w : κ → R} {i₀ : τ}
    (hd : IsMvpolyPolyValNeZeroPred k O (Sum.elim (algebraMap Ω R ∘ u) w) (.inl i₀)) (core_arithmetic_eq_lem_19620 : IsTranscendenceBasis k u) (absDef_436 : IsTranscendenceBasis Ω w) {n : ℕ}
    {ι : Fin (n + 1) → R →ₐ[Ω] L} (P : MatrixLinearDefsNs2 ι) {A : Type} [Fintype A] {a : A → Ω} {φ : A → Fin (n + 1) → R} {m c l : ℕ} {b : Fin l → Ω}
    (good : CoreArithmeticNs3170 k t y ι m c b (∑ J, a J • ∏ i, ι i (φ J i))) {β p : Ω}
    (hβ : ht b (O.comap (algebraMap Ω R)) ≤ (O.comap (algebraMap Ω R)).valuation β) (hp : p = u i₀ ∨ p = 1 ∧ MatrixLinearNs1134 O (algebraMap Ω R (u i₀))) :
    (∑ J, a J • ∏ i, φ J i) * algebraMap Ω R p ^ m / (algebraMap Ω R β ^ c * (algebraMap Ω R (IsDerivExistsPred14 D₀ u) * IsDerivExistsPred14 D w ^ (n + 1)) ^ m) ∈ O := by
  have := submoduleDef_248 k Ω
  obtain ⟨LinearRecurrenceNs14, matrixLinearDef_580⟩ := matrix_linear_exists_lem matrixLinearDef_1116 h_step_hyp_28236.fg core_arithmetic_eq_lem_19620
  obtain ⟨PolynomialRingsNs1498, IsProdLePred14⟩ := matrix_linear_exists_lem matrixLinearDef_1116 artinGaloisDef_1580.fg absDef_436
  have ideal_zmod_eventually_lem := (matrix_linear_ne_zero_lem_760 matrixLinearDef_1116 h_step_hyp_28236 matrixLinearDef_580).1
  have mvpolyPolyDef_950 := (matrix_linear_ne_zero_lem_760 matrixLinearDef_1116 artinGaloisDef_1580 IsProdLePred14).1
  obtain ⟨fL, -, -, tb, -⟩ := pow.2 Ω R artinGaloisDef_1580.fg polynomial_rings_eq_lem_2166 L _ ι P
  have matrix_linear_le_lem_842 := ArtinGaloisNs.trans h_step_hyp_28236.fg fL
  obtain ⟨E, artinGaloisDef_1418⟩ := matrix_linear_exists_lem matrixLinearDef_1116 fL (tb κ y artinGaloisDef_1580.tb)
  obtain ⟨absDef_460, mvpolyPolyDerivDef_68⟩ := matrix_linear_exists_lem matrixLinearDef_1116 matrix_linear_le_lem_842 (artin_galois_prop_lem_1352 h_step_hyp_28236.tb artinGaloisDef_1418.tb)
  obtain ⟨D₁, f₁⟩ := matrix_linear_exists_lem matrixLinearDef_1116 matrix_linear_le_lem_842 (artin_galois_prop_lem_1352 core_arithmetic_eq_lem_19620 (tb κ w absDef_436))
  obtain ⟨d1, d2⟩ := diag k Ω R τ κ u w PolynomialRingsNs1498 h_step_hyp_28236.fg core_arithmetic_eq_lem_19620 IsProdLePred14 polynomial_rings_eq_lem_2166 gt O i₀ hd n L ι P
  have e := prod_mem_of_submodule_lem_12 (fun _ => AlgHom.id Ω R) a φ p β (IsDerivExistsPred14 D₀ u) (IsDerivExistsPred14 D w) m c
  simp only [AlgHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e]
  refine d1 A _ fun O' h_eq_hyp_4800 => ?_
  obtain ⟨IsConvexMeasureLePred102, -, -, -, le, -⟩ := val_abs_ne_zero_lem_4 k L matrix_linear_le_lem_842 _ O' _ _ h_eq_hyp_4800.1
  obtain ⟨x, hx, q⟩ := good absDef_460 mvpolyPolyDerivDef_68 O' IsConvexMeasureLePred102
  have hb := val_le_lem_104 (algebraMap Ω L) (O' := O') (by
    ext s
    rw [← h_eq_hyp_4800.2 0]
    simp) hβ
  have matrix_linear_eq_lem_4104 : algebraMap Ω L β ≠ 0 := O'.valuation.pos_iff.1 ((val_le_lem_114 _ _).trans_le hb)
  have hx1 : O'.valuation (IsDerivExistsPred14 D₁ x * algebraMap Ω L p) ≤ 1 := by
    rcases hp with rfl | ⟨rfl, un⟩
    · exact ((le D₁ f₁ x).2 hx).le
    · rw [map_one, mul_one]
      exact matrix_det_le_of_prod_lem x fun _ => Finset.prod_le_one' fun _ _ => (O'.valuation_le_one_iff _).2 (d2 un O' h_eq_hyp_4800 D₁ f₁ _ _ trivial (hx _))
  rw [(matrix_linear_ne_zero_lem_760 matrixLinearDef_1116 mvpolyPolyDerivDef_68 f₁).2 x, core_arithmetic_eq_lem_17920 rel h_step_hyp_28236 artinGaloisDef_1418 mvpolyPolyDerivDef_68, tensorPower artinGaloisDef_1580 ι artinGaloisDef_1418] at q
  rw [prod_mem_of_submodule_lem_12, val_iff_lem_74 _ (mul_ne_zero (pow_ne_zero _ matrix_linear_eq_lem_4104) (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 ideal_zmod_eventually_lem)
    (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 mvpolyPolyDef_950)))), map_mul, map_mul, map_pow, map_pow, map_pow]
  refine (mul_le_mul' (q.trans (mul_le_mul' (pow_le_pow_left' hb c) le_rfl)) le_rfl).trans ?_
  rw [mul_assoc, ← mul_pow, ← map_mul, mul_assoc, map_mul]
  exact mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_of_le_one_right' hx1) m)

theorem matrix_det_eq_lem_252 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (rel : UniformBounds.MvpolyPolyStruct108) (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) (pow : UniformBounds.ArtinGaloisStruct596) (core_arithmetic_eq_lem_10920 : UniformBounds.IsMatrixLinearExistsPred566) (diag : UniformBounds.IsMatrixLinearEqPred1074)
    (wp : IsProdEqPred k) (h_step_hyp_28236 : ArtinGaloisNs1316 t D₀) (artinGaloisDef_1580 : ArtinGaloisNs1316 y D) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 Ω R) (gt : GeneralType Ω R) (g₀ : GeneralType k Ω)
    (f' : ArtinGaloisNs1316 (Sum.elim (algebraMap Ω R ∘ t) y) D') {ι' : Type} [Fintype ι'] (b' : ι' → Ω) (N : ℕ) :
    ∃ M, ∃ G ≠ 0, ArtinGaloisNs636 D' M (fun O => (ht (algebraMap Ω R ∘ b') O ^ N)⁻¹) G := by
  have := submoduleDef_248 k Ω
  obtain ⟨m, m0, c, l, r, b, ψ, hψ, H⟩ := wp Ω R τ κ t y D h_step_hyp_28236.fg h_step_hyp_28236.tb artinGaloisDef_1580 polynomial_rings_eq_lem_2166 gt
  obtain ⟨m₁, m1, s, s0, hs⟩ := (matrix_linear_mem_of_mvpoly_poly_lem_134 k Ω h_step_hyp_28236.fg τ t D₀ h_step_hyp_28236 _ (Sum.elim b b')).1 g₀
  obtain ⟨n, hn⟩ : ∃ n, c * m₁ + N ≤ (n + 1) * m := ⟨_, (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ m0)⟩
  obtain ⟨L, _, _, ι, P⟩ := pow.1 Ω R artinGaloisDef_1580.fg (Fin (n + 1 + 1))
  letI : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨a, good, ne⟩ := H _ L ι P
  refine ⟨m₁ * ((n + 1 + 1) * m), _, mul_ne_zero (pow_ne_zero m₁ ne) (pow_ne_zero ((n + 1) * m) ((map_ne_zero (algebraMap Ω R)).2 s0)), fun O IsConvexMeasureLePred102 => ?_⟩
  obtain ⟨β, -, matrix_linear_eq_lem_4104, eβ⟩ := val_exists_lem_122 (Sum.elim b b') (O.comap (algebraMap Ω R))
  have mvpoly_poly_eq_lem_1986 : algebraMap Ω R β ≠ 0 := (map_ne_zero _).2 matrix_linear_eq_lem_4104
  have hb : ht (algebraMap Ω R ∘ b') O ≤ O.valuation (algebraMap Ω R β) :=
    val_le_lem_104 _ rfl ((artin_galois_le_lem_3564 (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩)).trans eβ.ge)
  refine matrix_linear_ne_zero_of_val_lem_4 (β := algebraMap Ω R β ^ N) ?_ (pow_pos (val_le_lem_114 _ _) _) ((pow_le_pow_left' hb N).trans_eq (map_pow _ _ _).symm)
  rcases val_iff_lem_404 k R f'.fg _ _ D' f' O IsConvexMeasureLePred102 with h | ⟨v, i, core_arithmetic_eq_lem_15176, -⟩
  · exact matrix_linear_eq_lem_3154 h (by positivity) _
  rcases core_arithmetic_eq_lem_10920 k Ω R f'.fg τ κ t v O i h_step_hyp_28236.tb core_arithmetic_eq_lem_15176 with o | ⟨u, w, i₀, hd, hd₀, h_step_hyp_26228, absDef_436⟩
  · have h_step_hyp_3556 : MatrixLinearRingNs4 Ω O := ⟨IsConvexMeasureLePred102.1, o⟩
    refine ((matrix_linear_iff_lem_120 rel artinGaloisDef_1580 f').2 O h_step_hyp_3556 _ _ _).2 ?_
    have h : ∑ J, a J • ∏ i, ψ (J i) ∈ submoduleDef_152 D ((n + 1 + 1) * m) 1 Ω o := sum_mem fun J _ => smul_mem _ _ (show ArtinGaloisNs1958 D O _ _ 1 by
      simpa using sum_prod_mem_lem_148 Finset.univ (m := fun _ => m) (γ := fun _ => 1) fun i _ => hψ (J i) O h_step_hyp_3556)
    rw [mul_assoc, mul_comm (_ ^ m₁), ← map_pow, ← map_pow, ← map_mul]
    exact (ArtinGaloisNs1958.pow h m₁).smul (by rw [one_pow, mul_one]; exact (O.valuation_le_one_iff _).2 (o _))
  obtain ⟨LinearRecurrenceNs14, matrixLinearDef_580⟩ := matrix_linear_exists_lem matrixLinearDef_1116 h_step_hyp_28236.fg hd₀.1
  obtain ⟨PolynomialRingsNs1498, IsProdLePred14⟩ := matrix_linear_exists_lem matrixLinearDef_1116 artinGaloisDef_1580.fg absDef_436
  have ideal_zmod_eventually_lem := (matrix_linear_ne_zero_lem_760 matrixLinearDef_1116 h_step_hyp_28236 matrixLinearDef_580).1
  have h_step_hyp_140 : algebraMap Ω R (IsDerivExistsPred14 D₀ u) ≠ 0 := (map_ne_zero _).2 ideal_zmod_eventually_lem
  have mvpolyPolyDef_950 := (matrix_linear_ne_zero_lem_760 matrixLinearDef_1116 artinGaloisDef_1580 IsProdLePred14).1
  have h_eq_hyp_8860 := (val_abs_ne_zero_lem_4 k Ω h_step_hyp_28236.fg τ _ u i₀ hd₀).1
  have h2 : algebraMap Ω R β * algebraMap Ω R s / algebraMap Ω R (IsDerivExistsPred14 D₀ u) ^ m₁ ∈ O := by
    have := ((val_exists_lem_172 k Ω h_step_hyp_28236.fg τ t D₀ h_step_hyp_28236 _ h_eq_hyp_8860).2.1 u i₀ m₁ s _ hd₀ h_step_hyp_26228).1 (hs _ h_eq_hyp_8860)
    rw [le_inv_mul_iff₀ (val_le_lem_114 _ _), ← eβ, ← map_pow, ← map_mul] at this
    simpa only [map_mul, map_pow, val_iff_lem_74 _ (pow_ne_zero m₁ h_step_hyp_140)] using sum_iff_lem (algebraMap Ω R) rfl this
  have h4 : 1 / algebraMap Ω R β ∈ O := (val_iff_lem_74 _ mvpoly_poly_eq_lem_1986).2 ((map_one _).trans_le ((artin_galois_le_lem_100 _ _).trans hb))
  have h1 := fun p => norm_le_lem_740 matrixLinearDef_1116 val_abs_ne_zero_lem_4 rel pow diag h_step_hyp_28236 artinGaloisDef_1580 polynomial_rings_eq_lem_2166 gt hd hd₀.1 absDef_436 P good (β := β) (p := p)
    ((artin_galois_le_lem_3564 (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)).trans eβ.ge)
  have e := core_arithmetic_eq_lem_17920 rel h_step_hyp_28236 artinGaloisDef_1580 f' u w
  by_cases un : MatrixLinearNs1134 O (algebraMap Ω R (u i₀))
  · have combinatoricsGraphDef_306 := mul_ne_zero h_step_hyp_140 mvpolyPolyDef_950
    refine matrix_linear_exists_lem_586 (val_abs_ne_zero_lem_4 k R f'.fg _ O _ _ hd).2.1 (e ▸ combinatoricsGraphDef_306) (matrix_linear_mem_lem_244 O mvpoly_poly_eq_lem_1986 (by simp) h_step_hyp_140 mvpolyPolyDef_950 (e ▸ combinatoricsGraphDef_306) (h1 1 (.inr ⟨rfl, un⟩)) h2 ?_ h4 hn)
    rw [e, map_one, mul_one, div_self (pow_ne_zero _ combinatoricsGraphDef_306)]
    exact O.one_mem
  · obtain ⟨u', p, q, h3⟩ := matrix_linear_ne_zero_lem_412 matrixLinearDef_1116 val_abs_ne_zero_lem_4 f' hd un n
    exact matrix_linear_exists_lem_586 p q (matrix_linear_mem_lem_244 O mvpoly_poly_eq_lem_1986 (hd.1.1.ne_zero (.inl i₀)) h_step_hyp_140 mvpolyPolyDef_950 q (h1 _ (.inl rfl)) h2 (e ▸ h3) h4 hn)

theorem mvpoly_poly_eq_lem (model : UniformBounds.IsMatrixLinearExistsPred516) (init : UniformBounds.IsCardProdExistsPred2) (h_step_hyp_28236 : ArtinGaloisNs1316 t D₀) (artinGaloisDef_1580 : ArtinGaloisNs1316 y D) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 Ω R) (gt : GeneralType Ω R)
    (f' : ArtinGaloisNs1316 (Sum.elim (algebraMap Ω R ∘ t) y) D') : ∃ (ι' : Type) (_ : Fintype ι') (b' : ι' → Ω) (e c : ℕ) (θ : R), 0 < e ∧ θ ≠ 0 ∧ range t ⊆ range b' ∧
      ∀ f ∈ insert 1 (range y), ArtinGaloisNs636 D' e (fun O => ht (algebraMap Ω R ∘ b') O ^ c) (θ * f) := by
  have := submoduleDef_248 k Ω
  obtain ⟨M, x, θ, e, N, finrankDef_12⟩ := model Ω R artinGaloisDef_1580.fg κ y D artinGaloisDef_1580 gt
  obtain ⟨l, b, n, g, hg, tb, H⟩ := init k Ω R τ κ t y D h_step_hyp_28236.fg h_step_hyp_28236.tb artinGaloisDef_1580 polynomial_rings_eq_lem_2166 gt M x θ e N finrankDef_12 1 0 (by simp) _ le_rfl
  obtain ⟨c, hc⟩ := H Unit
  have P : MatrixLinearDefsNs2 fun _ : Unit => AlgHom.id Ω R :=
    ⟨top_unique fun a _ => le_iSup (fun _ : Unit => (AlgHom.id Ω R).fieldRange) () (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩), by simp⟩
  have hx : ∀ j, ∃ a : Fin n → Ω, ∑ i, a i • g i = θ * x j := fun j => (mem_span_range_iff_exists_fun Ω).1 (show _ ∈ coreArithmeticDef_62 Ω g by
    rw [hg, IsMultiplicativeSpectrumPoint, pow_one, pow_zero, mul_one, zero_mul, Nat.sub_zero, pow_one]
    exact mul_mem_mul (mem_span_singleton_self θ) (subset_span ⟨j, rfl⟩))
  choose a ha using hx
  let ε : τ ⊕ Unit × κ ≃ τ ⊕ κ := .sumCongr (.refl τ) (.uniqueProd κ Unit)
  have abelianHeightsDef_16 : ArtinGaloisNs1316 (k := k) (Z t y fun _ : Unit => AlgHom.id Ω R) (D' ∘ ε) := by
    convert matrix_linear_eq_lem_12098 f' ε using 1
    ext (i | i) <;> rfl
  refine ⟨Fin l ⊕ Fin M × Fin n, inferInstance, Sum.elim b fun p => a p.1 p.2, e, c + 1, θ, finrankDef_12.pos, finrankDef_12.ne,
    tb.trans (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩), fun f hf O IsConvexMeasureLePred102 => ?_⟩
  obtain ⟨j, rfl⟩ := finrankDef_12.mem hf
  rw [← ha]
  refine sum_mem (S := submoduleDef_152 D' e _ k IsConvexMeasureLePred102.2) fun i _ => ?_
  have h := matrix_linear_eq_lem_12846 ε (hc R _ P (fun _ => i) _ abelianHeightsDef_16 O IsConvexMeasureLePred102)
  simp only [mul_one, add_zero, Finset.univ_unique, Finset.prod_singleton, AlgHom.id_apply] at h
  rw [Algebra.smul_def]
  refine h.smul ((mul_le_mul' ?_ (pow_le_pow_left' (artin_galois_le_lem_3564 ?_) c)).trans_eq (pow_succ' _ _).symm)
  · exact val_le_lem_190 (algebraMap Ω R ∘ Sum.elim b fun p : Fin M × Fin n => a p.1 p.2) O (.inr (j, i))
  · rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩

theorem artin_galois_prop_lem_2030 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (rel : UniformBounds.MvpolyPolyStruct108) (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) (pow : UniformBounds.ArtinGaloisStruct596) (core_arithmetic_eq_lem_10920 : UniformBounds.IsMatrixLinearExistsPred566)
    (model : UniformBounds.IsMatrixLinearExistsPred516) (init : UniformBounds.IsCardProdExistsPred2) (diag : UniformBounds.IsMatrixLinearEqPred1074) : UniformBounds.IsMatrixLinearEqPred142 := by
  intro k _ _ wp Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D fg tb artinGaloisDef_1580 polynomial_rings_eq_lem_2166 gt g₀
  obtain ⟨D₀, h_step_hyp_28236⟩ := matrix_linear_exists_lem matrixLinearDef_1116 fg tb
  obtain ⟨D', f'⟩ := matrix_linear_exists_lem matrixLinearDef_1116 (ArtinGaloisNs.trans fg artinGaloisDef_1580.fg) (artin_galois_prop_lem_1352 tb artinGaloisDef_1580.tb)
  obtain ⟨ι', _, b', e, c, θ, e0, t0, sub, hθ⟩ := mvpoly_poly_eq_lem model init h_step_hyp_28236 artinGaloisDef_1580 polynomial_rings_eq_lem_2166 gt f'
  obtain ⟨M, G, MatrixLinearNs1222, hG⟩ := matrix_det_eq_lem_252 matrixLinearDef_1116 val_abs_ne_zero_lem_4 val_iff_lem_404 val_exists_lem_172 rel matrix_linear_mem_of_mvpoly_poly_lem_134 pow core_arithmetic_eq_lem_10920 diag wp h_step_hyp_28236 artinGaloisDef_1580 polynomial_rings_eq_lem_2166 gt g₀ f' b' (c + 1)
  refine (matrix_linear_mem_of_mvpoly_poly_lem_134 k R f'.fg _ _ D' f' _ _).2 f'.tb.isAlgebraic_field (M + e) (Nat.add_pos_right _ e0) _ (mul_ne_zero MatrixLinearNs1222 t0) fun O IsConvexMeasureLePred102 => ?_
  obtain ⟨β, mem, -, eβ⟩ := val_exists_lem_122 (Sum.elim (algebraMap Ω R ∘ t) y) O
  refine matrix_linear_ne_zero_of_val_lem_4 ?_ (val_le_lem_114 _ _) eβ.ge
  have h : ∀ a, O.valuation a ≤ ht (algebraMap Ω R ∘ b') O → ∀ f ∈ insert 1 (range y), ArtinGaloisNs1958 D' O (M + e) (G * θ * (a * f)) 1 := fun a p f q => by
    rw [show G * θ * (a * f) = a * (G * (θ * f)) by ring]
    refine ((hG O IsConvexMeasureLePred102).mul (hθ f q O IsConvexMeasureLePred102)).smul ((mul_le_mul' p le_rfl).trans_eq ?_)
    rw [mul_left_comm, ← pow_succ', inv_mul_cancel₀ (pow_pos (val_le_lem_114 _ _) _).ne']
  have o := (map_one O.valuation).trans_le (artin_galois_le_lem_100 (algebraMap Ω R ∘ b') O)
  rcases mem with rfl | ⟨i | i, rfl⟩
  · simpa only [mul_one] using h 1 o 1 (.inl rfl)
  · obtain ⟨j, hj⟩ := sub ⟨i, rfl⟩
    simpa only [mul_one, Function.comp, hj, Sum.elim_inl] using h _ (val_le_lem_190 _ O j) 1 (.inl rfl)
  · simpa only [one_mul, Sum.elim_inr] using h 1 o _ (.inr ⟨i, rfl⟩)
end UniformBounds.MatrixLinearNs1748
