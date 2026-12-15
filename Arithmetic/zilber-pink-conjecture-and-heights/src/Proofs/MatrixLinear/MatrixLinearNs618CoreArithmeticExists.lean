import Proofs.ArtinGalois.MatrixLinearNs618MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.MatrixLinearNs618
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54 IsSumEqZeroPred4 ContainsSpecialLinear IsArtinGaloisExistsPred334)
open MatrixLinearNs806 (artin_galois_eq_lem_6518 core_arithmetic_eq_lem_21510)
open CoreArithmeticNs1734.K (complex_analytic_iff_lem_66 core_arithmetic_eq_lem_13728 core_arithmetic_eq_lem_21856 core_arithmetic_eq_lem_25606 complex_analytic_prop_lem_10 matrix_iff_lem_14 core_arithmetic_iff_lem_334 core_arithmetic_le_lem_6248)
variable {D : PolynomialRingsNs280} {d M N p j r : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ} {γ : matrixLinearDef_768 D.n} {v : CoreArithmeticNs226 p}
  {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {C : D.LinearRecurrenceNs6} {g η : T.G} {A : Subgroup T.G}

theorem core_arithmetic_exists_lem_394 (h : ArtinGaloisNs3002 D D d α) : ∃ A, core_arithmetic_eq_lem_5790 A = (d : ℚ) • α := (complex_analytic_iff_lem_66.1 h).2.2.2.2.1
theorem matrix_linear_eq_lem_2674 (h : IsArtinGaloisExistsPred490 D r N α) (h' : IsArtinGaloisExistsPred490 D r N β) : IsArtinGaloisExistsPred490 D r N (α * β) := by
  obtain ⟨⟨j, a⟩, k, A, e⟩ := h
  obtain ⟨⟨j', b⟩, k', B, e'⟩ := h'
  obtain ⟨Z, z⟩ := core_arithmetic_exists_lem_394 a
  refine ⟨⟨j + j', pow_add r j j' ▸ complex_analytic_prop_lem_10 a b⟩, k + k' + j, r ^ k • (Z * B) + r ^ (k' + j) • A, ?_⟩
  change _ = (N : ℚ) • core_arithmetic_eq_lem_5790 _ at e e' ⊢
  rw [map_add, map_nsmul, map_nsmul, map_mul, smul_add, smul_comm (N : ℚ), smul_comm (N : ℚ), ← mul_smul_comm, ← e, ← e', z]
  simp only [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one]
  module
theorem matrix_linear_eq_lem_11194 (h : IsArtinGaloisExistsPred490 D r N α) : IsArtinGaloisExistsPred490 D r N α⁻¹ := by
  obtain ⟨⟨j, a⟩, k, A, e⟩ := h
  obtain ⟨Z, z⟩ := core_arithmetic_exists_lem_394 (core_arithmetic_eq_lem_25606 a)
  refine ⟨⟨j, core_arithmetic_eq_lem_25606 a⟩, k + j, -(Z * A), ?_⟩
  change _ = (N : ℚ) • core_arithmetic_eq_lem_5790 _ at e ⊢
  rw [map_neg, map_mul, smul_neg, ← mul_smul_comm, ← e, z]
  simp only [Nat.cast_pow, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one, core_arithmetic_eq_lem_21856 a]
  module
theorem matrix_linear_eq_lem_11574 : IsArtinGaloisExistsPred490 D r N 1 := ⟨⟨0, matrix_iff_lem_14 (pow_zero r ▸ one_pos)⟩, 0, 0, by simp⟩
theorem matrix_linear_exists_lem_1436 (h : ArtinGaloisNs3002 D D d α) (x : IsPolynomialRingsEqPred490 D.n ℚ) : α⁻¹ *ᵥ α *ᵥ x = x := by rw [mulVec_mulVec, core_arithmetic_eq_lem_21856 h, one_mulVec]
theorem matrixLinearDef_1292 (o : ArtinGaloisNs300 T D) (P : CoreArithmeticNs1920 D.n ℚ → Prop) (a : P 1) (b : ∀ α β, P α → P β → P (α * β)) (c : ∀ α, P α → P α⁻¹) : ∃ Δ, PolynomialRingsNs712 o P Δ :=
  ⟨⟨⟨⟨{g | P (o.mat g)}, fun h k => (congrArg P (map_mul o.mat _ _)).mpr (b _ _ h k)⟩, (congrArg P (map_one o.mat)).mpr a⟩,
    fun h => (congrArg P (core_arithmetic_eq_of_det_lem_16 o.mat _)).mpr (c _ h)⟩, fun _ => Iff.rfl⟩
theorem matrix_linear_mem_of_coprime_lem_6 (p0 : p ≠ 0) (h : ArtinGaloisNs3002 D D d (o.mat η)) (c : d.Coprime p) (a : g ∈ polynomialRingsDef_2 o (artinGaloisDef_1006 v D (M * d ^ 2) j)) :
    η⁻¹ * g * η ∈ polynomialRingsDef_2 o (artinGaloisDef_1006 v D M j) := by
  obtain ⟨δ, u, e⟩ := a
  exact (artin_galois_exists_of_coprime_lem_2 p0 h c u).imp fun γ w => ⟨w.1, by rw [map_mul, map_mul, core_arithmetic_eq_of_det_lem_16, e, w.2]⟩
theorem matrix_linear_mem_of_coprime_lem_4 (p0 : p ≠ 0) (h : ArtinGaloisNs3002 D D d (o.mat η)) (c : d.Coprime p) (a : g ∈ polynomialRingsDef_2 o (artinGaloisDef_1006 v D (M * d ^ 2) j)) :
    η * g * η⁻¹ ∈ polynomialRingsDef_2 o (artinGaloisDef_1006 v D M j) := by
  simpa only [inv_inv] using matrix_linear_mem_of_coprime_lem_6 (η := η⁻¹) p0 (core_arithmetic_eq_of_det_lem_16 o.mat η ▸ core_arithmetic_eq_lem_25606 h) c a
theorem matrix_linear_eq_of_prime_coprime_lem (is : Is o 1 C M m) (M0 : 0 < M) (hp : p.Prime) (c : N.Coprime p) : ConvexMeasureSitesNs m (polynomialRingsDef_2 o (artinGaloisDef_1006 v D (M * N) j)) :=
  ⟨(o.op _).2 ⟨_, Nat.mul_pos (Nat.mul_pos M0 (Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using c))) (pow_pos hp.pos j),
    fun _ γ a e => ⟨γ, polynomial_rings_lt_lem_186 a, e⟩⟩, fun _ ⟨γ, a, e⟩ => (artinGaloisDef_1432 is).2 ⟨γ, core_arithmetic_le_lem_6248 (Dvd.intro _ rfl) a.1, e⟩,
    ⟨fun n a g => let ⟨_, b, e⟩ := (artinGaloisDef_1432 is).1 g.2
      matrix_linear_mem_of_coprime_lem_4 (η := g.1) (g := n.1) hp.ne_zero (e ▸ coprime_eq_lem_20 b) (Nat.coprime_one_left p) (by rwa [one_pow, mul_one])⟩⟩
theorem matrix_linear_eq_lem_298 (C : D.LinearRecurrenceNs6) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {a : IsPolynomialRingsEqPred490 D.n ℚ} (k : ∀ y ∈ D.X, MatrixLinearNs806.CoreArithmeticNs3214 D y a) : submoduleZmodDef_2 γ *ᵥ a = a := by
  obtain ⟨d, d0, A, e⟩ := MatrixLinearNs2372.PolynomialRingsNs244.prod_exists_lem_4 a
  replace e : submoduleDef_248 A = (d : ℚ) • a := funext fun i => (e i).symm
  have w := (C.wf _ _ _ (fun _ => γ.1) ((C.one _ (mem_connectedComponentIn D.mem) _ _).2 ⟨γ, h, rfl, fun _ _ => artin_galois_eq_lem_6518⟩)).2.2.2.2
  have : γ.1 *ᵥ A = A := funext fun i => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((w (((γ.1 *ᵥ A - A) i).natAbs + 1) (Nat.succ_pos _) A).2 (fun x u => by
      rw [show matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 A) = (d : ℝ) • matrix_linear_prop_of_prime_lem_26 a from funext fun i => by simp [e, matrix_linear_prop_of_prime_lem_26], mulVec_smul, k x u, smul_zero]) i)
    (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _))
  have := congrArg submoduleDef_248 this
  rw [MatrixLinearNs806.matrix_linear_eq_of_matrix_lem_974, e, mulVec_smul] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') this
theorem matrix_linear_eq_lem_674 (matrix_linear_iff_lem_120 : matrixMatrixDef_282) {c : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n} (b : ContainsSpecialLinear D c 𝔱) : PolynomialRingsNs402 fun _ v => ∀ δ, SchemesCurvesNs588 v c 𝔱 δ → IsArtinGaloisIffPred112 v.V δ ∧ IsArtinGaloisIffPred112 v.V δ⁻¹ := by
  obtain ⟨-, -, e, al, he⟩ := matrix_linear_iff_lem_120 D c 𝔱 b
  let E : CoreArithmeticNs1920 D.n AlgebraicNumbers := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (al i j)⟩
  have d0 : E.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of e)).1
    e.linearIndependent)).ne_zero (((algebraMap AlgebraicNumbers ℂ).map_det E).symm.trans (by rw [z, map_zero]))
  have F : E⁻¹.map (algebraMap AlgebraicNumbers ℂ) * of e = 1 := (Matrix.map_mul (f := algebraMap AlgebraicNumbers ℂ) (L := E⁻¹) (M := E)).symm.trans (by
    rw [nonsing_inv_mul _ d0.isUnit]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have hc : Complex.I • mvpoly_poly_eq_lem_10 c ∈ core_arithmetic_le_lem 𝔱 := Submodule.smul_mem _ _
    (L.convex_measure_iff_lem_52.2 fun φ => L.matrix_linear_iff_lem_1258.1 b.1.2.2 (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap))
  choose μ hμ using fun k => (he k).1 _ hc
  refine matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (matrix_linear_eq_lem_12162 fun q : _ × _ => matrix_linear_mem_lem_436 (al q.1 q.2))
    (matrix_linear_eq_lem_12162 fun q : _ × _ => matrix_linear_mem_lem_436 (mem_algebraicClosure_iff.1 (E⁻¹ q.1 q.2).2))) fun p V _ lt ⟨v1, v2⟩ _ δ ⟨⟨i, hk⟩, fx, _, ty⟩ => ?_
  choose l hl using fun k => (he k).2 (coeff_sum_mem_lem_80 δ) (core_arithmetic_eq_of_matrix_lem_304 hk.2.1.1) ((Submodule.span_le (p := LinearMap.eqLocus (coeff_sum_mem_lem_80 δ).mulVecLin .id)).2 (by
    rintro _ ⟨x, u, rfl⟩; exact (matrix_linear_eq_lem_11738 δ x).symm.trans (by rw [fx x u]; rfl)))
  have u : ∀ k, μ k = 0 → V.valuation (l k) = 1 := fun k z => by
    simpa using ty (e k) 0 (l k) (e.ne_zero k) (by rw [hμ, z, Int.cast_zero]) (hl k)
  have key : ∀ β : CoreArithmeticNs1920 D.n ℚ, (∀ k, μ k = 0 → ∃ l ∈ V, coeff_sum_mem_lem_80 β *ᵥ e k = l • e k) → IsArtinGaloisIffPred112 V β := fun β h x wittSubspaceDef_836 IsNormNormLePred i => by
    obtain ⟨a, IsIntegralExistsPred, rfl⟩ : ∃ a : IsPolynomialRingsEqPred490 D.n ℂ, (∀ k, a k ∈ V) ∧ x = ∑ k, a k • e k := ⟨x ᵥ* E⁻¹.map (algebraMap AlgebraicNumbers ℂ),
      fun k => V.toSubring.sum_mem (t := .univ) fun t _ => V.mul_mem _ _ (wittSubspaceDef_836 t) (v2 (t, k)), (vecMul_one x).symm.trans (by
        rw [← F, ← vecMul_vecMul, vecMul_eq_sum]; rfl)⟩
    have z : ad D.L ℂ (Complex.I • mvpoly_poly_eq_lem_10 c) *ᵥ ∑ k, a k • e k = 0 := by
      rw [L.matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact (congrArg _ (IsNormNormLePred c b.1.1)).trans (smul_zero _)
    simp only [mulVec_sum, mulVec_smul, hμ, smul_smul] at z
    rw [mulVec_sum, Finset.sum_apply]
    refine sum_mem fun k _ => ?_
    obtain z | z := mul_eq_zero.1 (Fintype.linearIndependent_iff.1 e.linearIndependent _ z k)
    · simp [z]
    · obtain ⟨l, lv, w⟩ := h k z
      rw [mulVec_smul, w]; exact mul_mem (IsIntegralExistsPred k) (mul_mem lv (v1 (k, i)))
  refine ⟨key _ fun k z => ⟨_, (V.valuation_le_one_iff _).1 (u k z).le, hl k⟩, key _ fun k z =>
    ⟨(l k)⁻¹, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, u k z, inv_one]), ?_⟩⟩
  rw [eq_inv_smul_iff₀ (fun w => by simpa [w] using u k z), ← mulVec_smul, ← hl, artin_galois_exists_lem_996 (core_arithmetic_eq_lem_21856 hk)]

theorem matrix_linear_eq_lem_2624 (matrix_linear_iff_lem_120 : matrixMatrixDef_282) (scheme_eq_lem_284 : IsMatrixLinearLtPred68) : IsCoprimeExistsPred16 := fun D C M T o m M0 LinearRecurrenceNs110 is => by
  refine ⟨fun r N U => ?_, matrix_linear_eq_of_prime_val_lem_2 (card_prod_zmod_mem_lem D.n M0) fun p V hp _ al lt N j c => ⟨polynomialRingsDef_2 o (artinGaloisDef_1006 ⟨V, lt⟩ D (M * N) j), fun _ => Iff.rfl,
    matrix_linear_eq_of_prime_coprime_lem is M0 hp c, ?_, fun d η A' cd h l g a => matrix_linear_mem_of_coprime_lem_4 hp.ne_zero h cd ((l g).1 a)⟩, fun c 𝔱 b =>
      matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (matrix_linear_eq_lem_674 matrix_linear_iff_lem_120 b) (coprime_mem_lem M0)) fun p V hp _ ⟨matrix_linear_eq_lem_7212, matrixDef_390⟩ lt N j A δ cN l ty g hg fx => ?_⟩
  · obtain ⟨Δ, a⟩ := matrixLinearDef_1292 o (IsArtinGaloisExistsPred490 D r N) matrix_linear_eq_lem_11574 (fun _ _ => matrix_linear_eq_lem_2674) fun _ => matrix_linear_eq_lem_11194
    refine (matrixLinearDef_1292 o (IsMatrixMemPred4 r N U) ⟨matrix_linear_eq_lem_11574, by simp, by simp⟩ (fun α β h k => ⟨matrix_linear_eq_lem_2674 h.1 k.1, fun x u => ?_, fun x u => ?_⟩)
      fun α h => ⟨matrix_linear_eq_lem_11194 h.1, fun x u => ?_, fun x u => ?_⟩).elim fun Δ' b => ⟨Δ, Δ', a, b⟩
    · rw [← mulVec_mulVec]; exact h.2.1 _ (k.2.1 x u)
    · rw [← mulVec_mulVec, k.2.2 x u, h.2.2 x u]
    · obtain ⟨_, k⟩ := h.1.1
      obtain ⟨z, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (α.mulVecLin.restrict h.2.1) from fun a b e =>
        Subtype.ext ((matrix_linear_exists_lem_1436 k _).symm.trans ((congrArg (α⁻¹ *ᵥ ·.1) e).trans (matrix_linear_exists_lem_1436 k _)))) ⟨x, u⟩
      rw [← show α *ᵥ z.1 = x from congrArg Subtype.val e, matrix_linear_exists_lem_1436 k]; exact z.2
    · exact (congrArg _ (h.2.2 x u).symm).trans (matrix_linear_exists_lem_1436 h.1.1.choose_spec x)
  · rintro rfl coreArithmeticDef_1432 val_iff_lem_160
    have l := matrix_linear_eq_of_prime_coprime_lem (v := ⟨V, lt⟩) (j := 0) is M0 hp c
    have := l.2.2
    have := Fact.mk hp
    have : Finite (m.Γ ⧸ (polynomialRingsDef_2 o (artinGaloisDef_1006 ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) := Nat.finite_of_card_ne_zero (m.op.2 _ l.1)
    obtain ⟨s, h_step_hyp_2702⟩ := exists_prime_orderOf_dvd_card' (G := m.Γ ⧸ (polynomialRingsDef_2 o (artinGaloisDef_1006 ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) p val_iff_lem_160
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
    obtain ⟨γ, u, f⟩ := (artinGaloisDef_1432 is).1 g.2
    obtain ⟨e, e1, e2⟩ := nat_deg_exists_lem hp (card_sum_le_lem_134 al coreArithmeticDef_1432) (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ artin_galois_eq_lem_6518)
    exact e1 (h_step_hyp_2702 ▸ orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (g ^ e)).2 ⟨γ ^ e,
      polynomial_rings_lt_lem_186 (core_arithmetic_exists_lem_1084 (pow_mem u e) (by rwa [pow_zero, mul_one])), (map_pow o.mat g.1 e).trans (by rw [f, map_pow])⟩))
  obtain rfl : A = polynomialRingsDef_2 o (artinGaloisDef_1006 ⟨V, lt⟩ D (M * N) j) := Subgroup.ext l
  have abelianHeightsDef_64 := matrix_linear_eq_of_prime_coprime_lem (v := ⟨V, lt⟩) (j := j) is M0 hp cN
  obtain ⟨γ, hγ, e⟩ := (artinGaloisDef_1432 is).1 hg
  obtain ⟨i, hk⟩ := ty.1
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat (δ * g * δ⁻¹))).1 ⟨_, rfl⟩
  obtain ⟨κ, hκ, w⟩ := scheme_eq_lem_284 D d _ (convex_measure_le_lem_54 ⟨V, lt⟩ D (M * N) j) hd (fun _ a => core_arithmetic_le_lem_6248 (LinearRecurrenceNs110.mul_right N) a.1) (fun a k => by
    rw [map_mul, map_mul, core_arithmetic_eq_of_det_lem_16, e, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_298 C (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 hγ)
      (artin_galois_iff_lem_752.1 (matrix_linear_eq_lem_11738 _ a ▸ artin_galois_eq_lem_4190 (core_arithmetic_eq_lem_25606 hk) (artin_galois_iff_lem_752.2 k))), mulVec_mulVec, core_arithmetic_eq_lem_13728 hk, one_mulVec]) fun y hy => by
    obtain ⟨x, rfl⟩ := o.im.1.ge hy
    obtain ⟨a, ⟨κ, u, w⟩, z⟩ := sum_exists_lem_6 abelianHeightsDef_64.1 abelianHeightsDef_64.2.1 fx x
    exact ⟨κ, u, by rw [← o.eqv, z, artin_galois_mem_lem_242 w]⟩
  replace w : core_arithmetic_eq_lem_5790 γ.1 = (o.mat δ)⁻¹ * core_arithmetic_eq_lem_5790 κ.1 * o.mat δ := e.symm.trans (by
    rw [← show o.mat _ = core_arithmetic_eq_lem_5790 κ.1 from w, ← core_arithmetic_eq_of_det_lem_16, ← map_mul, ← map_mul]; congr 1; group)
  refine ⟨γ, ⟨core_arithmetic_exists_lem_1084 hγ fun a b => ?_, (show matrixMatrixDef_106 γ.1 = _ from w) ▸
    card_prop_lem_20 hp.ne_zero hk (matrix_linear_eq_lem_7212 lt _ ty).1 (matrix_linear_eq_lem_7212 lt _ ty).2 (coprime_eq_lem_20 hκ.1) hκ.2⟩, e⟩
  obtain ⟨Z, z⟩ := core_arithmetic_exists_lem_394 hk
  obtain ⟨Z', z'⟩ := core_arithmetic_exists_lem_394 (core_arithmetic_eq_lem_25606 hk)
  have k : (p ^ i * p ^ i) • (γ.1 - 1) = Z' * (κ.1 - 1) * Z := CoreArithmeticNs1734.K.matrix_eq_lem_362 (show core_arithmetic_eq_lem_5790 _ = core_arithmetic_eq_lem_5790 _ by
    rw [map_nsmul, map_mul, map_mul, map_sub, map_sub, map_one, w, z, z', smul_mul_assoc, smul_mul_smul_comm, mul_sub, sub_mul, mul_one,
      core_arithmetic_eq_lem_21856 hk, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul])
  refine (Nat.isCoprime_iff_coprime.2 ((matrixDef_390.mul_left cN).pow_right (i + i))).dvd_of_dvd_mul_left ?_
  rw [pow_add, ← nsmul_eq_mul, ← Matrix.smul_apply, k]
  simp only [mul_apply]
  exact Finset.dvd_sum fun s _ => (Finset.dvd_sum fun t _ => (core_arithmetic_mem_lem_1012 hκ.1 t s).mul_left _).mul_right _

theorem val_exists_lem_148 {V : ValuationSubring ℂ} {f : T.R} (h : f ∈ m.B V A) : IsIntegral (m.A V ⊤) f :=
  (Subring.closure_le (t := (integralClosure (m.A V ⊤) T.R).toSubring)).2 (fun _ a => a.2) h
theorem matrix_linear_eq_lem_6756 (ta : ConvexMeasureNs1604.IsIdealExistsPred12) (h2 : ConvexMeasureNs1604.IsPolynomialRingsIffPred40) (schemes_curves_eq_lem_2736 : IsIdealExistsPred8) (polynomial_rings_prop_lem_342 : IsMvpolyPolyValIffPred2) (matrixLinearDef_900 : IsCoprimeExistsPred16) : IsCoprimeMemPred6 := fun D C M T o m M0 LinearRecurrenceNs110 is => by
  refine matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (polynomial_rings_prop_lem_342 D C M T o m M0 LinearRecurrenceNs110 is).2 (matrixLinearDef_900 D C M T o m M0 LinearRecurrenceNs110 is).2.1) fun p V _ _ ⟨matrix_linear_le_of_matrix_lem_2, matrixLinearDef_900⟩ lt polynomial_rings_eq_lem_4404 d cd al η h η' hη => ?_
  obtain ⟨G, pt, -⟩ := matrix_linear_le_of_matrix_lem_2 lt
  obtain ⟨k, hk⟩ : ∃ k, ArtinGaloisNs3002 D D (d ^ k) (o.mat η') := by
    obtain ⟨Δ, hΔ⟩ := matrixLinearDef_1292 o (fun α => ∃ k, ArtinGaloisNs3002 D D (d ^ k) α) ⟨0, matrix_iff_lem_14 (pow_pos h.1 0)⟩
      (fun _ _ ⟨a, u⟩ ⟨b, w⟩ => ⟨a + b, pow_add d a b ▸ complex_analytic_prop_lem_10 u w⟩) fun _ => .imp fun _ => core_arithmetic_eq_lem_25606
    exact (hΔ _).1 (Subgroup.zpowers_le.2 ((hΔ η).2 ⟨1, (pow_one d).symm ▸ h⟩) hη)
  have coreArithmeticDef_926 := cd.pow_left k
  obtain ⟨A₀, -, l₀, -, h_step_hyp_45886⟩ := matrixLinearDef_900 lt 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, l, primeDef_258, -⟩ := matrixLinearDef_900 lt _ 0 (coreArithmeticDef_926.pow_left 2)
  have measurableDef_2 := al.elim (fun a => ta T m V p G A l (primeDef_258 rfl (core_arithmetic_lt_lem_556 (core_arithmetic_lt_lem_556 a k) 2))) fun a => a _ A (coreArithmeticDef_926.pow_left 2) iA
  have c₁ : ∀ a ∈ A, η' * a * η'⁻¹ ∈ m.Γ := fun a u => l₀.2.1 (h_step_hyp_45886 _ η' A coreArithmeticDef_926 hk (by rwa [mul_one]) u)
  have c₂ : ∀ a ∈ A, η'⁻¹ * a * η' ∈ m.Γ := fun a u => by
    simpa using l₀.2.1 (h_step_hyp_45886 _ η'⁻¹ A coreArithmeticDef_926 (core_arithmetic_eq_of_det_lem_16 o.mat η' ▸ core_arithmetic_eq_lem_25606 hk) (by rwa [mul_one]) u)
  have iso := h2 T m m V p η' A A o.can.1 G G l.2.1 l.2.1 measurableDef_2 measurableDef_2 c₁ c₂ fun x => by
    rw [← pt, ← pt]
    refine ⟨fun a => o.eqv η' x ▸ polynomial_rings_eq_lem_4404 _ _ _ hk a, fun a => ?_⟩
    have := polynomial_rings_eq_lem_4404 _ _ _ (core_arithmetic_eq_lem_25606 hk) a
    rwa [← core_arithmetic_eq_of_det_lem_16, ← o.eqv, inv_smul_smul] at this
  refine ⟨iso, fun y I τ c i => (schemes_curves_eq_lem_2736 T m V p G A l.1 l.2.1 measurableDef_2).1 y I τ c _ (Subring.subset_closure ⟨fun a u => ?_, val_exists_lem_148
    ((iso.1 _).2 (Subring.subset_closure ⟨fun g a => core_arithmetic_mem_lem_118 m i g (bot_le (a := m.Γ) a),
      isIntegral_algebraMap (x := (⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩ : m.A V ⊤))⟩))⟩)⟩
  rw [← artin_galois_exists_lem_764, show a * η' = η' * (η'⁻¹ * a * η') by group, artin_galois_exists_lem_764, core_arithmetic_mem_lem_118 m i _ (c₂ a u)]
end PureShimura.MatrixLinearNs832.MatrixLinearNs618
