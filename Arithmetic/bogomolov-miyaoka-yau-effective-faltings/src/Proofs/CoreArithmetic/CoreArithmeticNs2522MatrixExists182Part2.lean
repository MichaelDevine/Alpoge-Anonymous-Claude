import Proofs.CoreArithmetic.AbelianHeightsNs338ConvexMeasure26
import Proofs.MatrixLinear.CoreArithmeticNs2522CoreArithmeticNs2934
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixExistsIdealPart2

section

open ExplicitBounds ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Module

variable {K M : artinGaloisDef_1604} [NumberField K] [NumberField M] {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g : ℕ}

theorem matrix_exists_lem_182 {A : SchemesCurvesPointsNs K} {X : MatrixLinearStruct148 M e ε (Fin g)}
    {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {n : Type}
    [Fintype n] [DecidableEq n] (h : AbelianHeightsNs338.ArtinGaloisNs292 A X π) (q : n ≃ AbelianHeightsNs338.CoreArithmeticStruct298
      (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → WittSubspaceStruct296 n →ₗ[ℚ] _) (l : ℕ) (ψ : WittSubspaceStruct296 (Fin g) →ₗ[ℚ] _),
      AbelianHeightsNs338.ArtinGaloisNs3006 X π W φ l ∧
      (∀ γ, AbelianHeightsNs338.IsMatrixLinearEqZeroPred2 A ε γ → AbelianHeightsNs338.IsArtinGaloisPropPred144 ε π φ γ) ∧
        (∀ i a, φ i (ψ a) = a ∨ φ i (ψ a) = 0) ∧ ∀ a, ψ a ∈ submoduleMatrixPrimeDef _ → π a = 0 := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := AbelianHeightsNs338.artin_galois_exists_lem_952 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, ComplexAnalyticNs12 W ∧ IsMatrixPropPred48 W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := core_arithmetic_eq_lem_5754 z.sp
    obtain ⟨-, s, w₂⟩ :=
      det_ne_zero_lem_36 (matrix_linear_prop_lem_1190 fun _ : Fin 8 =>
      X.finrankDef_12.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (wittSubspaceDef_998 a) :)⟩
  have rr : ∀ a, combinatoricsGraphDef_394 q.symm (combinatoricsGraphDef_394 q a) = a := combinatorics_graph_eq_lem_1644 q.symm
  let φ (i : Fin 8) := (IsMatrixLinearEqPred254 i ∘ₗ T.toLinearMap) ∘ₗ combinatoricsGraphDef_394 q.symm
  have pi : ∀ i a, φ i (combinatoricsGraphDef_394 q (T.symm a)) = IsMatrixLinearEqPred254 i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ submoduleMatrixPrimeDef _ := fun a o => by
    simpa only [combinatorics_graph_eq_lem_1644] using combinatorics_graph_mem_lem_72 q
      (z.low (combinatoricsGraphDef_394 q.symm a) o)
  have up : ∀ a ∈ submoduleMatrixPrimeDef _, ∀ i, π (l • φ i a) = 0 :=
    fun a k i => z.up _ (combinatorics_graph_mem_lem_72 q.symm k) i
  have l1 : IsMatrixPropPred48 (W.submatrix q q) W (combinatoricsGraphDef_394 q.symm) := by
    simpa using AbelianHeightsNs338.artin_galois_prop_of_matrix_lem_8 q.symm (W.submatrix q q)
  have iso : CombinatoricsGraphNs302 (W.submatrix q q) X.Ω φ l :=
    ⟨fun i => matrix_linear_prop_of_matrix_lem_240 l1 (matrix_linear_prop_of_matrix_lem_240 lin (matrix_linear_prop_lem_1446 i)),
    fun a b => ((sum_eq_lem_1352 _ _).symm.trans (z.sp _ _)).trans
      (combinatorics_graph_eq_lem_4598 q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, combinatoricsGraphDef_394 q ∘ₗ T.symm.toLinearMap ∘ₗ matrixLinearDef_700
    (m := fun _ : Fin 8 => Fin g) i₀,
    ⟨h, combinatorics_graph_eq_lem_5004 q w, iso, fun x => ⟨_, fun i => pi i (matrixLinearDef_798 x)⟩, low, up⟩,
      fun γ f => ⟨f, ?_⟩,
    fun i a => ?_, fun a o => sl a ?_⟩
  · obtain ⟨c, c0, k⟩ := z.core_arithmetic_ne_zero_lem_554 h f
    refine ⟨c, c0, fun N U d u =>
      ⟨combinatoricsGraphDef_394 q ∘ₗ T.symm.toLinearMap ∘ₗ infPlaceMatrixDef_4 (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ combinatoricsGraphDef_394 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, matrix_linear_eq_lem_5536]
      rfl
    · have := combinatorics_graph_mem_lem_72 q (k N U d u (combinatoricsGraphDef_394 q.symm a) (by
        rw [← map_nsmul]; exact combinatorics_graph_mem_lem_72 q.symm o))
      rwa [map_sub, combinatorics_graph_eq_lem_1644] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, matrix_linear_eq_lem_560, Pi.single_apply]
    exact ite_eq_or_eq _ _ _
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using combinatorics_graph_mem_lem_72 q.symm o

theorem core_arithmetic_mem_lem_254 (Y : MatrixLinearStruct148 K e ε (Fin g)) :
    ∃ X : PolynomialRingsNs1366 g 1 (schemesCurvesDef_498 (e '' K)),
    X.lattice = submoduleMatrixPrimeDef _ ∧ ∀ a : WittSubspaceStruct296 (Fin g), (∀ γ, Y.Φ γ a = a) →
      (a : WittSubspaceStruct296 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem := by
  choose s hs using fun σ : schemesCurvesDef_498 (e '' K) =>
    artin_galois_eq_lem_2418 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let res : schemesCurvesDef_498 (e '' K) →* primeDef_158 K :=
    .mk' s fun σ τ => Subtype.ext (RingEquiv.ext fun z =>
    e.injective ((hs _ z).symm.trans ((congrArg σ.1 (hs τ z)).trans (hs σ _))))
  have law (σ) {N : ℕ} (N₀ : N ≠ 0) : ∃ U, IsWittSubspacePropPred48 ε Y.θ (s σ).1 (N * (2 * N)) U ∧ ∀ a a',
    N • a ∈ submoduleMatrixPrimeDef _ →
      ConvexMeasureNs1152 (Y.Φ (s σ)) (2 * N) a a' → N • U a ∈ submoduleMatrixPrimeDef _ ∧ ∃ l ∈ submoduleMatrixPrimeDef _,
        a' = U a + (2 * N) • l := by
    obtain ⟨U, h₁, h₂⟩ := Y.IsIntegralExistsPred.law (s σ) (N * (2 * N)) (by positivity)
    have div (a : WittSubspaceStruct296 (Fin g)) : (2 * N) • ((2 * N : ℕ) : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
    exact ⟨U, h₁, fun a a' ha h => ⟨map_nsmul U N a ▸ h₁.1 _ ha, _,
      QuotientAddGroup.eq_iff_sub_mem.1
      (h.symm.trans (h₂ _ (by rwa [mul_smul, div]))), by
        rw [smul_sub, ← map_nsmul, div, div, add_sub_cancel]⟩⟩
  have c₀ : Y.c ≠ 0 := (combinatorics_graph_ne_zero_lem_124 Y.finrankDef_12 0).elim fun _ => left_ne_zero_of_mul
  let F (a : MatrixStruct42 (Fin g)) := Y.c⁻¹ * matrixDef_518 Y.Ω ((2 : ℝ) • a)
  have value (a) : F (wittSubspaceDef_998 a) = e (Y.θ (2 • a)) := by
    rw [← inv_mul_cancel_left₀ c₀ (e _), ← Y.finrankDef_12.mvpolyPolyDef_720, combinatorics_graph_eq_lem_2096]
    rfl
  have form : MatrixLinearNs1424 Y.Ω (submoduleMatrixPrimeDef _) (2 ^ 2) F := by
    obtain ⟨f, hf, h⟩ := Y.finrankDef_12.sg.complex_analytic_prop_lem_72
    refine ⟨⟨fun z => Y.c⁻¹ * f ((2 : ℂ) • z), by fun_prop, fun a => ?_⟩,
      fun l hl => funext fun a => ?_⟩
    · simp only [F, h, Prod.smul_fst, matrix_linear_eq_lem_13950, matrix_linear_eq_lem_10492, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [mul_left_comm]
      congr 2
      push_cast
      ring
    obtain ⟨m, hm⟩ := complex_analytic_iff_lem_10.1 hl
    have := congrFun (combinatorics_graph_eq_lem_6366 Y.finrankDef_12.sg m) ((2 : ℝ) • a)
    simp only [F, complex_analytic_prop_lem_48, hm, smul_add, core_arithmetic_eq_lem_12668,
      core_arithmetic_eq_lem_21946] at this ⊢
    rw [← this, mul_left_comm]
    congr 3
    push_cast
    ring
  refine ⟨⟨Y.Ω, submoduleMatrixPrimeDef _, Y.Φ.comp res, Y.finrankDef_12.sg, one_ne_zero, le_rfl, fun l hl =>
    nsmul_mem hl 1, fun σ a b => ?_,
    fun σ => ⟨2, two_ne_zero, F, fun z => ?_, F, form, form, fun a => ?_⟩⟩, rfl, fun a h σ => h _⟩
  · obtain ⟨m, m₀, hm⟩ := complex_analytic_ne_zero_lem_14 a
    obtain ⟨n, n₀, hn⟩ := complex_analytic_ne_zero_lem_14 b
    replace hm := artin_galois_mem_lem_204 (dvd_mul_right m n) hm
    replace hn := artin_galois_mem_lem_204 (dvd_mul_left n m) hn
    obtain ⟨U, act, h⟩ := law σ (mul_ne_zero m₀ n₀)
    refine ⟨2 * (m * n), by positivity, fun a' b' ha hb => ?_⟩
    obtain ⟨matrixLinearDef_96, l, hl, rfl⟩ := h _ _ hm ha
    obtain ⟨ub, l', hl', rfl⟩ := h _ _ hn hb
    obtain ⟨x, hx⟩ := matrix_linear_eq_lem_7478 hl ub
    obtain ⟨y, hy⟩ := matrix_linear_eq_lem_7478 matrixLinearDef_96 hl'
    obtain ⟨z, hz⟩ := matrix_linear_eq_lem_7478 hl hl'
    rw [← Y.finrankDef_12.ex, hs, (act.2 a (artin_galois_mem_lem_204 (dvd_mul_right _ _) hm)).2 b
      (artin_galois_mem_lem_204 (dvd_mul_right _ _) hn), Y.finrankDef_12.ex]
    generalize m * n = N at hx hy
    refine (core_arithmetic_eq_lem_5658 (x + y + 2 * N ^ 2 * z) ?_).symm
    simp only [wittSubspaceDef_194, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul] at hx hy hz ⊢
    norm_cast
    simp only [nsmul_eq_mul] at hx hy ⊢
    push_cast
    linear_combination 2 * hx + 2 * hy + 4 * N ^ 2 * hz
  · obtain ⟨b, hb⟩ := combinatorics_graph_ne_zero_lem_124 Y.finrankDef_12 0
    obtain ⟨a, ha⟩ := matrix_linear_exists_lem_1340 two_ne_zero (wittSubspaceDef_624 b)
    exact hb (by rw [ha]; simp [combinatoricsGraphDef_570,
      (map_eq_zero e).1 ((value a).symm.trans (congrFun z _)), -nsmul_eq_mul])
  obtain ⟨N, N₀, hN⟩ := complex_analytic_ne_zero_lem_14 a
  obtain ⟨U, act, h⟩ := law σ N₀
  refine ⟨2 * N, by positivity, fun a' ha => ?_⟩
  obtain ⟨matrixLinearDef_96, l, hl, rfl⟩ := h _ _ hN ha
  obtain ⟨x, hx⟩ := matrix_linear_eq_lem_7478 hl matrixLinearDef_96
  rw [value, hs,
    (act.2 _ (artin_galois_mem_lem_204 (dvd_mul_right _ _)
    (smul_comm 2 N a ▸ nsmul_mem hN 2))).1, map_nsmul, ← value,
    ← congrFun (form.2 _ (nsmul_mem hl (2 * N))) (wittSubspaceDef_998 (U a)), complex_analytic_prop_lem_48,
      core_arithmetic_eq_lem_4126, core_arithmetic_eq_lem_5658 (t := 0) (4 * x), matrix_linear_ne_zero_lem_794,
    one_mul]
  replace hx := (core_arithmetic_eq_lem_8998 _ _).trans (congrArg _ hx)
  rw [combinatorics_graph_eq_lem_2096, core_arithmetic_eq_lem_21946] at hx
  rw [combinatorics_graph_eq_lem_2096, core_arithmetic_eq_lem_12668]
  norm_cast
  push_cast at hx ⊢
  linear_combination 8 * hx

theorem finrank_ne_zero_lem_16 :
    (schemesCurvesDef_498 (e '' K)).index ≠ 0 ∧ (schemesCurvesDef_498 (e '' K)).index ≤ Module.finrank ℚ K := by
  have inj : Function.Injective fun q : RingAut ℂ ⧸ schemesCurvesDef_498 (e '' K) =>
      (q.out : ℂ →+* ℂ).comp (e.comp (algebraMap K artinGaloisDef_782)) := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact q.out.symm_apply_eq.2 (RingHom.congr_fun h ⟨z, hz⟩).symm
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ inj).trans_eq
    (Nat.card_eq_fintype_card.trans (NumberField.Embeddings.card K ℂ))⟩

theorem core_arithmetic_eq_lem_10372 : IsFinrankComputableNcardExistsPred := by
  refine ⟨fun t => (8 ^ (2 * t)).factorial * (t * 16), by fun_prop, fun t K _ A ht => ?_⟩
  have : Algebra.IsAlgebraic ℚ artinGaloisDef_782 := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : artinGaloisDef_782 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := ArtinGaloisNs1422.matrix_linear_eq_lem_8518 e
  obtain ⟨_, _, X, π, k⟩ :=
    AbelianHeightsNs338.schemes_curves_exists_lem_258 (g := schemesCurvesDef_674 A) (AbelianHeightsNs338.matrixDef_248 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := matrix_exists_lem_182 (n := Fin (8 * schemesCurvesDef_674 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, logDef_28, -⟩ :=
    ArtinGaloisNs2628.artin_galois_mem_of_finrank_lem (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, wittSubspaceDef_304, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h_dvd_hyp_98 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := schemes_curves_finite_lem_40 matrix_eq_lem_1900
    (AbelianHeightsNs338.matrixDef_248 A) h_dvd_hyp_98
  obtain ⟨L, _, le₂, logDef_44, fix⟩ := ArtinGaloisNs2628.artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (primeDef_158 K) (SchemesCurvesStruct92 (AbelianHeightsNs338.matrixDef_248 A))).comp
      (core_arithmetic_prop_of_inj_lem le₁)) fin
    ((matrix_eq_lem_1900 _ (AbelianHeightsNs338.matrixDef_248 A) _ h_dvd_hyp_98).2.le.trans
      (Nat.pow_le_pow_right h_dvd_hyp_98.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht))))
        ((schemes_curves_mem_lem_170 fin).imp fun S k γ => k (core_arithmetic_prop_of_inj_lem le₁ γ))
  obtain ⟨Y, -, hY, -⟩ :=
    z.convexMeasureDef_26 (le₁.trans le₂) fun γ => lift _ ⟨(fix (core_arithmetic_prop_of_inj_lem le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, polynomial_rings_ne_zero_of_matrix_abs_lem, IsConvexMeasureExistsPred82⟩ := core_arithmetic_mem_lem_254 Y
  choose! a ha using k.combinatorics_graph_eq_lem_462
  refine ⟨_, Z, finrank_ne_zero_lem_16.1, finrank_ne_zero_lem_16.2.trans (logDef_44.trans (Nat.mul_le_mul_left _ (logDef_28.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P =>
      ψ (a P))
      (fun P hP => IsConvexMeasureExistsPred82 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, polynomial_rings_ne_zero_of_matrix_abs_lem, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem PolynomialRingsNs1366.matrixLinearDef_40 (X : PolynomialRingsNs1366 g k Γ) {W : Matrix (Fin h) (Fin h) ℂ}
    (hW : ComplexAnalyticNs12 W) {ι : Type} [Fintype ι]
    {φ : ι → WittSubspaceStruct296 (Fin h) →ₗ[ℚ] WittSubspaceStruct296 (Fin g)} (linear : ∀ i,
      ∃ N : Matrix (Fin g) (Fin h) ℂ, ∀ a,
      matrixDef_640 X.Ω (wittSubspaceDef_998 (φ i a)) = N *ᵥ matrixDef_640 W (wittSubspaceDef_998 a))
        (isometry : ∀ a b, ∑ i, wittSubspaceDef_194 (φ i a) (φ i b) = wittSubspaceDef_194 a b)
    {L : AddSubgroup (WittSubspaceStruct296 (Fin h))} {l : ℕ} (l₀ : l ≠ 0) (up : ∀ a ∈ L, ∀ i,
      l • φ i a ∈ X.lattice) (σ : Γ)
    {u : AddMonoid.End (WittSubspaceStruct296 (Fin h) ⧸ L)} (h_subset_hyp_244 : ∀ a a' : WittSubspaceStruct296 (Fin h), u a = a' →
      ∀ i,
      X.action σ (l • φ i a : WittSubspaceStruct296 (Fin g)) = (l • φ i a' : WittSubspaceStruct296 (Fin g))) :
    (∀ a b, ∃ n ≠ 0, ∀ a' b', ConvexMeasureNs1152 u n a a' → ConvexMeasureNs1152 u n b b' →
      σ.1 (wittSubspaceDef_304 (wittSubspaceDef_194 a b : ℚ)) = wittSubspaceDef_304 (wittSubspaceDef_194 a' b' : ℚ)) ∧
      ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', MatrixLinearNs1424 W L (r ^ 2) F ∧ MatrixLinearNs1424 W L (r ^ 2) F' ∧
        CoreArithmeticNs1308 σ.1 u F F' := by
  have power (f : ι → ℂ) : wittSubspaceDef_304 (∑ i, f i) = ∏ i, wittSubspaceDef_304 (f i) := by
    rw [wittSubspaceDef_304, Finset.mul_sum, Complex.exp_sum]
    rfl
  have core_arithmetic_exists_lem_1016 (n : ι → ℕ) (n₀ : ∀ i, n i ≠ 0) (s : ℕ) {a a'} (m : ConvexMeasureNs1152 u ((∏ i, n i) * l) a a')
    (i) :
      ConvexMeasureNs1152 (X.action σ) (n i) (s • φ i a) (s • φ i a') := by
    have z := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n₀ i
    refine ConvexMeasureNs1152.polynomial_rings_eq_lem_88 z (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) ?_
    have e (x) : ((∏ i, n i : ℕ) : ℚ)⁻¹ • s • φ i x = s • l • φ i
      ((((∏ i, n i) * l : ℕ) : ℚ)⁻¹ • x) := by
      rw [smul_comm, map_smul, ← Nat.cast_smul_eq_nsmul ℚ l, smul_smul (l : ℚ), Nat.cast_mul,
        _root_.mul_inv_rev,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 l₀)]
    rw [ConvexMeasureNs1152, e, e, QuotientAddGroup.mk_nsmul, map_nsmul, h_subset_hyp_244 _ _ m,
      QuotientAddGroup.mk_nsmul _ _ s]
  refine ⟨fun a b => ?_, ?_⟩
  · choose n n₀ hn using fun i => X.pairing σ (φ i a) (φ i b)
    refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀,
      fun a' b' ha hb => ?_⟩
    rw [← isometry, ← isometry a', Rat.cast_sum, Rat.cast_sum, power, power, map_prod]
    exact Finset.prod_congr rfl fun i _ => hn i _ _ (by simpa using core_arithmetic_exists_lem_1016 n n₀ 1 ha i) (by
      simpa using core_arithmetic_exists_lem_1016 n n₀ 1 hb i)
  obtain ⟨r, r₀, F, F₀, F', hF, hF', c⟩ := X.conjugate σ
  obtain ⟨t, ht⟩ := not_forall.1 (mt (matrix_linear_ne_zero_lem_384 X.absDef_314 hF.1) F₀)
  obtain ⟨m, m₀, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ m • t ∈ X.lattice :=
    (complex_analytic_ne_zero_lem_14 t).elim fun m hm =>
    ⟨k * m, mul_ne_zero X.ne_zero hm.1, mul_smul k m t ▸ X.exponent _ hm.2⟩
  obtain ⟨t', move⟩ := X.polynomial_rings_exists_lem_268 σ (mul_ne_zero two_ne_zero m₀) t
  have hm' : m • t' ∈ X.lattice := by
    have := ConvexMeasureNs1152.polynomial_rings_eq_lem_88 (mul_ne_zero two_ne_zero m₀) (one_dvd _) move
    simp only [ConvexMeasureNs1152, Nat.cast_one, inv_one, one_smul] at this
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at hm ⊢
    rw [← this, ← map_nsmul, hm, map_zero]
  choose T hT using fun i => combinatorics_graph_eq_lem_2042 ((m * l) • φ i)
  choose A hA using linear
  have s (x y) :
    ∑ i, (r ^ 2 : ℕ) * wittSubspaceDef_82 (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * wittSubspaceDef_82 x
    y :=
    core_arithmetic_exists_lem_1378.induction_on₂ (p := fun x y => ∑ i,
      (r ^ 2 : ℕ) * wittSubspaceDef_82 (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * wittSubspaceDef_82 x y)
      (isClosed_eq (by unfold wittSubspaceDef_82; fun_prop) (by
        unfold wittSubspaceDef_82; fun_prop)) (fun a b => by
        simp only [hT, core_arithmetic_eq_lem_8998]
        rw [← isometry, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [matrix_linear_exists_lem_684, LinearMap.smul_apply, map_nsmul]
        simp only [nsmul_eq_mul]
        push_cast
        ring) x y
  have form {G x} (hG : MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) G) (hx : m • x ∈ X.lattice) :
      MatrixLinearNs1424 W L ((r * (m * l)) ^ 2) fun a => ∏ i,
        complex_analytic_prop_lem_48 (r ^ 2 : ℕ) (wittSubspaceDef_998 x) G (T i a) := by
    have small := MatrixLinearNs1424.matrix_linear_prop_lem_16 (L := X.lattice.map (nsmulAddMonoidHom m)) (t := x) X.absDef_314
      ⟨hG.1, fun _ ⟨y, hy, e⟩ => e ▸ hG.2 _ (nsmul_mem hy m)⟩ fun _ ⟨y, hy, e⟩ => by
        obtain ⟨z, hz⟩ := complex_analytic_eq_lem_670 (X.le hx) (X.le hy)
        refine ⟨(r ^ 2 : ℕ) * z, ?_⟩
        simp only [← e, Int.cast_mul, Int.cast_natCast, ← hz, matrix_linear_exists_lem_684,
          nsmulAddMonoidHom_apply, map_nsmul,
          LinearMap.smul_apply]
    refine ⟨ComplexAnalyticNs112.sum_prod_mem_of_mvpoly_poly_lem hW (l := fun _ => (r ^ 2 : ℕ)) (fun _ => X.absDef_314) (fun _ =>
      small.1) (fun i => (T i).toLinearMap)
      (fun i => (m * l) • A i) (fun i x => core_arithmetic_exists_lem_1378.induction_on (p := fun x =>
        matrixDef_640 X.Ω (T i x) =
        ((m * l) • A i) *ᵥ matrixDef_640 W x) x (isClosed_eq (by
          unfold matrixDef_640 matrixDef_856; fun_prop) (by
            unfold matrixDef_640 matrixDef_856; fun_prop))
          fun a => ?_) s, fun w hw => funext fun x => ?_⟩
    · obtain ⟨P, hP⟩ := X.absDef_314.complex_analytic_eq_lem_676
      rw [hT, smul_mulVec, ← hA, ← hP, ← map_nsmul]
      exact congrArg P (map_nsmul (AddMonoidHom.mk' wittSubspaceDef_998 core_arithmetic_eq_lem_4126) _ _)
    rw [complex_analytic_prop_lem_48, ← Complex.ofReal_mul, ← s, Complex.ofReal_sum, power,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, hT, Complex.ofReal_mul]
    exact congrFun (small.2 _ ⟨_, up w hw i, (mul_smul m l _).symm⟩) _
  refine ⟨_, mul_ne_zero r₀ (mul_ne_zero m₀ l₀), _, Function.ne_iff.2 ⟨0,
    Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (matrix_linear_ne_zero_lem_250 _) (by rwa [map_zero, zero_add])⟩, _, form hF hm, form hF' hm',
      fun a => ?_⟩
  choose n n₀ hn using fun i => core_arithmetic_prop_lem_3394 hF' c m₀ hm move ((m * l) • φ i a)
  refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' ha =>
    ?_⟩
  simp only [map_prod, hT]
  exact Finset.prod_congr rfl fun i _ => hn i _ (core_arithmetic_exists_lem_1016 n n₀ _ ha i)

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g : ℕ}

private def disjointDef (g : ℕ) : (Fin g ⊕ Fin g → ℚ) ≃ₗ[ℚ] WittSubspaceStruct296 (Fin g) :=
  LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ

private theorem core_arithmetic_eq_of_matrix_lem_354 (Ω : Matrix (Fin g) (Fin g) ℂ) (x) :
    matrixDef_640 Ω (wittSubspaceDef_998 (disjointDef g x)) = matrixMatrixDef_136 Ω *ᵥ ((↑) ∘ x) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem core_arithmetic_iff_lem_992 (x y) :
    wittSubspaceDef_194 (disjointDef g x) (disjointDef g y) = x ⬝ᵥ -J (Fin g) ℚ *ᵥ y := by
  rw [neg_mulVec, J, fromBlocks_mulVec]
  simp [disjointDef, wittSubspaceDef_194, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem core_arithmetic_eq_lem_21822 {x} : disjointDef g x ∈ submoduleMatrixPrimeDef _ ↔ ∃ m : _ → ℤ, x = (↑) ∘ m := by
  simp only [funext_iff, Function.comp_apply, ← Classical.skolem (p := fun i (z : ℤ) => x i = z)]
  simp [submoduleMatrixPrimeDef, disjointDef, AddSubgroup.mem_prod, AddSubgroup.mem_pi,
    AddSubgroup.mem_zmultiples_iff, eq_comm]

theorem matrix_exists_lem_108 {Ω N : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : ComplexAnalyticNs12 Ω)
    {p : WittSubspaceStruct296 (Fin g) →ₗ[ℚ] WittSubspaceStruct296 (Fin g)}
    (linear : ∀ a, matrixDef_640 Ω (wittSubspaceDef_998 (p a)) = N *ᵥ matrixDef_640 Ω (wittSubspaceDef_998 a))
      (idempotent : ∀ a, p (p a) = p a) (proper : p ≠ .id)
    {d : ℕ} (d₀ : d ≠ 0) (integral : ∀ l ∈ submoduleMatrixPrimeDef _, d • p l ∈ submoduleMatrixPrimeDef _) :
    ∃ h < g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ)
      (φ : WittSubspaceStruct296 (Fin h) →ₗ[ℚ] WittSubspaceStruct296 (Fin g))
      (ψ : WittSubspaceStruct296 (Fin g) →ₗ[ℚ] WittSubspaceStruct296 (Fin h)), ComplexAnalyticNs12 W ∧
        (∀ a, matrixDef_640 Ω (wittSubspaceDef_998 (φ a)) = M *ᵥ matrixDef_640 W (wittSubspaceDef_998 a)) ∧
      (∀ a b, wittSubspaceDef_194 (φ a) (φ b) = wittSubspaceDef_194 a b) ∧ (∀ a, φ (ψ a) = p a) ∧
        (∀ a, ψ (φ a) = a) ∧ ∀ a, φ a ∈ submoduleMatrixPrimeDef _ → a ∈ submoduleMatrixPrimeDef _ := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℚ) (x : β → ℚ) :
      ((↑) : ℚ → ℂ) ∘ (X *ᵥ x) = X.map (↑) *ᵥ ((↑) ∘ x) := by
    ext; simp [mulVec, dotProduct]
  obtain ⟨E, hE⟩ : ∃ E : Matrix _ _ ℚ, ∀ x, disjointDef g (E *ᵥ x) = p (disjointDef g x) :=
    ⟨LinearMap.toMatrix' ((disjointDef g).symm.conj p), fun x => by simp [LinearEquiv.conj_apply]⟩
  choose m hm using fun i => (core_arithmetic_eq_lem_21822 (x := d • E *ᵥ ((↑) ∘ (Pi.single i 1 : _ → ℤ)))).1 (by
    rw [map_nsmul, hE]; exact integral _ (core_arithmetic_eq_lem_21822.2 ⟨_, rfl⟩))
  have he : (of fun a b => m b a).map (↑) = (d : ℚ) • E := by
    ext a b
    simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun (hm b) a).symm
  generalize (of fun a b => m b a) = e at he
  have matrixDef_724 : E * E = E := ext_iff_mulVec.2 fun x => (disjointDef g).injective (by
    rw [← mulVec_mulVec, hE, hE, idempotent])
  obtain ⟨h, le, W, M, Φ, Ψ, hW, period, form, range, inv, int⟩ :=
    matrix_exists_lem_50 (Rat.castHom ℂ)
    (N := N) (e := e) h_step_hyp_61992 (Int.natCast_ne_zero.2 d₀) (Matrix.map_injective (Int.cast_injective
      (α := ℚ)) (by
      change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_mul, natCast_zsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix e = _ from he,
        Matrix.smul_mul,
        Matrix.mul_smul, matrixDef_724, Nat.cast_smul_eq_nsmul])) (by
      have : matrixMatrixDef_136 Ω * E.map ((↑) : ℚ → ℂ) = N * matrixMatrixDef_136 Ω := by
        ext a b
        have := linear (disjointDef g (Pi.single b 1))
        rw [← hE, core_arithmetic_eq_of_matrix_lem_354, core_arithmetic_eq_of_matrix_lem_354, cast, mulVec_mulVec, mulVec_mulVec,
          show ((↑) : ℚ → ℂ) ∘ Pi.single b 1 =
          Pi.single b 1 by
            ext; simp [Pi.single_apply, apply_ite], mulVec_single_one, mulVec_single_one] at this
        exact congrFun this a
      rw [← this, ← Matrix.mul_smul]
      congr 1
      ext a b
      simpa using congrArg ((↑) : ℚ → ℂ) (congrFun₂ he a b))
  replace range : Φ * Ψ = E :=
    smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 d₀) (range.trans he)
  refine ⟨h, le.lt_of_ne ?_, W, M, disjointDef g ∘ₗ Φ.mulVecLin ∘ₗ (disjointDef h).symm,
    disjointDef h ∘ₗ Ψ.mulVecLin ∘ₗ (disjointDef g).symm, hW, (disjointDef h).surjective.forall.2 fun x => ?_,
    (disjointDef h).surjective.forall₂.2 fun x y => ?_, (disjointDef g).surjective.forall.2 fun x => by
      simp [range, hE],
    fun a => by simp [inv], (disjointDef h).surjective.forall.2 fun x hx => ?_⟩
  · rintro rfl
    refine proper (LinearMap.ext ((disjointDef h).surjective.forall.2 fun x => ?_))
    rw [← hE, ← range, mul_eq_one_comm.1 inv, one_mulVec, LinearMap.id_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      mulVecLin_apply, core_arithmetic_eq_of_matrix_lem_354,
      cast, mulVec_mulVec]
    exact congrArg (· *ᵥ _) period
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      mulVecLin_apply, core_arithmetic_iff_lem_992]
    rw [← form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  · obtain ⟨n, hn⟩ := (core_arithmetic_eq_lem_21822 (x := Φ *ᵥ x)).1 (by simpa using hx)
    exact core_arithmetic_eq_lem_21822.2 (int x n hn)

theorem core_arithmetic_eq_of_inj_lem_68 {G A B : Type} [Monoid G] [AddCommGroup A] [AddCommGroup B]
    (ρ : G →* AddMonoid.End B)
    {ι : A →+ B} (inj : Function.Injective ι) (schemes_curves_eq_lem_248 : ∀ σ a, ∃ a', ι a' = ρ σ (ι a)) :
    ∃ ρ' : G →* AddMonoid.End A, ∀ σ a, ι (ρ' σ a) = ρ σ (ι a) := by
  choose u hu using schemes_curves_eq_lem_248
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (u σ) fun a b => inj (by simp only [map_add, hu]),
    AddMonoidHom.ext fun a => inj ((hu 1 a).trans (by rw [map_one]; rfl))⟩,
    fun σ τ => AddMonoidHom.ext fun a => inj ((hu _ a).trans (by
      rw [map_mul]; exact ((hu σ _).trans (congrArg _ (hu τ a))).symm))⟩, hu⟩

theorem core_arithmetic_eq_lem_17762 : IsNcardAbsExistsPred18 := by
  intro g k c Γ X p c₀ hp
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ submoduleMatrixPrimeDef (Fin g)) : (c * k) • p l ∈ submoduleMatrixPrimeDef _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    matrix_exists_lem_108 X.absDef_314 hN hp.idempotent hp.proper
      (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : WittSubspaceStruct296 (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι :=
    (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := core_arithmetic_eq_of_inj_lem_68 X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.schemes_curves_eq_lem_248 σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.matrixLinearDef_40 hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by
    simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  refine ⟨h, lt, ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀, fun a ha =>
    int a (X.le ha),
    fun l hl => ?_, fun σ => (law σ).1, fun σ => (law σ).2⟩,
      (Set.encard_le_encard ?_).trans (Set.encard_image_le ι _)⟩
  · change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (core_arithmetic_mem_lem_446 fun m hm =>
      (core_arithmetic_eq_lem_9014 (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, core_arithmetic_eq_lem_14402, hp.adjoint, keep, core_arithmetic_eq_lem_11608]
  · rintro y ⟨hy, a, rfl⟩
    exact ⟨ψ a, fun σ => inj (by rw [hu, hι, range, hy σ]), by rw [hι, range]⟩

end CoreArithmeticNs2522

end
