import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinearNs1424
import Proofs.ArtinGalois.ArtinGaloisNs2628ArtinGaloisIff
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId

namespace CoreArithmeticNs2522

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 ArtinGaloisNs2628

variable {K M : AlgClosureLoc10} [NumberField K] [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ}

private theorem matrix_exists_lem_182 {A : SchemesCurvesNs602 K} {X : Ab M e ε (Fin g)} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {n : Type}
    [Fintype n] [DecidableEq n] (h : CoreArithmeticNs1276 A X π) (q : n ≃ CoreArithmeticNs2670 (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → PolynomialRingsStruct384 n →ₗ[ℚ] _) (l : ℕ) (ψ : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] _), CoreArithmeticNs1252 X π W φ l ∧
      (∀ γ, SchemesCurvesNs450 A ε γ → SchemesCurvesNs922 ε π φ γ) ∧ (∀ i a, φ i (ψ a) = a ∨ φ i (ψ a) = 0) ∧ ∀ a, ψ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → π a = 0 := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := artin_galois_exists_lem_550 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, MatrixLinearNs1282 W ∧ IsMatrixMatrixExistsPred6 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := core_arithmetic_eq_lem_18712 z.sp
    obtain ⟨-, s, w₂⟩ := det_ne_zero_lem_80 (core_arithmetic_eq_lem_17372 fun _ : Fin 8 => X.finrankDef_12.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (linear_recurrence_eq_of_computable_lem a) :)⟩
  have rr : ∀ a, coreArithmeticDef_224 q.symm (coreArithmeticDef_224 q a) = a := core_arithmetic_lt_lem_486 q.symm
  let φ (i : Fin 8) := (matrix_linear_iff_of_submodule_lem_24 i ∘ₗ T.toLinearMap) ∘ₗ coreArithmeticDef_224 q.symm
  have pi : ∀ i a, φ i (coreArithmeticDef_224 q (T.symm a)) = matrix_linear_iff_of_submodule_lem_24 i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := fun a o => by
    simpa only [core_arithmetic_lt_lem_486] using core_arithmetic_mem_lem_488 q (z.low (coreArithmeticDef_224 q.symm a) o)
  have up : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (core_arithmetic_mem_lem_488 q.symm k) i
  have l1 : IsMatrixMatrixExistsPred6 (W.submatrix q q) W (coreArithmeticDef_224 q.symm) := by
    simpa using matrix_exists_lem_286 q.symm (W.submatrix q q)
  have iso : MatrixLinearNs62 (W.submatrix q q) X.Ω φ l := ⟨fun i => core_arithmetic_prop_of_matrix_lem_56 l1 (core_arithmetic_prop_of_matrix_lem_56 lin (matrix_eq_lem_2846 i)),
    fun a b => ((sum_iff_lem_24 _ _).symm.trans (z.sp _ _)).trans (matrix_eq_lem_194 q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, coreArithmeticDef_224 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    ⟨h, core_arithmetic_eq_lem_10964 q w, iso, fun x => ⟨_, fun i => pi i (core_arithmetic_exists_of_log_surj_lem x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    fun i a => ?_, fun a o => sl a ?_⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨coreArithmeticDef_224 q ∘ₗ T.symm.toLinearMap ∘ₗ coreArithmeticDef_856 (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ coreArithmeticDef_224 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, core_arithmetic_eq_lem_15634]
      rfl
    · have := core_arithmetic_mem_lem_488 q (k N U d u (coreArithmeticDef_224 q.symm a) (by rw [← map_nsmul]; exact core_arithmetic_mem_lem_488 q.symm o))
      rwa [map_sub, core_arithmetic_lt_lem_486] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, core_arithmetic_eq_lem_18462, Pi.single_apply]
    exact ite_eq_or_eq _ _ _
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using core_arithmetic_mem_lem_488 q.symm o

private theorem core_arithmetic_mem_lem_374 (Y : Ab K e ε (Fin g)) : ∃ X : PolynomialRingsNs1366 g 1 (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)),
    X.lattice = MatrixLinearNs2444 _ ∧ ∀ a : PolynomialRingsStruct384 (Fin g), (∀ γ, Y.Φ γ a = a) → (a : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem := by
  choose s hs using fun σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K) => artin_galois_eq_lem_5200 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let res : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K) →* CoreArithmeticNs92 K := .mk' s fun σ τ => Subtype.ext (RingEquiv.ext fun z =>
    e.injective ((hs _ z).symm.trans ((congrArg σ.1 (hs τ z)).trans (hs σ _))))
  have law (σ) {N : ℕ} (N₀ : N ≠ 0) : ∃ U, SchemesCurvesNs286.IsCoreArithmeticPropPred12 ε Y.θ (s σ).1 (N * (2 * N)) U ∧ ∀ a a', N • a ∈ MatrixLinearNs2444 _ →
      ConvexMeasureNs1152 (Y.Φ (s σ)) (2 * N) a a' → N • U a ∈ MatrixLinearNs2444 _ ∧ ∃ l ∈ MatrixLinearNs2444 _, a' = U a + (2 * N) • l := by
    obtain ⟨U, h₁, h₂⟩ := Y.IsIntegralExistsPred.law (s σ) (N * (2 * N)) (by positivity)
    have div (a : PolynomialRingsStruct384 (Fin g)) : (2 * N) • ((2 * N : ℕ) : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
    exact ⟨U, h₁, fun a a' ha h => ⟨map_nsmul U N a ▸ h₁.1 _ ha, _, QuotientAddGroup.eq_iff_sub_mem.1
      (h.symm.trans (h₂ _ (by rwa [mul_smul, div]))), by rw [smul_sub, ← map_nsmul, div, div, add_sub_cancel]⟩⟩
  have c₀ : Y.c ≠ 0 := (sum_exists_lem_110 Y.finrankDef_12 0).elim fun _ => left_ne_zero_of_mul
  let F (a : V (Fin g)) := Y.c⁻¹ * CoreArithmeticNs1748 Y.Ω ((2 : ℝ) • a)
  have value (a) : F (linear_recurrence_eq_of_computable_lem a) = e (Y.θ (2 • a)) := by
    rw [← inv_mul_cancel_left₀ c₀ (e _), ← Y.finrankDef_12.mvpolyPolyDef_720, combinatorics_graph_exists_lem_78]
    rfl
  have form : MatrixLinearNs1424 Y.Ω (MatrixLinearNs2444 _) (2 ^ 2) F := by
    obtain ⟨f, hf, h⟩ := Y.finrankDef_12.sg.artin_galois_prop_lem_1672
    refine ⟨⟨fun z => Y.c⁻¹ * f ((2 : ℂ) • z), by fun_prop, fun a => ?_⟩,
      fun l hl => funext fun a => ?_⟩
    · simp only [F, h, Prod.smul_fst, matrix_linear_eq_lem_558, matrix_linear_eq_lem_5394, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [mul_left_comm]
      congr 2
      push_cast
      ring
    obtain ⟨m, hm⟩ := CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 hl
    have := congrFun (combinatorics_graph_eq_lem_898 Y.finrankDef_12.sg m) ((2 : ℝ) • a)
    simp only [F, mvpoly_poly_eq_lem_4, hm, smul_add, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888] at this ⊢
    rw [← this, mul_left_comm]
    congr 3
    push_cast
    ring
  refine ⟨⟨Y.Ω, MatrixLinearNs2444 _, Y.Φ.comp res, Y.finrankDef_12.sg, one_ne_zero, le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_,
    fun σ => ⟨2, two_ne_zero, F, fun z => ?_, F, form, form, fun a => ?_⟩⟩, rfl, fun a h σ => h _⟩
  · obtain ⟨m, m₀, hm⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    obtain ⟨n, n₀, hn⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 b
    replace hm := artin_galois_ne_zero_lem_182 (dvd_mul_right m n) hm
    replace hn := artin_galois_ne_zero_lem_182 (dvd_mul_left n m) hn
    obtain ⟨U, act, h⟩ := law σ (mul_ne_zero m₀ n₀)
    refine ⟨2 * (m * n), by positivity, fun a' b' ha hb => ?_⟩
    obtain ⟨matrixLinearDef_96, l, hl, rfl⟩ := h _ _ hm ha
    obtain ⟨ub, l', hl', rfl⟩ := h _ _ hn hb
    obtain ⟨x, hx⟩ := sum_eq_zero_lem_48 hl ub
    obtain ⟨y, hy⟩ := sum_eq_zero_lem_48 matrixLinearDef_96 hl'
    obtain ⟨z, hz⟩ := sum_eq_zero_lem_48 hl hl'
    rw [← Y.finrankDef_12.ex, hs, (act.2 a (artin_galois_ne_zero_lem_182 (dvd_mul_right _ _) hm)).2 b (artin_galois_ne_zero_lem_182 (dvd_mul_right _ _) hn), Y.finrankDef_12.ex]
    generalize m * n = N at hx hy
    refine (PolynomialRingsNs1402.complex_analytic_exists_lem_2 (x + y + 2 * N ^ 2 * z) ?_).symm
    simp only [IsMatrixSumEqPred2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul] at hx hy hz ⊢
    norm_cast
    simp only [nsmul_eq_mul] at hx hy ⊢
    push_cast
    linear_combination 2 * hx + 2 * hy + 4 * N ^ 2 * hz
  · obtain ⟨b, hb⟩ := sum_exists_lem_110 Y.finrankDef_12 0
    obtain ⟨a, ha⟩ := core_arithmetic_exists_lem_780 two_ne_zero (polynomialRingsDef_1072 b)
    exact hb (by rw [ha]; simp [combinatoricsGraphDef_528, (map_eq_zero e).1 ((value a).symm.trans (congrFun z _)), -nsmul_eq_mul])
  obtain ⟨N, N₀, hN⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
  obtain ⟨U, act, h⟩ := law σ N₀
  refine ⟨2 * N, by positivity, fun a' ha => ?_⟩
  obtain ⟨matrixLinearDef_96, l, hl, rfl⟩ := h _ _ hN ha
  obtain ⟨x, hx⟩ := sum_eq_zero_lem_48 hl matrixLinearDef_96
  rw [value, hs, (act.2 _ (artin_galois_ne_zero_lem_182 (dvd_mul_right _ _) (smul_comm 2 N a ▸ nsmul_mem hN 2))).1, map_nsmul, ← value,
    ← congrFun (form.2 _ (nsmul_mem hl (2 * N))) (linear_recurrence_eq_of_computable_lem (U a)), mvpoly_poly_eq_lem_4, core_arithmetic_lt_lem_658, PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) (4 * x), PolynomialRingsNs1402.torus_fourier_ne_zero_lem,
    one_mul]
  replace hx := (core_arithmetic_eq_lem_3842 _ _).trans (congrArg _ hx)
  rw [combinatorics_graph_exists_lem_78, PolynomialRingsNs1402.matrix_linear_eq_lem_7888] at hx
  rw [combinatorics_graph_exists_lem_78, PolynomialRingsNs1402.matrix_linear_eq_lem_5380]
  norm_cast
  push_cast at hx ⊢
  linear_combination 8 * hx

theorem finrank_ne_zero_lem_16 :
    (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)).index ≠ 0 ∧ (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)).index ≤ Module.finrank ℚ K := by
  have inj : Function.Injective fun q : RingAut ℂ ⧸ SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K) =>
      (q.out : ℂ →+* ℂ).comp (e.comp (algebraMap K AlgebraicNumbers)) := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact q.out.symm_apply_eq.2 (RingHom.congr_fun h ⟨z, hz⟩).symm
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ inj).trans_eq
    (Nat.card_eq_fintype_card.trans (NumberField.Embeddings.card K ℂ))⟩

theorem core_arithmetic_eq_lem_10372 : IsFinrankComputableNcardExistsPred := by
  refine ⟨fun t => (8 ^ (2 * t)).factorial * (t * 16), by fun_prop, fun t K _ A ht => ?_⟩
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨_, _, X, π, k⟩ := schemes_curves_exists_lem_18 (g := SchemesCurvesGaloisNs4.dim A) (IsNormLePred22 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := matrix_exists_lem_182 (n := Fin (8 * SchemesCurvesGaloisNs4.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, logDef_28, -⟩ := artin_galois_mem_of_finrank_lem (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h_dvd_hyp_98 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 (IsNormLePred22 A) h_dvd_hyp_98
  obtain ⟨L, _, le₂, logDef_44, fix⟩ := artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 (IsNormLePred22 A))).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁)) fin
    ((PolynomialRingsNs410.sumDef_10 _ (IsNormLePred22 A) _ h_dvd_hyp_98).2.le.trans (Nat.pow_le_pow_right h_dvd_hyp_98.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht)))) ((PolynomialRingsNs606.core_arithmetic_mem_lem_1274 fin).imp fun S k γ => k (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁ γ))
  obtain ⟨Y, -, hY, -⟩ := z.convexMeasureDef_26 (le₁.trans le₂) fun γ => lift _ ⟨(fix (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, polynomial_rings_ne_zero_of_matrix_abs_lem, IsConvexMeasureExistsPred82⟩ := core_arithmetic_mem_lem_374 Y
  choose! a ha using k.combinatorics_graph_eq_lem_462
  refine ⟨_, Z, finrank_ne_zero_lem_16.1, finrank_ne_zero_lem_16.2.trans (logDef_44.trans (Nat.mul_le_mul_left _ (logDef_28.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P => ψ (a P))
      (fun P hP => IsConvexMeasureExistsPred82 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, polynomial_rings_ne_zero_of_matrix_abs_lem, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end CoreArithmeticNs2522
