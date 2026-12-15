import Proofs.CoreArithmetic.KCoreArithmeticStruct478
import Proofs.MatrixLinear.MatrixLinearNs1748Iff74

set_option autoImplicit false
noncomputable section
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set UniformBounds UniformBounds.MatrixLinearNs1748
open DynamicalSetting (ArtinGaloisStruct462)

namespace ProjectiveVarieties.K.MatrixLinearNs570

theorem core_arithmetic_prop_lem_2 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {s w b J x p : Γ} {j m : ℕ} (polynomial_rings_lt_lem_158 : 0 < w) (abelianHeightsDef_260 : w ≤ 1) (l : j ≤ m)
    (q : s * w ^ j ≤ b * (J * x) ^ m) (h : x * p ≤ w) : s * p ^ m ≤ b * J ^ m := by
  refine le_of_mul_le_mul_right ?_ (pow_pos polynomial_rings_lt_lem_158 m)
  calc s * p ^ m * w ^ m ≤ s * p ^ m * w ^ j := mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' abelianHeightsDef_260 l)
    _ = s * w ^ j * p ^ m := mul_right_comm _ _ _
    _ ≤ b * (J * x) ^ m * p ^ m := mul_le_mul' q le_rfl
    _ = b * J ^ m * (x * p) ^ m := by simp only [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' h m)

variable {k Ω R L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : κ → R} {D : κ → Derivation Ω R R}

theorem norm_le_lem_740 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (rel : UniformBounds.MvpolyPolyStruct108) (pow : UniformBounds.ArtinGaloisStruct596) (diag : IsMatrixLinearEqPred1956) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    (h_step_hyp_28236 : ArtinGaloisNs1316 t D₀) (artinGaloisDef_1580 : ArtinGaloisNs1316 y D) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 Ω R) {O : ValuationSubring R} {u : τ → Ω} {w : κ → R} {i₀ : τ}
    (hd : IsMvpolyPolyValNeZeroPred k O (Sum.elim (algebraMap Ω R ∘ u) w) (.inl i₀)) (core_arithmetic_eq_lem_19620 : IsTranscendenceBasis k u) (absDef_436 : IsTranscendenceBasis Ω w) {n : ℕ}
    {ι : Fin (n + 1) → R →ₐ[Ω] L} (P : MatrixLinearDefsNs2 ι) {A : Type} [Fintype A] {a : A → Ω} {φ : A → Fin (n + 1) → R} {m c l : ℕ} {b : Fin l → Ω}
    {ν : PolynomialRingsNs654 Ω R} (good : IsPolynomialRingsEqPred186 k ν t y ι m c b (∑ J, a J • ∏ i, ι i (φ J i))) {β p : Ω}
    (hβ : ht b (O.comap (algebraMap Ω R)) ≤ (O.comap (algebraMap Ω R)).valuation β) (hp : p = u i₀) :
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
  obtain ⟨d1, -⟩ := diag k Ω R τ κ u w PolynomialRingsNs1498 h_step_hyp_28236.fg core_arithmetic_eq_lem_19620 IsProdLePred14 polynomial_rings_eq_lem_2166 O i₀ hd n L ι P
  have e := prod_mem_of_submodule_lem_12 (fun _ => AlgHom.id Ω R) a φ p β (IsDerivExistsPred14 D₀ u) (IsDerivExistsPred14 D w) m c
  simp only [AlgHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e]
  refine d1 A _ fun O' h_eq_hyp_4800 => ?_
  obtain ⟨IsConvexMeasureLePred102, -, ⟨ϖ, un⟩, -, le, -⟩ := val_abs_ne_zero_lem_4 k L matrix_linear_le_lem_842 _ O' _ _ h_eq_hyp_4800.1
  obtain ⟨x, hx, q⟩ := good absDef_460 mvpolyPolyDerivDef_68 O' IsConvexMeasureLePred102 ϖ un
  have hb := val_le_lem_104 (algebraMap Ω L) (O' := O') (by
    ext s
    rw [← h_eq_hyp_4800.2 0]
    simp) hβ
  have matrix_linear_eq_lem_4104 : algebraMap Ω L β ≠ 0 := O'.valuation.pos_iff.1 ((val_le_lem_114 _ _).trans_le hb)
  have hx1 : O'.valuation (IsDerivExistsPred14 D₁ x * algebraMap Ω L p) ≤ O'.valuation ϖ := un.2.2 _ (hp ▸ (le D₁ f₁ x).2 hx)
  rw [(matrix_linear_ne_zero_lem_760 matrixLinearDef_1116 mvpolyPolyDerivDef_68 f₁).2 x, core_arithmetic_eq_lem_17920 rel h_step_hyp_28236 artinGaloisDef_1418 mvpolyPolyDerivDef_68, tensorPower artinGaloisDef_1580 ι artinGaloisDef_1418, map_mul, map_pow, map_mul] at q
  rw [prod_mem_of_submodule_lem_12, val_iff_lem_74 _ (mul_ne_zero (pow_ne_zero _ matrix_linear_eq_lem_4104) (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 ideal_zmod_eventually_lem)
    (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 mvpolyPolyDef_950)))), map_mul, map_mul, map_pow, map_pow, map_pow]
  rw [map_mul] at hx1
  exact core_arithmetic_prop_lem_2 (O'.valuation.pos_iff.2 un.1) un.2.1.le (Nat.sub_le _ _)
    (q.trans (mul_le_mul' (pow_le_pow_left' hb c) le_rfl)) hx1

omit [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [CharZero k] in
theorem sum_eq_lem_4 {O : ValuationSubring R} {u : κ → R} {i : κ} (h : IsMvpolyPolyValNeZeroPred k O u i) (e : τ ≃ κ) : IsMvpolyPolyValNeZeroPred k O (u ∘ e) (e.symm i) :=
  ⟨h.1.comp_equiv e, by simpa using h.2.1, fun P n v => by
    classical
    rw [← MvPolynomial.aeval_rename]
    refine h.2.2 _ (fun z => n (MvPolynomial.rename_injective _ e.injective (z.trans (map_zero _).symm))) fun m => v ?_
    obtain ⟨j, a, rfl⟩ := MvPolynomial.mem_vars_rename _ _ m
    simpa using a⟩

end ProjectiveVarieties.K.MatrixLinearNs570

namespace ProjectiveVarieties.K
open MatrixLinearNs570

theorem matrix_linear_eq_lem_6240 : CoreArithmeticStruct478 → IsMatrixLinearExistsPred378 → IsMatrixLinearExistsPred180 → IsMatrixLinearEqPred1956 → PlaquetteModels := by
  intro o matrix_linear_le_lem_1054 dg artin_galois_eq_lem_276 Ω R _ _ _ _ _ _ d r q t z D y μ fg tb polynomial_rings_iff_lem_218 ge IsNormAbsLtPred abs_lt_lem_418
  classical
  have := submoduleDef_248 ArtinGaloisStruct462 Ω
  obtain ⟨ν, IsMatrixSumEqPred2, n1, polynomial_rings_not_lem_24⟩ := matrix_linear_le_lem_1054 Ω R d r q t z D y μ fg tb polynomial_rings_iff_lem_218 ge IsNormAbsLtPred abs_lt_lem_418
  obtain ⟨m, m0, c, l, r', b, ψ, hψ, H⟩ := o.matrix_linear_eq_lem_5334 Ω R _ _ t z D ν fg tb polynomial_rings_iff_lem_218 ge IsMatrixSumEqPred2
  obtain ⟨l', b', hb'⟩ := dg Ω R d r q t z D y μ fg tb polynomial_rings_iff_lem_218 ge IsNormAbsLtPred abs_lt_lem_418 l r' b ψ
  obtain ⟨D₀, f₀⟩ := matrix_linear_exists_lem o.matrixLinearDef_1116 fg tb
  have matrix_linear_le_lem_842 := ArtinGaloisNs.trans fg polynomial_rings_iff_lem_218.fg
  have key : ∀ O : ValuationSubring R, ∃ γ ≠ (0 : R), ∀ (n : ℕ) (u : Fin n → R) i, IsMvpolyPolyValNeZeroPred ArtinGaloisStruct462 O u i → ¬ Over Ω O →
      ∀ s, IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R (Fin (s + 1)) fun _ _ _ _ _ ι => ∀ a : (Fin (s + 1) → Fin r') → Ω,
        IsPolynomialRingsEqPred186 ArtinGaloisStruct462 ν t z ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) →
          ArtinGaloisNs1958 D O (m * (s + 1)) (∑ J, a J • ∏ i, ψ (J i)) (O.valuation γ) := fun O => by
    by_cases h : (∃ (n : ℕ) (u : Fin n → R) (i : Fin n), IsMvpolyPolyValNeZeroPred ArtinGaloisStruct462 O u i) ∧ ¬ Over Ω O
    swap
    · exact ⟨1, one_ne_zero, fun n u i a b => (h ⟨⟨n, u, i, a⟩, b⟩).elim⟩
    obtain ⟨⟨n, v, i, core_arithmetic_eq_lem_15176⟩, no⟩ := h
    obtain ⟨e⟩ := Cardinal.eq.1 ((artin_galois_prop_lem_1352 tb polynomial_rings_iff_lem_218.tb).cardinalMk_eq core_arithmetic_eq_lem_15176.1)
    obtain ⟨u, w, i₀, hd, hd₀, h_step_hyp_26228, absDef_436⟩ := (o.core_arithmetic_eq_lem_10920 ArtinGaloisStruct462 Ω R matrix_linear_le_lem_842 _ _ t _ O _ tb (sum_eq_lem_4 core_arithmetic_eq_lem_15176 e)).resolve_left no
    obtain ⟨β, -, matrix_linear_eq_lem_4104, eβ⟩ := val_exists_lem_122 b (O.comap (algebraMap Ω R))
    obtain ⟨LinearRecurrenceNs14, matrixLinearDef_580⟩ := matrix_linear_exists_lem o.matrixLinearDef_1116 fg hd₀.1
    obtain ⟨PolynomialRingsNs1498, IsProdLePred14⟩ := matrix_linear_exists_lem o.matrixLinearDef_1116 polynomial_rings_iff_lem_218.fg absDef_436
    have ideal_zmod_eventually_lem := (map_ne_zero (algebraMap Ω R)).2 (matrix_linear_ne_zero_lem_760 o.matrixLinearDef_1116 f₀ matrixLinearDef_580).1
    have mvpolyPolyDef_950 := (matrix_linear_ne_zero_lem_760 o.matrixLinearDef_1116 polynomial_rings_iff_lem_218 IsProdLePred14).1
    have mvpoly_poly_eq_lem_1986 := (map_ne_zero (algebraMap Ω R)).2 matrix_linear_eq_lem_4104
    have p0 := (map_ne_zero (algebraMap Ω R)).2 h_step_hyp_26228.1
    refine ⟨algebraMap Ω R β ^ c * algebraMap Ω R (IsDerivExistsPred14 D₀ u) ^ m / algebraMap Ω R (u i₀) ^ m, by positivity,
      fun _ _ _ _ _ s L _ _ _ _ ι P a g => ⟨w, fun j => (o.val_abs_ne_zero_lem_4 ArtinGaloisStruct462 R matrix_linear_le_lem_842 _ O _ _ hd).2.1 (.inr j), ?_⟩⟩
    have := norm_le_lem_740 o.matrixLinearDef_1116 o.val_abs_ne_zero_lem_4 o.rel o.pow artin_galois_eq_lem_276 f₀ polynomial_rings_iff_lem_218 ge hd hd₀.1 absDef_436 P g eβ.ge rfl
    rw [← map_pow O.valuation, ← map_mul, ← val_iff_lem_74 _ (by positivity)]
    convert this using 1
    rw [mul_pow, ← pow_mul, mul_comm (s + 1)]
    field_simp
  choose γ matrixLinearDef_936 hγ using key
  refine ⟨m, m0, l' + r, Fin.append b' z, fun O => if ∀ i, Fin.append b' z i ∈ O then 1 else γ O, fun O => ⟨?_, fun h => ite_eq_left h⟩,
    fun s => ?_⟩
  · beta_reduce
    split_ifs
    exacts [one_ne_zero, matrixLinearDef_936 O]
  obtain ⟨L, _, _, ι, P⟩ := o.pow.1 Ω R polynomial_rings_iff_lem_218.fg (Fin (s + 1))
  let _ : Algebra ArtinGaloisStruct462 L := ((algebraMap Ω L).comp (algebraMap ArtinGaloisStruct462 Ω)).toAlgebra
  have : IsScalarTower ArtinGaloisStruct462 Ω L := .of_algebraMap_eq' rfl
  obtain ⟨a, good, ne⟩ := H _ L ι P
  refine ⟨_, ne, ?_, fun O n u i hd no => ?_⟩
  · have mvpoly_poly_eq_zero_of_prime_val_lem := o.matrix_linear_eq_lem_10120 Ω R polynomial_rings_iff_lem_218.fg _ z D polynomial_rings_iff_lem_218 μ
    obtain ⟨U, hU⟩ := (mvpoly_poly_eq_zero_of_prime_val_lem (m * (s + 1)) fun _ => 1).1
    have pr : ∀ (n : ℕ) (J : Fin (n + 1) → Fin r'), MatrixLinearNs556 D μ (m * (n + 1)) (fun _ => 1) (∏ i, ψ (J i)) := fun n => by
      have one : ∀ j, MatrixLinearNs556 D μ m (fun _ => 1) (ψ j) := fun j O IsConvexMeasureLePred102 => n1 O IsConvexMeasureLePred102 ▸ hψ j O IsConvexMeasureLePred102
      induction n with
      | zero => exact fun J => by simpa using one (J 0)
      | succ n ih =>
        intro J
        rw [Fin.prod_univ_castSucc, mul_add_one]
        simpa only [mul_one] using ((mvpoly_poly_eq_zero_of_prime_val_lem _ _).2.2 _ (ih fun i => J i.castSucc)).1 _ _ _ (one (J (Fin.last _)))
    exact (hU _).1 (sum_mem fun J _ => U.smul_mem _ ((hU _).2 (pr s J)))
  beta_reduce
  split_ifs with h
  swap
  · exact hγ O n u i hd no s L ι P a good
  obtain ⟨fL, -, -, h_step_hyp_63204, -⟩ := o.pow.2 Ω R polynomial_rings_iff_lem_218.fg ge L _ ι P
  obtain ⟨absDef_460, mvpolyPolyDerivDef_68⟩ := matrix_linear_exists_lem o.matrixLinearDef_1116 (ArtinGaloisNs.trans fg fL) (artin_galois_prop_lem_1352 tb (h_step_hyp_63204 _ z polynomial_rings_iff_lem_218.tb))
  have mem := hb' m s L ι P a absDef_460 mvpolyPolyDerivDef_68 (fun O' IsConvexMeasureLePred102 h1 h2 => by
    have := IsConvexMeasureLePred102.1
    obtain ⟨ϖ, ir⟩ := IsDiscreteValuationRing.exists_irreducible O'
    have un : MatrixLinearNs1134 O' ϖ := ⟨fun e => ir.ne_zero (Subtype.ext e), (O'.valuation_lt_one_iff ϖ).1 ir.not_isUnit, fun x hx => by
      have m := (O'.valuation_lt_one_iff ⟨x, (O'.valuation_le_one_iff x).1 hx.le⟩).2 hx
      rw [ir.maximalIdeal_eq, Ideal.mem_span_singleton'] at m
      exact (O'.valuation_le_iff _ _).2 (m.imp fun _ e => congrArg Subtype.val e)⟩
    have := good absDef_460 mvpolyPolyDerivDef_68 O' IsConvexMeasureLePred102 ϖ un
    rw [polynomial_rings_not_lem_24 _ L ι O' h2, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at this
    exact this.mono (pow_le_one' (val_iff_lem_104 le_rfl fun i => (O'.valuation_le_one_iff _).2 (h1 i)) c)) O
    (o.val_abs_ne_zero_lem_4 ArtinGaloisStruct462 R matrix_linear_le_lem_842 _ O _ _ hd).1.2 fun i => by simpa using h (Fin.castAdd r i)
  have mvpolyPolyDef_950 : IsDerivExistsPred14 D z = 1 := by
    rw [IsDerivExistsPred14, ← Matrix.det_one (n := Fin r)]
    exact congrArg _ (Matrix.ext fun a b => (polynomial_rings_iff_lem_218.dual a b).trans Matrix.one_apply.symm)
  exact ⟨z, fun i => by simpa using h (Fin.natAdd l' i), by simpa [mvpolyPolyDef_950] using mem⟩

end ProjectiveVarieties.K
