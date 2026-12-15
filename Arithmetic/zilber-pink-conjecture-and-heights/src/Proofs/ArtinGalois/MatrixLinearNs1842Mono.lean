import Proofs.MatrixLinear.MatrixLinearNs1842ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs88SumExistsLin
import Proofs.MatrixLinear.MatrixLinearNs1842WittSubspaceNs680

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372 NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma ConvexMeasureNs1494.mono {k : AlgClosureLoc10} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {t t' : ℝ} (h : ConvexMeasureNs1494 k P t) (i : ∀ O, Q O → P O)
    (le : t ≤ t') : ConvexMeasureNs1494 k Q t' := fun S hS =>
  (h S fun v core_arithmetic_eq_lem_15176 => (hS v core_arithmetic_eq_lem_15176).imp fun O x => ⟨i O x.1, x.2⟩).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
lemma finrank_lt_lem_86 (h0 : CardStruct) {κ : Type} [Fintype κ] {k k' : AlgClosureLoc10} [NumberField k] [NumberField k'] {y : κ → k} {y' : κ → k'}
    (e : ∀ i, (y' i : ℂ) = y i) : ht y' = ht y := by
  have one : ∀ (k : AlgClosureLoc10) [NumberField k] (x : k), absDef_560 ![(x : ℂ), 1] = Height.logHeight₁ x / Module.finrank ℚ k := fun k _ x =>
    ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
      fun i => by fin_cases i <;> simp, by
        rw [div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne', Height.logHeight₁_eq_logHeight]⟩).1
  simp only [ht, Finset.sum_div, ← one, e]
lemma log_height_le_lem_88 {κ : Type} [Fintype κ] {k : AlgClosureLoc10} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
lemma artin_galois_eq_lem_9144 {M : ℕ} (h : 0 < M) : IsAlgebraic ℚ (MatrixLinearNs1842.hasDerivDef_8 M) := by
  have := (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_9808 (n := 8 * M ^ 2) (by positivity)).isIntegral (by positivity)
  push_cast at this
  exact this.tower_top.isAlgebraic

lemma artin_galois_prop_of_ncard_val_lem (A : MatrixLinearNs2372.CoreArithmeticInjNs.MatrixLinearNs34) (wt : CoreArithmeticNs3752) {κ κ' : Type} [Fintype κ] [Fintype κ'] (K k k' : AlgClosureLoc10) [NumberField k] [NumberField k']
    {ξ : κ → ℂ} {η : κ' → ℂ} (hk : k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ)) {n N : ℕ} (MatrixLinearNs996 : 0 < N)
    (polynomial_rings_eventually_lem_36 : ∀ (O : ValuationSubring ℂ) σ, O.valuation (N : ℂ) = 1 → ArtinGaloisNs1728 O σ → ∀ a ∈ K, σ a = a)
    (h_eq_hyp_9032 : ∀ a, IsAlgebraic ℚ (η a)) (core_arithmetic_eq_lem_13336 : (CoreArithmeticNs3204 k η).ncard ≤ n) {σ₀ : ℂ ≃+* ℂ} (s0 : ∀ a ∈ K, σ₀ a = a) (IsCoreArithmeticLePred110 : k ≤ k')
    (h_lt_hyp_1590 : ∀ a, σ₀ (ξ a) ∈ k') {t : ℝ} (t0 : 0 ≤ t)
    (H : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (∀ a, σ (ξ a) = σ₀ (ξ a)) → ∀ (k₃ : AlgClosureLoc10) [NumberField k₃], k ≤ k₃ →
      (∀ a, η a ∈ k₃) → (∀ a, σ (η a) ∈ k₃) → ConvexMeasureNs1494 k₃ (IsAbelianHeightsExistsPred94 η fun a => σ (η a)) t) :
    ConvexMeasureNs1494 k' (IsAbelianHeightsExistsPred94 ξ fun a => σ₀ (ξ a)) (Real.log N + n ^ 3 * t) := by
  classical
  have absSumDef_12 : K ≤ k := hk ▸ le_sup_left
  have mk : ∀ a, ξ a ∈ k := fun a => hk ▸ artin_galois_le_lem_1782 K ξ a
  have fx : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (∀ a, σ (ξ a) = ξ a) → ∀ a ∈ k, σ a = a := fun σ a b => hk ▸ artin_galois_mem_lem_522 a b
  have := artin_galois_prop_lem_2656 k h_eq_hyp_9032
  have h_eq_hyp_1626 := (finrank_ncard_le_lem k _ (artin_galois_le_lem_1782 k η)).1
  refine ((wt k').1 _ (Finset.insertNone h_eq_hyp_1626.toFinset) (fun o O => o.elim (O.valuation (N : ℂ) < 1) fun h_eq_hyp_66 =>
    IsAbelianHeightsExistsPred94 η (fun a => σ₀ (h_eq_hyp_66 a)) O) (fun o => o.elim (Real.log N) fun _ => (n * n : ℕ) * t) _ ?_ ?_).mono (fun _ x => x) ?_
  · rintro (_ | h_eq_hyp_66) h₀
    · exact (wt k').2.1 N MatrixLinearNs996
    obtain ⟨ρ, hρ, rfl⟩ := (Set.Finite.mem_toFinset _).1 (Finset.some_mem_insertNone.1 h₀)
    have s1 : ∀ a ∈ K, (ρ.trans σ₀) a = a := fun a ha => by rw [RingEquiv.trans_apply, hρ a (absSumDef_12 ha), s0 a ha]
    have h_step_hyp_21904 : ∀ a, IsAlgebraic ℚ (σ₀ (ρ (η a))) := fun a => MatrixLinearNs2372.CoreArithmeticInjNs.witt_subspace_exists_lem_18 (ρ.trans σ₀ : ℂ →+* ℂ) (h_eq_hyp_9032 a)
    have := artin_galois_prop_lem_2656 k' h_eq_hyp_9032
    have sub : CoreArithmeticNs3204 k' η ⊆ CoreArithmeticNs3204 k η := fun _ ⟨τ, x, e⟩ => ⟨τ, fun a ha => x a (IsCoreArithmeticLePred110 ha), e⟩
    have d2 := mvpoly_poly_tot_deg_iff_lem_8 A k' h_eq_hyp_9032 ((Set.ncard_le_ncard sub h_eq_hyp_1626).trans core_arithmetic_eq_lem_13336)
    have log_sum_prod_exists_lem := artin_galois_le_lem_1782 k' η
    have sqrtNormIntegralDef : k' ≤ k' ⊔ IntermediateField.adjoin ℚ (Set.range η) := le_sup_left
    generalize k' ⊔ IntermediateField.adjoin ℚ (Set.range η) = k₂ at this d2 log_sum_prod_exists_lem sqrtNormIntegralDef
    have := artin_galois_prop_lem_2656 k₂ h_step_hyp_21904
    have d3 := mvpoly_poly_tot_deg_iff_lem_8 A k₂ h_step_hyp_21904 (c := n) (by
      refine (Set.ncard_le_ncard (t := (fun x a => σ₀ (x a)) '' CoreArithmeticNs3204 k η) ?_ (h_eq_hyp_1626.image _)).trans
        ((Set.ncard_image_le h_eq_hyp_1626).trans core_arithmetic_eq_lem_13336)
      rintro _ ⟨τ, x, rfl⟩
      refine ⟨_, ⟨((ρ.trans σ₀).trans τ).trans σ₀.symm, fx _ (fun a ha => ?_) fun a => ?_, rfl⟩, by ext a; simp⟩
      · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, s1 a ha, x a (sqrtNormIntegralDef (IsCoreArithmeticLePred110 (absSumDef_12 ha))), RingEquiv.symm_apply_eq, s0 a ha]
      · simp only [RingEquiv.trans_apply]
        rw [hρ _ (mk a), x _ (sqrtNormIntegralDef (h_lt_hyp_1590 a)), RingEquiv.symm_apply_apply])
    exact ((wt k').2.2.2 _ _ _ (n * n) (sqrtNormIntegralDef.trans le_sup_left)).2 (d3.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ d2))
      (H (ρ.trans σ₀) s1 (fun a => by rw [RingEquiv.trans_apply, hρ _ (mk a)]) _ (IsCoreArithmeticLePred110.trans (sqrtNormIntegralDef.trans le_sup_left))
        (fun a => le_sup_left (a := k₂) (log_sum_prod_exists_lem a)) (artin_galois_le_lem_1782 k₂ fun a => σ₀ (ρ (η a))))
  · rintro O - ⟨σ, s1, s2⟩
    rcases ((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq with x | x
    · exact ⟨none, Finset.none_mem_insertNone, x⟩
    refine ⟨some _, Finset.some_mem_insertNone.2 ((Set.Finite.mem_toFinset _).2 ⟨σ.trans σ₀.symm,
      fx _ (fun a ha => ?_) fun a => ?_, rfl⟩), σ, s1, funext fun a => by simp⟩
    · rw [RingEquiv.trans_apply, polynomial_rings_eventually_lem_36 O σ x s1 a ha, RingEquiv.symm_apply_eq, s0 a ha]
    · rw [RingEquiv.trans_apply, ← congrFun s2 a, RingEquiv.symm_apply_apply]
  · rw [Finset.sum_insertNone]
    simp only [Option.elim, Finset.sum_const, nsmul_eq_mul]
    rw [← Set.ncard_eq_toFinset_card _ h_eq_hyp_1626]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 core_arithmetic_eq_lem_13336) (by positivity)).trans_eq ?_)
    push_cast; ring
lemma abelian_heights_le_lem_14 {h L s σ δ n B C PolynomialRingsMapsNs cont_deriv_norm_eq_lem_4 idealNormIdealDiscrDef_2 W : ℝ} {c : ℕ} (h0 : 0 ≤ h) (h_eq_hyp_7516 : 0 ≤ L) (n0 : 0 ≤ n) (constantZero : 0 < B) (h_step_hyp_59176 : 1 ≤ δ) (h_le_hyp_5194 : 0 ≤ idealNormIdealDiscrDef_2)
    (CoreArithmeticNs2152 : 0 ≤ W) (h_le_hyp_2294 : s ≤ δ) (hσ : σ ≤ (1 + 4 * |C|) / B) (hB : 2 * |PolynomialRingsMapsNs| * (n ^ 3 * (1 + 4 * |C|) + n) ≤ B)
    (e1 : L ≤ cont_deriv_norm_eq_lem_4 * δ ^ 2 + (s * idealNormIdealDiscrDef_2 + n ^ 3 * (h * σ + s * (W * δ ^ (2 * c)))))
    (matrix_linear_eq_lem_9940 : h ≤ PolynomialRingsMapsNs * (L + n * (h / B + W * δ ^ (2 * c)) + δ)) :
    n * δ + h + 2 ≤ (n + 2 * |PolynomialRingsMapsNs| * (|cont_deriv_norm_eq_lem_4| + idealNormIdealDiscrDef_2 + (n ^ 3 + n) * W + 1) + 2) * δ ^ (2 * c + 2) := by
  have δ0 : 0 ≤ δ := by linarith
  have ArtinGaloisNs2428 : δ ^ 2 ≤ δ ^ (2 * c + 2) := pow_le_pow_right₀ h_step_hyp_59176 (by omega)
  have ZY : δ * (W * δ ^ (2 * c)) ≤ W * δ ^ (2 * c + 2) := by
    rw [mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_hyp_59176 (by omega)) CoreArithmeticNs2152
  have IsPolynomialRingsExistsPred146 : 0 ≤ W * δ ^ (2 * c) := by positivity
  generalize W * δ ^ (2 * c) = Y at *
  generalize δ ^ (2 * c + 2) = Z at *
  have MatrixLinearSysNs : δ ≤ Z := by nlinarith
  have matrix_linear_eq_lem_662 : L + n * (h / B + Y) + δ ≤ (n ^ 3 * (1 + 4 * |C|) + n) * (h / B) + (|cont_deriv_norm_eq_lem_4| + idealNormIdealDiscrDef_2 + (n ^ 3 + n) * W + 1) * Z := by
    have a1 : cont_deriv_norm_eq_lem_4 * δ ^ 2 ≤ |cont_deriv_norm_eq_lem_4| * Z := mul_le_mul (le_abs_self _) ArtinGaloisNs2428 (by positivity) (abs_nonneg _)
    have a2 : s * idealNormIdealDiscrDef_2 ≤ Z * idealNormIdealDiscrDef_2 := mul_le_mul_of_nonneg_right (h_le_hyp_2294.trans MatrixLinearSysNs) h_le_hyp_5194
    have a3 := mul_le_mul_of_nonneg_left hσ (show (0 : ℝ) ≤ n ^ 3 * h by positivity)
    have polynomial_rings_le_lem_1128 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h_le_hyp_2294 IsPolynomialRingsExistsPred146).trans ZY) (show (0 : ℝ) ≤ n ^ 3 by positivity)
    have polynomial_rings_le_lem_1056 := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left IsPolynomialRingsExistsPred146 h_step_hyp_59176).trans ZY) n0
    have polynomial_rings_exists_lem_148 : n ^ 3 * h * ((1 + 4 * |C|) / B) = n ^ 3 * (1 + 4 * |C|) * (h / B) := by ring
    linarith
  have a1 := matrix_linear_eq_lem_9940.trans (mul_le_mul (le_abs_self PolynomialRingsMapsNs) matrix_linear_eq_lem_662 (by positivity) (abs_nonneg _))
  have a2 := mul_le_mul_of_nonneg_right hB (div_nonneg h0 constantZero.le)
  rw [mul_div_cancel₀ _ constantZero.ne'] at a2
  have a3 := mul_le_mul_of_nonneg_left MatrixLinearSysNs n0
  linarith

lemma submodule_mem_lem_300 : PolynomialRingsNs2078 (⊥ : Sub r) := fun S x => by rw [(Submodule.mem_bot ℚ).1 x]; exact isSymm_zero
lemma finrank_exists_lem_66 (l : coreArithmeticDef_1042) {M N : ℕ} {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) {p T : ArtinGaloisNs1088 (g + r)} (pm : p ∈ absDef_574 g r)
    (CombinatoricsGraphNs618 : T ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p) (s : MatrixLinearNs466 (subsetEqualIndicator g 𝔲 ⊔ combinatorics_graph_mem_lem_360 ⊥ T) N) : D.CoreArithmeticNs2664 (D.coreArithmeticDef_62 p) N := by
  obtain ⟨a1, a2⟩ := matrix_linear_le_lem_1318 l submodule_mem_lem_300 CombinatoricsGraphNs618.1
  have le : subsetEqualIndicator g ⊥ ≤ subsetEqualIndicator g 𝔲 := by
    unfold subsetEqualIndicator
    refine LieSubalgebra.lieSpan_mono ?_
    rintro _ ⟨S, x, e⟩
    exact ⟨S, bot_le (a := 𝔲) x, e⟩
  obtain ⟨u1, core_arithmetic_eq_lem_20322, -⟩ := finrank_lt_lem_90 l D.symm (a1.matrix_linear_prop_lem_2132 l) ((matrix_linear_subset_lem_80 l submodule_mem_lem_300 CombinatoricsGraphNs618.1).trans (submodule_exists_lem_20 (sup_le_sup_left le _) T))
  refine ⟨_, T, a1.up le_sup_right u1.2.1, s, ?_⟩
  rw [TensorLiouvilleNs16.coreArithmeticDef_62, ← matrix_linear_eq_lem_5964 l D.symm pm CombinatoricsGraphNs618]
  exact congrArg _ (Set.Subset.antisymm (submodule_exists_lem_20 (sup_le ((le_sup_left.trans a2).trans le_sup_right) le_sup_left) T) core_arithmetic_eq_lem_20322)
lemma card_le_of_mvpoly_poly_lem_20 {M c : ℕ} {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) {V : Set (ArtinGaloisNs1088 (g + r))} {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {X C : ℝ}
    (PolynomialRingsNs1210 : 2 ≤ X) (core_arithmetic_eq_lem_18220 : ∀ s ∈ absDef_574 g r, ∀ (k N : ℕ) (S : Finset (ArtinGaloisNs1088 (g + r))), 1 ≤ N →
      (∀ p ∈ S, p ∈ V ∧ F.dim (absDef_574 g r) D.polynomial_rings_iff_lem_218 (D.coreArithmeticDef_62 p) = k ∧ ∃ 𝔥, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (zmodDef_96 s p) ∧ MatrixLinearNs466 𝔥 N ∧
        ∀ T ∈ absDef_574 g r, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (zmodDef_96 s T) → T ∈ D.coreArithmeticDef_62 p) → (∀ p ∈ S, ∀ q ∈ S, ConvexMeasureNs1122 (D.θ p) (D.θ q) → p = q) →
      C * (N : ℝ) ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < S.card → ∃ p ∈ S, D.CoreArithmeticNs78 V p) (S : Finset (Fin D.n × Fin D.n → ℂ))
    (hS : ∀ a ∈ S, ∃ T', T' ∈ V ∧ D.matrixLinearDef_510 (D.coreArithmeticDef_62 T') = D.matrixLinearDef_510 (D.coreArithmeticDef_62 T) ∧ ¬ D.CoreArithmeticNs78 V T' ∧ IsMvpolyPolyCoeffNeZeroPred (D.θ T') = a ∧ IsCoreArithmeticExistsPred424 𝔲 ((X ^ 2) ^ c) T T') :
    (S.card : ℝ) ≤ |C| * X := by
  classical
  choose! f linear_recurrence_eq_lem_96 f1 linear_recurrence_eq_lem_836 f2 linear_recurrence_eq_lem_228 using hS
  have inj : Set.InjOn f S := fun a ha a' ha' e => by rw [← f2 a ha, e, f2 a' ha']
  have one : (1 : ℝ) ≤ X ^ 2 := by nlinarith
  have := _root_.mt (core_arithmetic_eq_lem_18220 T hT (D.matrixLinearDef_510 (D.coreArithmeticDef_62 T)) ⌊(X ^ 2) ^ c⌋₊ (S.image f) (Nat.le_floor (by exact_mod_cast one_le_pow₀ one))
    ?_ ?_) ?_
  · rw [Finset.card_image_of_injOn inj, not_lt] at this
    refine this.trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.floor_le (by positivity)).trans
      (pow_le_pow_right₀ one (Nat.le_succ c))) (by positivity)).trans_eq ?_
    rw [← pow_mul, Real.pow_rpow_inv_natCast (by linarith) (by omega)]
  · refine Finset.forall_mem_image.2 fun a ha => ?_
    obtain ⟨𝔮, N', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := linear_recurrence_eq_lem_228 a ha
    exact ⟨linear_recurrence_eq_lem_96 a ha, f1 a ha, 𝔮, core_arithmetic_exists_lem_182, convex_measure_eventually_lem_94 matrix_linear_ne_zero_lem_334 (Nat.le_floor witt_subspace_eq_lem_336), fun T'' h1 h2 => artin_galois_mem_lem_1248 _ (core_arithmetic_exists_lem_1208 T (matrix_linear_mem_lem_1500 _ hT) T'' h1 h2)⟩
  · refine Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2 fun a' ha' e => ?_
    rw [show a = a' by rw [← f2 a ha, ← f2 a' ha', artin_galois_eq_lem_1958 e]]
  · rintro ⟨_, h, jp⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact linear_recurrence_eq_lem_836 a ha jp
lemma convex_measure_le_lem_1108 (A : MatrixLinearNs2372.CoreArithmeticInjNs.MatrixLinearNs34) (E : Subfield ℂ) [FiniteDimensional ℚ E] (K : AlgClosureLoc10) [NumberField K] (matrix_eq_lem_1114 : ∀ ⦃a⦄, a ∈ E → a ∈ K)
    {κ : Type} [Fintype κ] {x : κ → ℂ} {d : ℕ} (dl : F.PolynomialRingsDegreesNs E d x) {ξ : κ × κ → ℂ} (hξ : ξ = IsMvpolyPolyCoeffNeZeroPred x) : 1 ≤ d ∧
      ∃ (k : AlgClosureLoc10) (_ : NumberField k), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧
        Module.finrank ℚ k ≤ d * Module.finrank ℚ K := by
  obtain ⟨L, fL, matrixLinearDef_724, hL⟩ := dl
  have h_mem_hyp_4056 : ∀ i, ξ i ∈ L := fun i => hξ ▸ hL _ _
  have h_step_hyp_30086 : ∀ i, IsAlgebraic ℚ (ξ i) := fun i =>
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, h_mem_hyp_4056 i⟩ : L)).algHom L.val).restrictScalars ℚ
  refine ⟨(Module.finrank_pos (R := E) (M := L)).trans_le matrixLinearDef_724, _, artin_galois_prop_lem_2656 K h_step_hyp_30086, rfl, mvpoly_poly_tot_deg_iff_lem_8 A K h_step_hyp_30086 ?_⟩
  have s : CoreArithmeticNs3204 K ξ ⊆ (fun (φ : L →ₐ[E] ℂ) i => φ ⟨ξ i, h_mem_hyp_4056 i⟩) '' Set.univ := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨⟨(σ : ℂ →+* ℂ).comp (algebraMap L ℂ), fun a => hσ _ (matrix_eq_lem_1114 a.2)⟩, trivial, rfl⟩
  refine (Set.ncard_le_ncard s).trans ((Set.ncard_image_le).trans ?_)
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card, AlgHom.card]

theorem abelian_heights_le_of_abs_lem (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) (h_step_hyp_56616 : IsCardExistsPred34) (h_step_hyp_20970 : IsTensorLiouvilleExistsPred44) (wt : CoreArithmeticNs3752) (h0 : CardStruct) (hb : IsFinrankExistsPred46) (sum_mem_of_ideal_lem_10 : IsCoreArithmeticEqPred714) (lc : IsFinrankExistsPred20) :
    OptimalSubvarieties.IsMvpolyPolyFinrankExistsPred62 CoreArithmeticNs186 := by
  classical
  intro g
  refine ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_284 g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_5582 g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (h_step_hyp_20970 g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (h_step_hyp_56616 g)
    (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (hb g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (sum_mem_of_ideal_lem_10 g) (lc g))))))) ?_
  rintro M M0 ⟨⟨c₀, 𝒯, hg⟩, al, val_fld_6344, core_arithmetic_eq_lem_18220, hb, sum_mem_of_ideal_lem_10, lc⟩ r 𝔲 D E V artinGaloisDef_1418 prop_fld_264 hV -
  have A := MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_3544 G.f.val_fld_3218
  have hu : PolynomialRingsNs2078 𝔲 := D.symm
  have MatrixLinearNs1854 := (G.f.val_fld_6206 _ _ _ D.θ D.𝒯 _ _ _ _ D.model (al r 𝔲 D).1).2.2
  let E₀ : AlgClosureLoc10 := E.toIntermediateField fun q => SubfieldClass.ratCast_mem E q
  have coreArithmeticDef_1968 : NumberField E := ⟨⟩
  have : NumberField E₀ := coreArithmeticDef_1968
  have := artin_galois_prop_lem_2656 E₀ (η := fun _ : Unit => MatrixLinearNs1842.hasDerivDef_8 M) fun _ => artin_galois_eq_lem_9144 M0
  obtain ⟨K, _, matrix_eq_lem_1114, h_norm_le_hyp_170⟩ : ∃ (K : AlgClosureLoc10) (_ : NumberField K), E₀ ≤ K ∧ MatrixLinearNs1842.hasDerivDef_8 M ∈ K := ⟨_, this, le_sup_left, artin_galois_le_lem_1782 E₀ _ ()⟩
  have hV' : F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 V := polynomial_rings_prop_lem_1004 (Set.subset_univ _) hV
  obtain ⟨n, hn⟩ := artin_galois_exists_lem_154 G l b hg D
  obtain ⟨c, sum_mem_of_ideal_lem_10⟩ := sum_mem_of_ideal_lem_10 r
  obtain ⟨artinGaloisDef_1328, lc⟩ := lc r
  obtain ⟨C, core_arithmetic_eq_lem_18220⟩ := core_arithmetic_eq_lem_18220 r 𝔲 D g r V ((2 * (c + 1) : ℕ) : ℝ)⁻¹ hV' (by positivity)
  obtain ⟨PolynomialRingsMapsNs, hb⟩ := hb r 𝔲 D K V (polynomial_rings_prop_lem_1004 matrix_eq_lem_1114 hV)
  obtain ⟨cont_deriv_norm_eq_lem_4, artin_galois_exists_lem_598⟩ := ArtinGaloisNs88.matrix_linear_eq_lem_10600 G.f.val_fld_3218 K
  obtain ⟨N, MatrixLinearNs996, polynomial_rings_eventually_lem_36⟩ := ArtinGaloisNs88.polynomial_rings_eventually_lem_36 K
  obtain ⟨matrix_linear_eq_lem_2250, matrix_linear_prop_lem_1622⟩ := matrix_linear_mem_lem_670 (g := g) l 𝔲
  obtain ⟨B, SchemesCurvesNs650, hB⟩ : ∃ B : ℝ, 2 ≤ B ∧ 2 * |PolynomialRingsMapsNs| * (n ^ 3 * (1 + 4 * |C|) + n) ≤ B :=
    ⟨2 + 2 * |PolynomialRingsMapsNs| * (n ^ 3 * (1 + 4 * |C|) + n), le_add_of_nonneg_right (by positivity), by linarith⟩
  have A2 : ∀ i : ℕ, 2 ≤ B * 2 ^ i ∧ 2 ≤ (B * 2 ^ i) ^ 2 := fun i => by
    have : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    exact ⟨by linarith, by nlinarith⟩
  obtain ⟨CoreArithmeticNs3880, h_eq_hyp_5966⟩ := sum_mem_of_ideal_lem_10 _ (A2 0).2
  obtain ⟨H, h_step_hyp_46304, hH⟩ : ∃ H : ℝ, 0 ≤ H ∧ H = 2 * |PolynomialRingsMapsNs| * (|cont_deriv_norm_eq_lem_4| + Real.log N + (n ^ 3 + n) * ((2 * B) ^ 2) ^ c + 1) :=
    ⟨_, by have := Real.log_natCast_nonneg N; positivity, rfl⟩
  refine ⟨⌈((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ artinGaloisDef_1328⌉₊ + (CoreArithmeticNs3880 + matrix_linear_eq_lem_2250), (2 * c + 2) * artinGaloisDef_1328, fun d p hp dl IsAbsExistsPred342 => ?_⟩
  refine or_iff_not_imp_right.2 fun h_step_hyp_16910 => ?_
  have pm : p ∈ absDef_574 g r := by obtain ⟨_, -, rfl⟩ := hV; exact hp.1
  obtain ⟨T, CombinatoricsGraphNs618, nm, hn⟩ := hn p pm
  have hT := CombinatoricsGraphNs618.1
  have mvpolyPolyIdealDef_116 : ConvexMeasureNs1122 (D.θ p) (D.θ T) := (D.sep p pm T hT).2 (artin_galois_mem_lem_1248 _ CombinatoricsGraphNs618)
  obtain ⟨-, convexMeasureDef_830⟩ := (MatrixLinearNs1854 (RingEquiv.refl ℂ) rfl).2 p T ⟨pm, hT, mvpolyPolyIdealDef_116⟩
  obtain ⟨IsPolynomialRingsEqPred1002, artinGaloisDef_534⟩ := (convexMeasureDef_830 E fun _ _ => rfl).2 V hV
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = IsMvpolyPolyCoeffNeZeroPred (D.θ T) := ⟨_, rfl⟩
  obtain ⟨d1, k, _, hk, IsHasSumEqPred⟩ := convex_measure_le_lem_1108 A E K matrix_eq_lem_1114 dl (hξ.trans (artin_galois_eq_lem_1958 mvpolyPolyIdealDef_116))
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ artin_galois_le_lem_1782 K ξ i
  subst hξ
  have absSumDef_12 : K ≤ k := hk ▸ le_sup_left
  obtain ⟨h_eq_hyp_9032, core_arithmetic_eq_lem_13336⟩ := hn k (absSumDef_12 h_norm_le_hyp_170) mk
  let ξ := IsMvpolyPolyCoeffNeZeroPred (D.θ T)
  let η := IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)
  obtain ⟨k₁, _, h_step_hyp_62300, h_mem_hyp_1502, h_step_hyp_6176⟩ : ∃ (k₁ : AlgClosureLoc10) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, η i ∈ k₁) ∧
      Module.finrank ℚ k₁ ≤ n * Module.finrank ℚ k := ⟨_, artin_galois_prop_lem_2656 k h_eq_hyp_9032, le_sup_left, artin_galois_le_lem_1782 k η, mvpoly_poly_tot_deg_iff_lem_8 A k h_eq_hyp_9032 core_arithmetic_eq_lem_13336⟩
  obtain ⟨y, matrix_linear_nonempty_lem_12⟩ : ∃ y, PolynomialRingsNs1702 M T k₁ y := ⟨fun i => ⟨η i, h_mem_hyp_1502 i⟩, hT, h_step_hyp_62300 (absSumDef_12 h_norm_le_hyp_170), fun _ => rfl⟩
  have h_step_hyp_478 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) := fun σ h => h _ (matrix_eq_lem_1114 prop_fld_264)
  have h_step_hyp_16592 : ∀ (σ : ℂ ≃+* ℂ) T', (∀ a ∈ K, σ a = a) → F.ArtinGaloisNs4 (absDef_574 g r) (OptimalSubvarieties.co M) σ T T' → ¬ IsCoreArithmeticExistsPred482 𝔲 CoreArithmeticNs3880 T' := by
    rintro σ T' hσ val_lt_lem_128 ⟨𝔫, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩
    obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := finrank_lt_lem_90 l hu n1 polynomial_rings_not_lem_24
    refine h_step_hyp_16910 ⟨σ, T', _, fun a ha => hσ a (matrix_eq_lem_1114 ha), ⟨pm, val_lt_lem_128.2.1, artin_galois_iff_lem_850 (fun z => D.matrix_linear_ne_zero_of_matrix_lem_2 pm (funext fun i => by
      simpa using congrFun z i)) ?_⟩, s1, le_sup_left, s2, witt_subspace_eq_lem_2272 convexMeasureDef_106, convex_measure_eventually_lem_94 (matrix_linear_prop_lem_1622 𝔫 CoreArithmeticNs3880 n1.2.1 polynomial_rings_le_lem_1608) (Nat.le_add_left _ _)⟩
    rw [matrix_linear_eq_lem_8806 (matrix_linear_prop_lem_1206 D val_lt_lem_128), artin_galois_eq_lem_1958 mvpolyPolyIdealDef_116]; ext i; simp [IsMvpolyPolyCoeffNeZeroPred]
  obtain ⟨h_step_hyp_54740, h_step_hyp_27442⟩ := finrank_ncard_le_lem K k mk
  let δ := Module.finrank ℚ k
  have h_step_hyp_59176 : 1 ≤ δ := Module.finrank_pos
  let 𝒮 := (h_step_hyp_54740.diff (t := {ξ})).toFinset
  have cS : 𝒮.card ≤ δ := by
    rw [← Set.ncard_eq_toFinset_card _ (h_step_hyp_54740.diff (t := {ξ}))]; exact (Set.ncard_le_ncard Set.diff_subset h_step_hyp_54740).trans h_step_hyp_27442
  let I := Nat.log 2 δ + 1
  have IsCoreArithmeticLePred400 : (δ : ℝ) ≤ 2 ^ I := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two δ).le
  have polynomialRingsDef_1182 : (2 : ℝ) ^ I ≤ 2 * δ := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj, sj⟩ := core_arithmetic_eventually_lem_84 𝒮 (fun i val_fld_48 => ∃ T', (∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ F.ArtinGaloisNs4 (absDef_574 g r) (OptimalSubvarieties.co M) σ T T') ∧
      IsMvpolyPolyCoeffNeZeroPred (D.θ T') = val_fld_48 ∧ IsCoreArithmeticExistsPred424 𝔲 (((B * 2 ^ i) ^ 2) ^ c) T T') |C| B I (by linarith) (abs_nonneg C) (fun i S _ hS => card_le_of_mvpoly_poly_lem_20 D hT (A2 i).1 core_arithmetic_eq_lem_18220 S fun a ha => by
    obtain ⟨T', ⟨σ, hσ, val_lt_lem_128⟩, e, nb⟩ := hS a ha
    obtain ⟨e', convexMeasureDef_830⟩ := (MatrixLinearNs1854 σ (h_step_hyp_478 σ hσ)).2 T _ (matrix_linear_prop_lem_1206 D val_lt_lem_128)
    obtain ⟨v, j⟩ := (convexMeasureDef_830 E fun a ha => hσ a (matrix_eq_lem_1114 ha)).2 V hV
    exact ⟨T', v.1 (IsPolynomialRingsEqPred1002.1 hp), e', fun x => IsAbsExistsPred342 (artinGaloisDef_534 (j x)), e, nb⟩)
    ((Nat.cast_le.2 cS).trans (IsCoreArithmeticLePred400.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have h_deriv_hyp_28 := log_height_le_lem_88 y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * B) ^ 2) ^ c * (δ : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have IsPolynomialRingsExistsPred146 : 0 ≤ Y := by rw [hY]; positivity
  have CoreArithmeticInjNs : ∀ i ≤ I, ((B * 2 ^ i) ^ 2) ^ c ≤ Y := fun i hi => by
    rw [hY, pow_mul (δ : ℝ), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith [(A2 i).1]) ?_ 2) c
    nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hi]
  have e1 := artin_galois_exists_lem_598 _ ξ k 𝒮 (fun t => Real.log N + n ^ 3 * (ht y * (1 / (B * 2 ^ j t) ^ 2) + Y)) hk (Set.Finite.coe_toFinset _)
    fun val_fld_48 h' k' _ IsCoreArithmeticLePred110 h_lt_hyp_1590 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := (Set.Finite.mem_toFinset _).1 h'
      obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := hj fun a => σ₀ (ξ a)
      refine artin_galois_prop_of_ncard_val_lem A wt K k k' hk MatrixLinearNs996 polynomial_rings_eventually_lem_36 h_eq_hyp_9032 core_arithmetic_eq_lem_13336 s0 IsCoreArithmeticLePred110 h_lt_hyp_1590 (by positivity) fun σ s1 s2 k₃ _ core_arithmetic_le_lem_1308 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 => ?_
      generalize j _ = i at mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 ⊢
      obtain ⟨T', -, -, val_lt_lem_128⟩ := b.val_fld_656 g r M M0 hg.galois_mem_lem_4 _ (h_step_hyp_478 _ s1) T hT
      have e' : IsMvpolyPolyCoeffNeZeroPred (D.θ T') = fun a => σ₀ (ξ a) := (matrix_linear_eq_lem_8806 (matrix_linear_prop_lem_1206 D val_lt_lem_128)).trans (funext s2)
      have e'' : IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T') = fun a => σ (η a) := matrix_linear_eq_lem_8806 val_lt_lem_128
      have p1 : PolynomialRingsNs1702 M T k₃ fun a => ⟨η a, log_sum_prod_exists_lem a⟩ := ⟨hT, core_arithmetic_le_lem_1308 (absSumDef_12 h_norm_le_hyp_170), fun _ => rfl⟩
      have p2 : PolynomialRingsNs1702 M T' k₃ fun a => ⟨_, abelian_heights_eq_lem_2914 a⟩ := ⟨val_lt_lem_128.2.1, core_arithmetic_le_lem_1308 (absSumDef_12 h_norm_le_hyp_170), fun a => (congrFun e'' a).symm⟩
      have le : ht (k := k₃) (fun a => ⟨η a, log_sum_prod_exists_lem a⟩) / (B * 2 ^ i) ^ 2 + ((B * 2 ^ i) ^ 2) ^ c ≤
          ht y * (1 / (B * 2 ^ i) ^ 2) + Y := by
        rw [mul_one_div, (finrank_lt_lem_86 h0 fun i => (matrix_linear_nonempty_lem_12.2.2 i).symm : ht (k := k₃) (fun a => ⟨η a, log_sum_prod_exists_lem a⟩) = ht y)]; exact add_le_add le_rfl (CoreArithmeticInjNs i mvpolyPolyDef_950)
      rw [← e'']
      rcases core_arithmetic_eq_lem_9840 with rfl | euclid_norm_eq_lem_8
      · exact ((h_eq_hyp_5966 𝔲 T T' k₃ _ _ hu p1 p2).2.resolve_right (h_step_hyp_16592 _ _ s1 val_lt_lem_128)).mono (fun O x => ⟨x, trivial,
          .inl fun o => ne (e'.symm.trans (artin_galois_eq_lem_1958 ((D.sep T hT T' val_lt_lem_128.2.1).2 o)))⟩) le
      · obtain ⟨_, sum_le_lem_556⟩ := sum_mem_of_ideal_lem_10 _ (A2 i).2
        exact ((sum_le_lem_556 𝔲 T T' k₃ _ _ hu p1 p2).1.resolve_right fun x => euclid_norm_eq_lem_8 ⟨T', ⟨_, s1, val_lt_lem_128⟩, e', x⟩).mono
          (fun O x => ⟨x, trivial⟩) le
  have constantZero : 0 < B := by linarith
  have e2 : ConvexMeasureNs1494 k (WittSubspaceNs24 M 𝔲 T) (n * (ht y / B + Y)) := ((wt k).2.2.2 k₁ _ _ n h_step_hyp_62300).2 h_step_hyp_6176
    (((h_eq_hyp_5966 𝔲 T T k₁ y y hu matrix_linear_nonempty_lem_12 matrix_linear_nonempty_lem_12).2.resolve_right (h_step_hyp_16592 (RingEquiv.refl ℂ) T (fun _ _ => rfl) ⟨hT, hT, 1, one_ne_zero,
      (one_smul _ _).symm⟩)).mono (fun O x => ⟨⟨RingEquiv.refl ℂ, fun a _ _ => by simp, rfl⟩, trivial, .inr x⟩)
      (add_le_add (div_le_div_of_nonneg_left h_deriv_hyp_28 constantZero (by rw [pow_zero, mul_one]; nlinarith)) (CoreArithmeticInjNs 0 (Nat.zero_le _))))
  have matrix_linear_eq_lem_9940 := hb T (IsPolynomialRingsEqPred1002.1 hp) k k₁ y _ absSumDef_12 (absSumDef_12 h_norm_le_hyp_170) mk matrix_linear_nonempty_lem_12 nm (fun Φ a1 a2 a3 polynomial_rings_le_lem_1128 => by
    by_contra! x
    have := val_fld_6344 r 𝔲 D V Φ hV' a1 a3 polynomial_rings_le_lem_1128 (by rwa [a2])
    exact IsAbsExistsPred342 (artinGaloisDef_534 (by rwa [a2] at this))) e2
  have primeDef_224 : 0 ≤ discrFinrankLogDef_6 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at e1
  rw [hY] at e1 matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_8308 := abelian_heights_le_lem_14 h_deriv_hyp_28 primeDef_224 (Nat.cast_nonneg n) constantZero (Nat.one_le_cast.2 h_step_hyp_59176) (Real.log_natCast_nonneg N) (by positivity)
    (Nat.cast_le.2 cS) sj hB e1 matrix_linear_eq_lem_9940
  rw [← hH] at matrix_linear_eq_lem_8308
  obtain ⟨N', s1, s2⟩ := lc T k₁ y matrix_linear_nonempty_lem_12
  refine finrank_exists_lem_66 l D pm CombinatoricsGraphNs618 (convex_measure_eventually_lem_94 (matrix_linear_prop_lem_1622 _ _ (matrix_linear_le_lem_1318 l submodule_mem_lem_300 hT).1.2.1 s1) ?_)
  · have x : (N' : ℝ) ≤ ((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ artinGaloisDef_1328 * d ^ ((2 * c + 2) * artinGaloisDef_1328) := by
      rw [pow_mul (d : ℝ), ← mul_pow, mul_assoc, ← mul_pow]
      have matrix_linear_mem_lem_1776 : (Module.finrank ℚ k₁ : ℝ) ≤ n * δ := by exact_mod_cast h_step_hyp_6176
      have matrix_linear_ne_zero_lem_38 : (δ : ℝ) ≤ Module.finrank ℚ K * d := by exact_mod_cast mul_comm d _ ▸ IsHasSumEqPred
      exact s2.trans (pow_le_pow_left₀ (by positivity) ((le_trans (by linarith) matrix_linear_eq_lem_8308).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) matrix_linear_ne_zero_lem_38 _) (by positivity))) _)
    have x' : N' ≤ ⌈((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ artinGaloisDef_1328⌉₊ * d ^ ((2 * c + 2) * artinGaloisDef_1328) := by
      exact_mod_cast x.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    rw [add_mul]
    exact add_le_add x' ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos d1 _)))
end OptimalSubvarieties.MatrixLinearNs1842
