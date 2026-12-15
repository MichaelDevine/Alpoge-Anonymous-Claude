import Proofs.ArtinGalois.CoreArithmeticNs2796ArtinGaloisExists

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem sum_exists_lem_54 {L : AddSubgroup (PolynomialRingsStruct384 n)} (h : L ≤ PolynomialRingsNs410.MatrixLinearNs2444 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n, m • a ∈ L) : ∃ T l, CoreArithmeticNs1934 L T l ∧
      ∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _, ∑ j, c j • matrix_linear_iff_of_submodule_lem_24 j (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := matrix_exists_lem_250 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : PolynomialRingsStruct384 (CoreArithmeticNs2670 n) →ₗ[ℚ] Fin 4 → PolynomialRingsStruct384 n := LinearMap.pi fun i => matrix_linear_iff_of_submodule_lem_24 (σ (.inl i))
  let q : PolynomialRingsStruct384 (CoreArithmeticNs2670 n) →ₗ[ℚ] Fin 4 → PolynomialRingsStruct384 n := LinearMap.pi fun i => matrix_linear_iff_of_submodule_lem_24 (σ (.inr i))
  have all : ∀ {P : PolynomialRingsStruct384 n → Prop} {a : PolynomialRingsStruct384 (CoreArithmeticNs2670 n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (matrix_linear_iff_of_submodule_lem_24 i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have mvpoly_poly_ideal_mem_lem_34 : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨core_arithmetic_exists_of_log_surj_lem fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, IsMatrixSumEqPred2 a b = matrixSumDef_38 (p a) (p b) + matrixSumDef_38 (q a) (q b) := fun a b => by
    rw [sum_iff_lem_24, ← σ.sum_comp, Fintype.sum_sum_type, sum_eq_lem_1246, sum_eq_lem_1246]
    rfl
  let r := q - sumMatrixDef_8 A ∘ₗ p
  let L' : AddSubgroup (PolynomialRingsStruct384 (CoreArithmeticNs2670 n)) :=
    { carrier := {a | (∀ i, p a i ∈ coreArithmeticDef_1548 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ coreArithmeticDef_1548 L := fun a p b q => sum_eq_zero_lem_48 (h p) (h q)
  have low : ∀ a, (∀ i, matrix_linear_iff_of_submodule_lem_24 i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (core_arithmetic_mem_of_matrix_lem_56 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • matrix_linear_iff_of_submodule_lem_24 i a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n := fun a x =>
    all (P := fun y => m • y ∈ PolynomialRingsNs410.MatrixLinearNs2444 n) (fun i => core_arithmetic_mem_lem_476 k (x.1 i)) fun i => core_arithmetic_mem_lem_476 k (by
      have := add_mem (le (x.2 i)) (core_arithmetic_mem_of_matrix_lem_56 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : MatrixLinearNs1312 (M := ⊥) 1 m L' := ⟨m0, fun a => (core_arithmetic_mem_of_matrix_lem_48 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => core_arithmetic_iff_lem_370.2 fun i => map_nsmul (matrix_linear_iff_of_submodule_lem_24 i) m a ▸ up a x i, fun g a a' x y => by
      have := core_arithmetic_iff_lem_370.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (matrix_linear_iff_of_submodule_lem_24 i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : AlgClosureLoc10) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ AlgebraicNumbers)) }
  obtain ⟨T, t₁, t₂⟩ := st.MatrixLinearStruct10
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (matrix_linear_iff_of_submodule_lem_24 i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by simp, fun a x => ?_⟩
  swap
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - sumMatrixDef_8 A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, sum_eq_of_matrix_lem_318]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - sumMatrixDef_8 A _ i = y (_ - sumMatrixDef_8 A _ i)
  rw [map_sub, sum_eq_of_matrix_lem_318, sum_eq_of_matrix_lem_318, map_sum]
  simp only [map_zsmul]
  rfl

theorem factor_zeros_in_closed_ball (h : CoreArithmeticNs1276 A X π) (q : n ≃ CoreArithmeticNs2670 (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → PolynomialRingsStruct384 n →ₗ[ℚ] _) (l : ℕ)
    (ψ : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] _) (χ : _ →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)), CoreArithmeticNs1252 X π W φ l ∧ (∀ γ, SchemesCurvesNs450 A ε γ → SchemesCurvesNs922 ε π φ γ) ∧ IsMatrixMatrixExistsPred6 X.Ω W ψ ∧
      IsMatrixMatrixExistsPred6 W X.Ω χ ∧ (∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _, π (χ a) = 0) ∧ (∀ a, χ (ψ a) = a) ∧ ∀ a, π a = 0 ↔ ψ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, d, d₁, sl⟩ := sum_exists_lem_54 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, MatrixLinearNs1282 W ∧ IsMatrixMatrixExistsPred6 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := core_arithmetic_eq_lem_18712 z.sp
    obtain ⟨-, s, w₂⟩ := det_ne_zero_lem_80 (core_arithmetic_eq_lem_17372 fun _ : Fin 8 => X.finrankDef_12.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (linear_recurrence_eq_of_computable_lem a) :)⟩
  obtain ⟨P, J, i, s⟩ := core_arithmetic_exists_lem_216 w
  obtain ⟨P', J', i', s'⟩ := core_arithmetic_exists_lem_216 (core_arithmetic_eq_lem_17372 fun _ : Fin 8 => X.finrankDef_12.sg)
  have li : IsMatrixMatrixExistsPred6 _ W T.symm.toLinearMap := (s'.matrix_linear_prop_of_mvpoly_poly_lem_16 s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.matrix_linear_prop_of_mvpoly_poly_lem_16 s').1 lin z a).symm]
    simp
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
  have id : ∀ a, (∑ j, d j • φ j) (coreArithmeticDef_224 q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i₀ a))) = a := fun a => by
    simp [pi, core_arithmetic_eq_lem_18462, Pi.single_apply, d₁]
  have IsMvpolyPolyCoeffNeZeroPred : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _, π ((∑ j, d j • φ j) a) = 0 := fun a o => by
    rw [LinearMap.sum_apply]
    exact sl _ (core_arithmetic_mem_lem_488 q.symm o)
  refine ⟨W.submatrix q q, φ, l, coreArithmeticDef_224 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    ∑ j, d j • φ j, ⟨h, core_arithmetic_eq_lem_10964 q w, iso, fun x => ⟨_, fun i => pi i (core_arithmetic_exists_of_log_surj_lem x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    core_arithmetic_prop_of_matrix_lem_56 (core_arithmetic_prop_of_matrix_lem_56 (matrix_eq_lem_2964 (W := fun _ : Fin 8 => X.Ω) i₀) li) (matrix_exists_lem_286 q W), ?_, IsMvpolyPolyCoeffNeZeroPred, id,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => id a ▸ IsMvpolyPolyCoeffNeZeroPred _ o⟩⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨coreArithmeticDef_224 q ∘ₗ T.symm.toLinearMap ∘ₗ coreArithmeticDef_856 (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ coreArithmeticDef_224 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, core_arithmetic_eq_lem_15634]
      rfl
    · have := core_arithmetic_mem_lem_488 q (k N U d u (coreArithmeticDef_224 q.symm a) (by rw [← map_nsmul]; exact core_arithmetic_mem_lem_488 q.symm o))
      rwa [map_sub, core_arithmetic_lt_lem_486] at this
  · obtain ⟨_, _, _, s₁⟩ := core_arithmetic_exists_lem_216 (core_arithmetic_eq_lem_10964 q w)
    obtain ⟨_, _, _, s₂⟩ := core_arithmetic_exists_lem_216 X.finrankDef_12.sg
    exact (s₁.matrix_linear_prop_of_mvpoly_poly_lem_16 s₂).2 fun z a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, (s₁.matrix_linear_prop_of_mvpoly_poly_lem_16 s₂).1 (iso.lin _) z a]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, core_arithmetic_eq_lem_18462]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]

open AlgebraicGeometry in
theorem artin_galois_prop_of_matrix_lem_14 (h : CoreArithmeticNs1276 A X π) {W : Matrix n n ℂ} (w : MatrixLinearNs1282 W) {ψ : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 n}
    {χ : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)} (l₁ : IsMatrixMatrixExistsPred6 X.Ω W ψ) (l₂ : IsMatrixMatrixExistsPred6 W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k' : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _, π (χ a) = 0)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _) {U} {t : Fin g → _} {u : _ →+ CoreArithmeticNs2664 A e} (hu : SchemesCurvesStruct78 (U := U) t u) :
    ∃ (N : Matrix n (Fin g) ℂ) (R : Matrix (Fin g) n ℂ), (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : n ⊕ n → ℤ, u (R *ᵥ fromCols W 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧ ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, MatrixLinearNs996, q⟩, p⟩ := h.matrix_linear_eq_lem_6810
  have o : ⊤ ≤ (u 0).artinGaloisDef_16 ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (SchemesCurvesNs36.dim A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (SchemesCurvesNs536.ideal_exists_of_prime_lem x).2.2 _ u _ (SchemesCurvesNs536.schemes_curves_prop_lem_94 hu) (differentiableAt_pi.2 fun i =>
      (hu.artin_galois_prop_lem_1672 U' (t' i)).2.differentiableAt ((hu.artin_galois_prop_lem_1672 U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  obtain ⟨P', hP'⟩ := w.polynomial_rings_prop_lem_1754
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have core_arithmetic_iff_lem_206 : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => core_arithmetic_exists_lem_1374.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (polynomial_rings_ne_zero_of_matrix_abs_lem (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', CoreArithmeticNs1168.K.convex_measure_exists_lem_240]
    congr 1
  have z0 : ∀ b, j (linear_recurrence_eq_of_computable_lem b) = 0 ↔ ψ b ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := fun b => by
    rw [← p, map_eq_zero_iff _ (inj_prop_lem_106 A e rfl), k]
  have o' : ⊤ ≤ (u' 0).artinGaloisDef_16 ⁻¹ᵁ U := (u.map_zero.trans u'.map_zero.symm) ▸ hu.mem
  obtain ⟨L', hL'⟩ : ∃ L : Module.End ℂ (Fin (SchemesCurvesNs36.dim A) → ℂ), ∀ z, u' z = u (L z) :=
    ⟨_, (SchemesCurvesNs536.ideal_exists_of_prime_lem hu).2.2 _ u' _ (SchemesCurvesNs536.schemes_curves_prop_lem_94 x) (differentiableAt_pi.2 fun i =>
      (x.artin_galois_prop_lem_1672 U (t i)).2.differentiableAt ((x.artin_galois_prop_lem_1672 U (t i)).1.mem_nhds o')).hasFDerivAt⟩
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), LinearMap.toMatrix' L' * (N₀ * N'), fun z => ?_, fun m => ?_,
    fun z => ?_⟩
  · obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hL', ← ha, core_arithmetic_iff_lem_206, ha, mulVec_mulVec, mul_nonsing_inv _ MatrixLinearNs996.isUnit, one_mulVec, ← hL]
  · obtain ⟨b, r⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (PolynomialRingsNs1402.matrix_linear_eq_lem_1662 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hL', ← hN', ← q, ← p,
      k' b (CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨_, r⟩), map_zero]
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ MatrixLinearNs996.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := schemes_curves_exists_lem_32 one_ne_zero (x := a) (by simpa using k₁ o)
    obtain ⟨m, o⟩ := CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (PolynomialRingsNs1402.matrix_linear_eq_lem_1662 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = linear_recurrence_eq_of_computable_lem (χ b) := P.injective (by rw [hN', ← o, core_arithmetic_iff_lem_206])
    rw [← hN] at o
    exact (z0 _).2 (CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨_, (P'.injective o).trans r⟩)

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
