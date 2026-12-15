import Proofs.CoreArithmetic.AbelianHeightsNs338ConvexMeasure26
import Proofs.ArtinGalois.CoreArithmeticNs2522WittSubspaceLe
import Proofs.AbelianHeights.CoreArithmeticNs2522CoreArithmeticNs1806Part2

section

open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g : ℕ} {X : MatrixLinearStruct148 M e ε (Fin g)}
  {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n']

theorem sum_exists_lem_298 {L : AddSubgroup (WittSubspaceStruct296 n)}
    (h : L ≤ submoduleMatrixPrimeDef n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ submoduleMatrixPrimeDef n, m • a ∈ L) : ∃ T l, CoreArithmeticNs314 L T l ∧
      ∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ submoduleMatrixPrimeDef _, ∑ j,
        c j • IsMatrixLinearEqPred254 j (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := matrix_exists_lem_214 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : WittSubspaceStruct296 (CoreArithmeticStruct298 n) →ₗ[ℚ] Fin 4 → WittSubspaceStruct296 n :=
    LinearMap.pi fun i => IsMatrixLinearEqPred254 (σ (.inl i))
  let q : WittSubspaceStruct296 (CoreArithmeticStruct298 n) →ₗ[ℚ] Fin 4 → WittSubspaceStruct296 n :=
    LinearMap.pi fun i => IsMatrixLinearEqPred254 (σ (.inr i))
  have all : ∀ {P : WittSubspaceStruct296 n → Prop} {a : WittSubspaceStruct296 (CoreArithmeticStruct298 n)}, (∀ i, P (p a i)) →
    (∀ i, P (q a i)) →
      ∀ i, P (IsMatrixLinearEqPred254 i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have mvpoly_poly_ideal_mem_lem_34 : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨matrixLinearDef_798 fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, wittSubspaceDef_194 a b = matrixSumDef_14 (p a) (p b) + matrixSumDef_14 (q a) (q b) :=
    fun a b => by
    rw [sum_eq_lem_1352, ← σ.sum_comp, Fintype.sum_sum_type, sum_eq_lem_2536,
      sum_eq_lem_2536]
    rfl
  let r := q - matrixDef_22 A ∘ₗ p
  let L' : AddSubgroup (WittSubspaceStruct296 (CoreArithmeticStruct298 n)) :=
    { carrier := {a | (∀ i, p a i ∈ coreArithmeticDef_1518 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ coreArithmeticDef_1518 L :=
    fun a p b q => matrix_linear_eq_lem_7478 (h p) (h q)
  have low : ∀ a, (∀ i, IsMatrixLinearEqPred254 i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (core_arithmetic_mem_of_matrix_lem_58 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • IsMatrixLinearEqPred254 i a ∈ submoduleMatrixPrimeDef n := fun a x =>
    all (P := fun y => m • y ∈ submoduleMatrixPrimeDef n) (fun i =>
      core_arithmetic_mem_lem_1278 k (x.1 i)) fun i =>
        core_arithmetic_mem_lem_1278 k (by
      have := add_mem (le (x.2 i)) (core_arithmetic_mem_of_matrix_lem_58 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : MatrixLinearNs426 (M := ⊥) 1 m L' :=
    ⟨m0, fun a => (core_arithmetic_mem_of_matrix_lem_64 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => matrix_linear_iff_lem_476.2 fun i => map_nsmul (IsMatrixLinearEqPred254 i) m a ▸ up a x i,
      fun g a a' x y => by
      have := matrix_linear_iff_lem_476.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i =>
        map_nsmul (IsMatrixLinearEqPred254 i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : artinGaloisDef_1604) :=
    { to_finiteDimensional :=
      (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ artinGaloisDef_782)) }
  obtain ⟨T, t₁, t₂⟩ := st.matrix_linear_iff_lem_440
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (IsMatrixLinearEqPred254 i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by
      simp, fun a x => ?_⟩
  swap
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - matrixDef_22 A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, sum_eq_of_matrix_lem_164]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - matrixDef_22 A _ i = y (_ - matrixDef_22 A _ i)
  rw [map_sub, sum_eq_of_matrix_lem_164, sum_eq_of_matrix_lem_164, map_sum]
  simp only [map_zsmul]
  rfl

theorem matrix_iff_lem_132 (h : ArtinGaloisNs292 A X π) (q : n ≃ CoreArithmeticStruct298 (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → WittSubspaceStruct296 n →ₗ[ℚ] _) (l : ℕ)
    (ψ : WittSubspaceStruct296 (Fin g) →ₗ[ℚ] _) (χ : _ →ₗ[ℚ] WittSubspaceStruct296 (Fin g)), ArtinGaloisNs3006 X π W φ l ∧
      (∀ γ, IsMatrixLinearEqZeroPred2 A ε γ → IsArtinGaloisPropPred144 ε π φ γ) ∧ IsMatrixPropPred48 X.Ω W ψ ∧
      IsMatrixPropPred48 W X.Ω χ ∧ (∀ a ∈ submoduleMatrixPrimeDef _, π (χ a) = 0) ∧ (∀ a, χ (ψ a) = a) ∧ ∀ a,
        π a = 0 ↔ ψ a ∈ submoduleMatrixPrimeDef _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, d, d₁, sl⟩ := sum_exists_lem_298 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, ComplexAnalyticNs12 W ∧ IsMatrixPropPred48 W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := core_arithmetic_eq_lem_5754 z.sp
    obtain ⟨-, s, w₂⟩ :=
      det_ne_zero_lem_36 (matrix_linear_prop_lem_1190 fun _ : Fin 8 =>
      X.finrankDef_12.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (wittSubspaceDef_998 a) :)⟩
  obtain ⟨P, J, i, s⟩ := core_arithmetic_exists_lem_278 w
  obtain ⟨P', J', i', s'⟩ :=
    core_arithmetic_exists_lem_278 (matrix_linear_prop_lem_1190 fun _ : Fin 8 => X.finrankDef_12.sg)
  have li : IsMatrixPropPred48 _ W T.symm.toLinearMap := (s'.core_arithmetic_iff_lem_68 s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.core_arithmetic_iff_lem_68 s').1 lin z a).symm]
    simp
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
    simpa using artin_galois_prop_of_matrix_lem_8 q.symm (W.submatrix q q)
  have iso : CombinatoricsGraphNs302 (W.submatrix q q) X.Ω φ l :=
    ⟨fun i => matrix_linear_prop_of_matrix_lem_240 l1 (matrix_linear_prop_of_matrix_lem_240 lin (matrix_linear_prop_lem_1446 i)),
    fun a b => ((sum_eq_lem_1352 _ _).symm.trans (z.sp _ _)).trans
      (combinatorics_graph_eq_lem_4598 q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  have id : ∀ a,
    (∑ j, d j • φ j) (combinatoricsGraphDef_394 q (T.symm (matrixLinearDef_700 (m := fun _ : Fin 8 => Fin g) i₀ a))) =
    a := fun a => by
    simp [pi, matrix_linear_eq_lem_560, Pi.single_apply, d₁]
  have IsMvpolyPolyCoeffNeZeroPred : ∀ a ∈ submoduleMatrixPrimeDef _, π ((∑ j, d j • φ j) a) = 0 := fun a o => by
    rw [LinearMap.sum_apply]
    exact sl _ (combinatorics_graph_mem_lem_72 q.symm o)
  refine ⟨W.submatrix q q, φ, l, combinatoricsGraphDef_394 q ∘ₗ T.symm.toLinearMap ∘ₗ matrixLinearDef_700
    (m := fun _ : Fin 8 => Fin g) i₀,
    ∑ j, d j • φ j, ⟨h, combinatorics_graph_eq_lem_5004 q w, iso, fun x =>
      ⟨_, fun i => pi i (matrixLinearDef_798 x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    matrix_linear_prop_of_matrix_lem_240 (matrix_linear_prop_of_matrix_lem_240 (matrix_linear_prop_lem_474 (W := fun _ : Fin 8 =>
      X.Ω) i₀) li) (artin_galois_prop_of_matrix_lem_8 q W), ?_, IsMvpolyPolyCoeffNeZeroPred, id,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => id a ▸ IsMvpolyPolyCoeffNeZeroPred _ o⟩⟩
  · obtain ⟨c, c0, k⟩ := z.core_arithmetic_ne_zero_lem_554 h f
    refine ⟨c, c0, fun N U d u =>
      ⟨combinatoricsGraphDef_394 q ∘ₗ T.symm.toLinearMap ∘ₗ infPlaceMatrixDef_4 (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ combinatoricsGraphDef_394 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, matrix_linear_eq_lem_5536]
      rfl
    · have := combinatorics_graph_mem_lem_72 q (k N U d u (combinatoricsGraphDef_394 q.symm a) (by
        rw [← map_nsmul]; exact combinatorics_graph_mem_lem_72 q.symm o))
      rwa [map_sub, combinatorics_graph_eq_lem_1644] at this
  · obtain ⟨_, _, _, s₁⟩ := core_arithmetic_exists_lem_278 (combinatorics_graph_eq_lem_5004 q w)
    obtain ⟨_, _, _, s₂⟩ := core_arithmetic_exists_lem_278 X.finrankDef_12.sg
    exact (s₁.core_arithmetic_iff_lem_68 s₂).2 fun z a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
        (s₁.core_arithmetic_iff_lem_68 s₂).1 (iso.lin _) z a]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, matrix_linear_eq_lem_560]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]

open AlgebraicGeometry in
theorem artin_galois_prop_of_matrix_lem_24 (h : ArtinGaloisNs292 A X π) {W : Matrix n n ℂ}
    (w : ComplexAnalyticNs12 W) {ψ : WittSubspaceStruct296 (Fin g) →ₗ[ℚ] WittSubspaceStruct296 n}
    {χ : WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 (Fin g)} (l₁ : IsMatrixPropPred48 X.Ω W ψ)
      (l₂ : IsMatrixPropPred48 W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k' : ∀ a ∈ submoduleMatrixPrimeDef _, π (χ a) = 0)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ submoduleMatrixPrimeDef _) {U} {t : Fin g → _} {u : _ →+ schemesCurvesDef_846 A e}
      (hu : SchemesCurvesStruct122 (U := U) t u) :
    ∃ (N : Matrix n (Fin g) ℂ) (R : Matrix (Fin g) n ℂ), (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : n ⊕ n → ℤ, u (R *ᵥ fromCols W 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧ ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, MatrixLinearNs996, q⟩, p⟩ := h.matrix_linear_eq_lem_6810
  have o : ⊤ ≤ (u 0).schemesCurvesDef ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (schemesCurvesDef_874 A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (submodule_exists_lem_40 x).2.2 _ u _ (schemes_curves_prop_lem_1098 hu)
      (differentiableAt_pi.2 fun i =>
      (hu.artin_galois_prop_lem_1672 U' (t' i)).2.differentiableAt ((hu.artin_galois_prop_lem_1672 U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.complex_analytic_eq_lem_676
  obtain ⟨P', hP'⟩ := w.complex_analytic_eq_lem_676
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have core_arithmetic_iff_lem_206 : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => core_arithmetic_exists_lem_1378.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (wittSubspaceDef_170 (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', matrixDef_640]
    congr 1
  have z0 : ∀ b, j (wittSubspaceDef_998 b) = 0 ↔ ψ b ∈ submoduleMatrixPrimeDef _ := fun b => by
    rw [← p, map_eq_zero_iff _ (inj_prop_lem_244 A e rfl), k]
  have o' : ⊤ ≤ (u' 0).schemesCurvesDef ⁻¹ᵁ U := (u.map_zero.trans u'.map_zero.symm) ▸ hu.mem
  obtain ⟨L', hL'⟩ : ∃ L : Module.End ℂ (Fin (schemesCurvesDef_874 A) → ℂ), ∀ z, u' z = u (L z) :=
    ⟨_, (submodule_exists_lem_40 hu).2.2 _ u' _ (schemes_curves_prop_lem_1098 x)
      (differentiableAt_pi.2 fun i =>
      (x.artin_galois_prop_lem_1672 U (t i)).2.differentiableAt ((x.artin_galois_prop_lem_1672 U (t i)).1.mem_nhds o')).hasFDerivAt⟩
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), LinearMap.toMatrix' L' * (N₀ * N'), fun z => ?_,
    fun m => ?_,
    fun z => ?_⟩
  · obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hL', ← ha, core_arithmetic_iff_lem_206, ha, mulVec_mulVec, mul_nonsing_inv _ MatrixLinearNs996.isUnit, one_mulVec, ← hL]
  · obtain ⟨b, r⟩ :=
      complex_analytic_exists_lem_112 (core_arithmetic_prop_lem_2208 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hL', ← hN', ← q,
      ← p,
      k' b (complex_analytic_iff_lem_10.2 ⟨_, r⟩), map_zero]
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ MatrixLinearNs996.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := schemes_curves_exists_lem_90 one_ne_zero (x := a) (by
      simpa using k₁ o)
    obtain ⟨m, o⟩ := complex_analytic_iff_lem_10.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ :=
      complex_analytic_exists_lem_112 (core_arithmetic_prop_lem_2208 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = wittSubspaceDef_998 (χ b) := P.injective (by rw [hN', ← o, core_arithmetic_iff_lem_206])
    rw [← hN] at o
    exact (z0 _).2 (complex_analytic_iff_lem_10.2 ⟨_, (P'.injective o).trans r⟩)

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section

open ExplicitBounds ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22 ExplicitBounds.ArtinGaloisNs2628
namespace CoreArithmeticNs2522

open NumberField Module Real

theorem computable_eq_lem_78 : Computable computableDef_24 := by
  have hc : Computable ArtinGaloisNs2628.IsFinrankNeZeroPred := by
    unfold ArtinGaloisNs2628.IsFinrankNeZeroPred
    fun_prop
  exact Primrec.nat_add.to_comp.comp hc (ArtinGaloisNs2628.computable_eq_lem_782.comp hc)

theorem CoreArithmeticNs1016.le {g M n B : ℕ} {C : ℕ → ℕ} (h : CoreArithmeticNs1016 g M C) (hB : ∀ k ≤ computableDef_24 n,
    C k ≤ B) {L : artinGaloisDef_1604}
    [NumberField L] (y : WittSubspaceNs800 g M L) (deg : finrank ℚ L ≤ ArtinGaloisNs2628.IsFinrankNeZeroPred n) {s : ℝ}
      {a : ℤ} (hs : 0 ≤ s)
    (matrix_linear_eq_lem_10600 : log |(discr L : ℝ)| ≤ ArtinGaloisNs2628.towerConst (ArtinGaloisNs2628.IsFinrankNeZeroPred n) *
      (s + log |(a : ℝ)| + 1)) :
    Height.logHeight y.y ≤ (computableDef_24 n * B : ℕ) * (s + log |(a : ℝ)| + 1) := by
  have hD (a : ℤ) : 0 ≤ log |(a : ℝ)| := log_abs (a : ℝ) ▸ log_intCast_nonneg a
  have h1 : (1 : ℝ) ≤ ArtinGaloisNs2628.IsFinrankNeZeroPred n := Nat.one_le_cast.2 (finrank_pos.trans_le deg)
  rw [Nat.cast_mul, mul_comm _ (B : ℝ), mul_assoc, computableDef_24, Nat.cast_add]
  exact (h L y).trans (mul_le_mul (Nat.cast_le.2 (hB _ (deg.trans le_self_add)))
    (by nlinarith [mul_nonneg (ArtinGaloisNs2628.IsFinrankNeZeroPred n).cast_nonneg (add_nonneg hs (hD a))])
      (add_nonneg zero_le_one (hD _))
    B.cast_nonneg)

theorem abelian_heights_exists_lem_2 : ConvexMeasureNs1498 := by
  refine ⟨_, computable_eq_lem_78, ?_⟩
  rintro _ M d B C hM h_dvd_hyp_98 h hB K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : artinGaloisDef_782 →+* ℂ, e.comp (algebraMap K artinGaloisDef_782) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ artinGaloisDef_782 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K artinGaloisDef_782 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : artinGaloisDef_782 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := ArtinGaloisNs1422.matrix_linear_eq_lem_8518 e
  obtain ⟨_, _, X, ρ, k⟩ :=
    AbelianHeightsNs338.schemes_curves_exists_lem_258 (g := schemesCurvesDef_674 A) (AbelianHeightsNs338.matrixDef_248 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_le_hyp_1426, h_le_hyp_2404, h_step_hyp_12990⟩ :=
    AbelianHeightsNs338.matrix_iff_lem_132 (n := Fin (8 * schemesCurvesDef_674 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ :=
    AbelianHeightsNs338.artin_galois_prop_of_matrix_lem_24 k z.sg z₂ z₃ h_le_hyp_2404 h_le_hyp_1426 h_step_hyp_12990 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, matrix_linear_eq_lem_10600⟩ :=
    core_arithmetic_prop_of_finrank_matrix_lem_4 (n := schemesCurvesDef_674 A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) h_dvd_hyp_98 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by
    positivity) matrix_linear_eq_lem_10600⟩

theorem abelian_heights_eq_lem_1450 : IsComputableExistsPred118 := by
  refine ⟨_, computable_eq_lem_78, ?_⟩
  rintro _ M d m B C hM h_dvd_hyp_98 hm h hB K _ A S σ U t u Ω N hK rfl good x h_step_hyp_61992 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ :=
    AbelianHeightsNs338.schemes_curves_prop_of_matrix_lem_4 (A := AbelianHeightsNs338.matrixDef_248 A) (g := schemesCurvesDef_674 A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_hyp_61992 hN hm ker exp
  obtain ⟨L, _, y, e, deg, matrix_linear_eq_lem_10600⟩ :=
    core_arithmetic_prop_of_finrank_matrix_lem_4 (n := schemesCurvesDef_674 A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h_dvd_hyp_98 good (b.artin_galois_eq_lem_5934 hm q) (by omega) hm (by
      omega) fun _ => b.artin_galois_eq_lem_5018 hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) matrix_linear_eq_lem_10600⟩

end CoreArithmeticNs2522

end
