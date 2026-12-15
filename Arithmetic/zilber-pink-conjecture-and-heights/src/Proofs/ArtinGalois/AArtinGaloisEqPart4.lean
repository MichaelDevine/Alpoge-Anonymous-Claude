import Proofs.ArtinGalois.AArtinGaloisExistsPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
variable {n m r : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {E E' : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : IsPolynomialRingsEqPred490 m ℝ}
theorem artin_galois_eq_lem_8666 {e f : Fin r → IsPolynomialRingsEqPred490 n ℂ} {c : Fin r → ℂ} (t : CoreArithmeticNs1322 L E A e f c) (cm : CombinatoricsGraphNs366 E) (matrix_linear_le_lem_378 : CombinatoricsGraphAlgNs A ∧ 0 < r) (F : SchemesCurvesStruct258 L E e f) {J : IsPolynomialRingsEqPred490 n ℝ} {μ : LinearRecurrenceNs94 → Fin r → ℤ}
    (h : ∀ σ i, B L (mvpoly_poly_eq_lem_10 J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ CoreArithmeticNs2152 L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : MatrixLinearNs946 L J E A ⊤, P.Full ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  have submoduleDef_184 : ∀ x, x ∈ core_arithmetic_le_lem (⊤ : MatrixLinearNs1520 n) := fun x => convex_measure_iff_lem_52.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, matrix_linear_le_lem_378, fun i => ⟨t.e0 i, fun k => ⟨t.polynomial_rings_mem_lem_312 i k, t.supp_coeff_eq_lem_2 i k⟩, t.polynomial_rings_eq_lem_2330 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.coreArithmeticDef_570 i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => submoduleDef_184 _, fun _ _ => submoduleDef_184 _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => submodule_mem_lem_256 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.PolynomialRingsNs90]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W abelianHeightsDef_260 complexAnalyticDef_38 σ i j => (F σ).elim
    (fun p => core_arithmetic_prop_lem_1694 abelianHeightsDef_260 complexAnalyticDef_38 (artin_galois_mem_lem_134 (t.artin_galois_mem_lem_938 cm p (submodule_mem_lem_332 i)) (submodule_mem_lem_332 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : CoreArithmeticNs226 E σ (.refl ℂ)
  · rcases CoreArithmeticNs226.IsCoreArithmeticEqPred2 cm p.symm with k | k
    · rw [((t.polynomial_rings_mem_lem_312 i).matrix_linear_le_of_matrix_lem_2 (t.supp_coeff_eq_lem_2 i)).congr k]; exact t.complexAnalyticDef_2 i j
    · rw [((t.polynomial_rings_mem_lem_312 i).matrix_linear_le_of_matrix_lem_2 (t.supp_coeff_eq_lem_2 i)).conj k, show S val_lt_lem_128 (S (.refl ℂ) (B L (e i) (f i))) = _ from t.mvpolyPolyDef_12 i, map_neg, LinearMap.neg_apply, t.complexAnalyticDef_2, neg_zero]
  · exact t.polynomialRingsDef_124 F p (artin_galois_mem_lem_134 (submodule_mem_lem_332 i) (submodule_le_lem_174 i)) (artin_galois_mem_lem_134 (submodule_mem_lem_332 j) (submodule_le_lem_174 j))
theorem matrix_inj_iff_of_submodule_lem {Λ : Submodule ℤ (IsPolynomialRingsEqPred490 m ℂ)} (b : Module.Basis (Fin n) ℤ Λ) (s : ∀ x ∈ Λ, ∀ y ∈ Λ, B L' x y ∈ Λ) :
    ∃ (L : MatrixMatrixSumStruct n) (Θ : Matrix (Fin m) (Fin n) ℂ), (∀ i j, Θ i j = (b j).1 i) ∧ (Function.Injective fun x => Θ *ᵥ IsAbsPropPred2 x) ∧
      (∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ IsAbsPropPred2 x = v) ∧ ∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y) := by
  let Θ : Matrix (Fin m) (Fin n) ℂ := of fun i j => (b j).1 i
  have hΘ : ∀ x, Θ *ᵥ IsAbsPropPred2 x = (b.equivFun.symm x).1 := fun x => funext fun i => by simp [Θ, IsAbsPropPred2, mulVec, dotProduct, mul_comm]
  have inj : Function.Injective fun x => Θ *ᵥ IsAbsPropPred2 x := fun x y e =>
    b.equivFun.symm.injective (Subtype.ext ((hΘ x).symm.trans (e.trans (hΘ y))))
  have la : ∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ IsAbsPropPred2 x = v := fun v => ⟨fun a => ⟨b.equivFun ⟨v, a⟩, by
    rw [hΘ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [← e, hΘ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la _).1 (s _ (b i).2 _ (b j).2)
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin n → CoreArithmeticNs1920 n ℤ, (∀ i k j, c i k j = w i j k) ∧ ∀ i, Θ * coreArithmeticDef_2886 (c i) = ad L' ℂ (b i).1 * Θ :=
    ⟨fun i => of fun k j => w i j k, fun _ _ _ => rfl, fun i => Matrix.ext fun p j => congrFun (hw i j) p⟩
  have matrix_linear_le_lem_2338 : ∀ x : IsPolynomialRingsEqPred490 n ℂ, Θ * ∑ i, x i • coreArithmeticDef_2886 (c i) = ad L' ℂ (Θ *ᵥ x) * Θ := fun x => by
    rw [show Θ *ᵥ x = ∑ i, x i • (b i).1 from funext fun i => by simp [Θ, mulVec, dotProduct, mul_comm]]
    simp only [sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c2]
  have can : ∀ M N : CoreArithmeticNs1920 n ℤ, Θ * coreArithmeticDef_2886 M = Θ * coreArithmeticDef_2886 N → M = N := fun M N e => Matrix.ext fun k j =>
    congrFun (inj (a₁ := fun k => M k j) (a₂ := fun k => N k j) (funext fun p => congrFun (congrFun e p) j)) k
  refine ⟨⟨c, fun i j k => ?_, fun i j => can _ _ ?_⟩, Θ, fun _ _ => rfl, inj, la, fun x y => ?_⟩
  · rw [c1, c1]
    exact congrFun (inj (show Θ *ᵥ IsAbsPropPred2 (w i j) = Θ *ᵥ IsAbsPropPred2 (-w j i) by
      rw [show IsAbsPropPred2 (-w j i) = -IsAbsPropPred2 (w j i) from funext fun _ => Int.cast_neg _, mulVec_neg, hw, hw, det_sum_eq_of_matrix_lem])) k
  · rw [show coreArithmeticDef_2886 (∑ k, c i k j • c k) = ∑ k, IsAbsPropPred2 (w i j) k • coreArithmeticDef_2886 (c k) from Matrix.ext fun p q => by
      simp only [coreArithmeticDef_2886, IsAbsPropPred2, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← c1 i _ j], show coreArithmeticDef_2886 (c i * c j - c j * c i) = coreArithmeticDef_2886 (c i) * coreArithmeticDef_2886 (c j) - coreArithmeticDef_2886 (c j) * coreArithmeticDef_2886 (c i) from
      Matrix.ext fun p q => by simp [coreArithmeticDef_2886, mul_apply], matrix_linear_le_lem_2338, hw, artin_galois_eq_lem_5694, matrix_linear_eq_lem_4996, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, mulVec_mulVec y, mulVec_mulVec y, ← matrix_linear_le_lem_2338]; rfl
def CoreArithmeticNs3620 (π : IsPolynomialRingsEqPred490 m ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 m ℂ) (θ : ℂ) (N : ℕ) : Set (IsPolynomialRingsEqPred490 m ℂ) := {v | ∃ k ≤ N, ∃ j, v = θ ^ k • π (Pi.single j 1)}
theorem matrix_inj_exists_of_submodule_nat_deg_lem {π : IsPolynomialRingsEqPred490 m ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 m ℂ} (p : ∀ x y, π (B L' x y) = B L' (π x) (π y)) {θ : ℂ} (i : IsIntegral ℤ θ) {N : ℕ}
    (l : (minpoly ℤ θ).natDegree ≤ N) (β : Module.Basis (Fin n) ℤ (Submodule.span ℤ (CoreArithmeticNs3620 π θ N))) :
    ∃ (L : MatrixMatrixSumStruct n) (Θ : Matrix (Fin m) (Fin n) ℂ) (φ : Matrix (Fin n) (Fin m) ℤ) (Ω : CoreArithmeticNs1920 n ℤ), (∀ i j, Θ i j = (β j).1 i) ∧
      (Function.Injective fun x => Θ *ᵥ IsAbsPropPred2 x) ∧ (∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y)) ∧ (∀ x, Θ *ᵥ coreArithmeticDef_2886 φ *ᵥ x = π x) ∧
      (∀ x, Θ *ᵥ coreArithmeticDef_2886 Ω *ᵥ x = θ • Θ *ᵥ x) ∧ ∀ N : AddSubgroup (IsPolynomialRingsEqPred490 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (IsAbsPropPred2 x) ∈ N) →
        ∀ j, Θ *ᵥ Pi.single j 1 ∈ N := by
  have le : ∀ M : AddSubgroup (IsPolynomialRingsEqPred490 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (IsAbsPropPred2 x) ∈ M) → ∀ v ∈ Submodule.span ℤ (CoreArithmeticNs3620 π θ N), v ∈ M := fun M a v u => by
    induction u using Submodule.span_induction with
    | mem x b => obtain ⟨k, -, j, rfl⟩ := b; exact matrix_eq_zero_lem_264 j ▸ a _ _
    | zero => exact zero_mem _
    | add _ _ _ _ b c => exact add_mem b c
    | smul _ _ _ b => exact zsmul_mem b _
  have g : ∀ (k : ℕ) x, θ ^ k • π (IsAbsPropPred2 x) ∈ Submodule.span ℤ (CoreArithmeticNs3620 π θ N) := fun k x => by
    rw [pi_eq_sum_univ' (IsAbsPropPred2 x), map_sum, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul, smul_comm, IsAbsPropPred2, Int.cast_smul_eq_zsmul, ← Polynomial.aeval_X_pow (R := ℤ), ← minpoly.aeval_modByMonic_minpoly,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le _ (minpoly.monic i)).trans l)), Finset.sum_smul]
    refine zsmul_mem (sum_mem fun t u => ?_) _
    rw [smul_assoc]
    exact zsmul_mem (Submodule.subset_span (s := CoreArithmeticNs3620 π θ N) ⟨t, Finset.mem_range_succ_iff.1 u, j, rfl⟩) _
  generalize Submodule.span ℤ (CoreArithmeticNs3620 π θ N) = Λ at β le g
  have cl : ∀ ψ : IsPolynomialRingsEqPred490 m ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 m ℂ, (∀ (k : ℕ) x, ψ (θ ^ k • π (IsAbsPropPred2 x)) ∈ Λ) → ∀ v ∈ Λ, ψ v ∈ Λ := fun ψ a v u =>
    AddSubgroup.mem_comap.1 (le (Λ.toAddSubgroup.comap ψ.toAddMonoidHom) (fun k x => AddSubgroup.mem_comap.2 (a k x)) v u)
  have c1 := fun (k : ℕ) x => cl (B L' (θ ^ k • π (IsAbsPropPred2 x))) fun l y => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, ← p, ← matrix_eq_lem_230]; exact g _ _
  have c2 := cl (θ • .id) fun k x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_succ']; exact g _ _
  obtain ⟨L, Θ, z, a, b, c⟩ := matrix_inj_iff_of_submodule_lem (L' := L') β fun x u y v => by
    simpa only [LinearMap.flip_apply] using cl ((B L').flip y) (fun k x => by rw [LinearMap.flip_apply]; exact c1 k x y v) x u
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (matrix_eq_zero_lem_264 j)⟩
  obtain ⟨φ, hφ⟩ := matrixDef π fun j => (b _).1 (by simpa only [pow_zero, one_smul, matrix_eq_zero_lem_264] using g 0 (Pi.single j 1))
  obtain ⟨Ω, h_step_hyp_61992⟩ := matrixDef (θ • Θ.mulVecLin) fun j => (b _).1 (by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, mulVecLin_apply] using c2 _ (d j))
  exact ⟨L, Θ, φ, Ω, z, a, c, hφ, h_step_hyp_61992, fun N e j => le N e _ (d j)⟩
open scoped Classical in
theorem artin_galois_prop_lem_2514 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (h : J ∈ matrix_linear_nonempty_lem_12 L') (P : MatrixLinearNs946 L' J E' A ⊤) (cm : CombinatoricsGraphNs366 E) (t : CoreArithmeticNs1322 L' E A P.e P.f P.c) {π : IsPolynomialRingsEqPred490 m ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 m ℂ}
    (p1 : ∀ x, π x ∈ CoreArithmeticNs2152 L' P.e P.f) (p2 : ∀ w ∈ CoreArithmeticNs2152 L' P.e P.f, π w = w) (core_arithmetic_ne_zero_lem_70 : ∀ x y, B L' (π x) (π y) = B L' x (π y))
    (matrix_linear_le_lem_512 : ∀ x y, π (B L' x y) = B L' (π x) (π y)) (core_arithmetic_iff_lem_736 : ∀ σ, CoreArithmeticNs226 E σ (.refl ℂ) → ∀ x, π (S σ x) = S σ (π x)) {θ : ℂ} (h_le_hyp_7984 : θ ∈ E)
    (core_arithmetic_exists_lem_50 : IsIntegral ℤ θ) (h_step_hyp_47404 : star θ = θ) (h_step_hyp_20378 : ∀ σ ρ : LinearRecurrenceNs94, σ θ = ρ θ → CoreArithmeticNs226 E σ ρ) {T : Finset LinearRecurrenceNs94} (T1 : ∀ ρ : LinearRecurrenceNs94, ∃ σ ∈ T, σ θ = ρ θ)
    (MatrixLinearNs352 : ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ) {N : ℕ} (l : (minpoly ℤ θ).natDegree ≤ N)
    (β : Module.Basis (Fin n) ℤ (Submodule.span ℤ (CoreArithmeticNs3620 π θ N))) :
    ∃ (L : MatrixMatrixSumStruct n) (φ : Matrix (Fin n) (Fin m) ℤ) (Θ : Matrix (Fin m) (Fin n) ℂ) (ι : IsPolynomialRingsEqPred490 m ℂ → IsPolynomialRingsEqPred490 n ℂ), ((∀ i j, Θ i j = (β j).1 i) ∧
      (∀ v, (∀ σ, Θ *ᵥ S σ v = 0) → v = 0) ∧ (∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y)) ∧
      (∀ σ x, Θ *ᵥ S σ (coreArithmeticDef_2886 φ *ᵥ x) = π (S σ x)) ∧ ∀ (σ : LinearRecurrenceNs94) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0) ∧
    CoreArithmeticNs40 L L' φ ∧ matrixMatrixDef_34 φ *ᵥ J ∈ matrix_linear_nonempty_lem_12 L ∧ (⊤ ≤ Submodule.span ℚ {v | ∃ (ω : CoreArithmeticNs1920 n ℚ) (x : IsPolynomialRingsEqPred490 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
      v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
    ∃ P' : MatrixLinearNs946 L (matrixMatrixDef_34 φ *ᵥ J) E A ⊤, P'.Full ∧ P'.μ = P.μ ∧ P'.e = ι ∘ P.e ∧ P'.f = ι ∘ P.f := by
  obtain ⟨L, Θ, φ, Ω, hβ, inj, hm, hφ, h_step_hyp_61992, ind⟩ := matrix_inj_exists_of_submodule_nat_deg_lem matrix_linear_le_lem_512 core_arithmetic_exists_lem_50 l β
  have ex : ∀ u v, (∀ σ, Θ *ᵥ S σ u = Θ *ᵥ S σ v) → u = v := fun u v a =>
    sub_eq_zero.1 (finrank_exists_of_card_abs_lem a2 inj _ fun σ => by rw [map_sub, mulVec_sub, a, sub_self])
  have core_arithmetic_eq_zero_lem_780 := finrank_exists_of_card_abs_lem a2 inj
  have h_step_hyp_30912 : ∀ v, π (Θ *ᵥ v) = Θ *ᵥ v := fun v => p2 _
    (matrix_linear_mem_of_submodule_matrix_lem_24 (ind (CoreArithmeticNs2152 L' P.e P.f).toAddSubgroup fun k x => Submodule.smul_mem _ _ (p1 _)) v)
  have fx : ∀ σ : LinearRecurrenceNs94, σ θ = θ → ∀ i j, σ (Θ i j) = Θ i j := fun σ a i j => by
    have := ind ((S σ).toAddMonoidHom.eqLocus (.id _)) (fun k x => show S σ _ = θ ^ k • π (IsAbsPropPred2 x) by
      rw [artin_galois_eq_lem_8172, map_pow, a, ← core_arithmetic_iff_lem_736 σ (h_step_hyp_20378 _ _ a), matrix_linear_eq_lem_7798]) j
    rw [mulVec_single_one] at this
    exact congrFun this i
  have fx' : ∀ σ : LinearRecurrenceNs94, σ θ = θ → ∀ v, S σ (Θ *ᵥ v) = Θ *ᵥ S σ v := fun σ a v =>
    (artin_galois_eq_of_matrix_lem_80 σ v Θ).trans (congrArg (· *ᵥ _) (Matrix.ext (fx σ a)))
  have pl : ∀ σ ρ : LinearRecurrenceNs94, σ θ = ρ θ → ∀ i j, σ (Θ i j) = ρ (Θ i j) := fun σ ρ a i j =>
    ρ.symm_apply_eq.1 (fx (σ.trans ρ.symm) (ρ.symm_apply_eq.2 a) i j)
  have h_step_hyp_30392 : ∀ σ x, Θ *ᵥ S σ (coreArithmeticDef_2886 φ *ᵥ x) = π (S σ x) := fun σ x => by rw [matrix_eq_lem_1344, hφ]
  have polynomialRingsDef_984 : ∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y) := fun σ x y => by rw [matrix_eq_lem_1498, hm]
  have h_le_hyp_2194 : ∀ σ x y, Θ *ᵥ S σ (B L (coreArithmeticDef_2886 φ *ᵥ x) y) = B L' (S σ x) (Θ *ᵥ S σ y) := fun σ x y => by
    rw [polynomialRingsDef_984, h_step_hyp_30392, ← h_step_hyp_30912, core_arithmetic_ne_zero_lem_70]
  obtain ⟨ι, h_step_hyp_53702, ι2⟩ : ∃ ι : IsPolynomialRingsEqPred490 m ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ, (∀ x, ArtinGaloisNs846 E x → ArtinGaloisNs846 E (ι x)) ∧
      ∀ (σ : LinearRecurrenceNs94) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0 := by
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := finrank_submodule_matrix_exists_lem h_step_hyp_61992 h_le_hyp_7984 ((T.image fun τ => τ θ).erase θ) fun z a => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase a)
      exact (cm.2.2 τ θ h_le_hyp_7984).1
    refine ⟨Q ∘ₗ (coreArithmeticDef_2886 φ).mulVecLin, fun x a => witt_subspace_eq_lem_336 _ (a.coreArithmeticDef_2886 φ), fun σ x => (core_arithmetic_exists_lem_182 σ (coreArithmeticDef_2886 φ *ᵥ x)).trans ?_⟩
    rw [h_step_hyp_30392]
    split_ifs with a
    · rw [Finset.prod_eq_one fun z b => by
        rw [a]; exact div_self (sub_ne_zero.2 (a.symm.trans_ne (σ.injective.ne (Finset.ne_of_mem_erase b).symm))), one_smul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun b => a (σ.symm_apply_eq.1 b).symm, Finset.mem_image.2 (T1 σ.symm)⟩)
        (by simp), zero_smul]
  have ιB : ∀ x y, ι (B L' x y) = B L (ι x) (ι y) := fun x y => ex _ _ fun σ => by
    rw [polynomialRingsDef_984, ι2, ι2, ι2]
    split_ifs
    exacts [by rw [matrix_eq_lem_1498, matrix_linear_le_lem_512], by simp]
  have t' : CoreArithmeticNs1322 L E A (ι ∘ P.e) (ι ∘ P.f) P.c := ⟨t.two, fun i z => t.e0 i (by
      have := ι2 (.refl ℂ) (P.e i)
      rw [show ι _ = 0 from z, map_zero, mulVec_zero, if_pos (RingEquiv.refl_apply _ θ)] at this
      exact (this.trans (p2 _ (submodule_mem_lem_332 i))).symm), fun i => h_step_hyp_53702 _ (t.polynomial_rings_mem_lem_312 i), fun i => h_step_hyp_53702 _ (t.supp_coeff_eq_lem_2 i), fun i => ex _ _ fun σ => by
      simp only [Function.comp, ← map_smul, ← t.polynomial_rings_eq_lem_2330, artin_galois_eq_lem_6302, ι2, RingEquiv.trans_apply, poly_ideal_mem_lem_2, h_step_hyp_47404],
    fun i j => by simp only [Function.comp, ← ιB, t.he, map_smul], fun i j d => by simp only [Function.comp, ← ιB, t.coreArithmeticDef_570 i j d, map_zero]⟩
  have F : ∀ σ, ¬ CoreArithmeticNs226 E σ (.refl ℂ) → ∀ x y, B L (S σ (ι x)) (ι y) = 0 := fun σ p x y => core_arithmetic_eq_zero_lem_780 _ fun ρ => by
    rw [polynomialRingsDef_984, artin_galois_eq_lem_6302, ι2, ι2]
    split_ifs with a b
    exacts [(p (h_step_hyp_20378 _ _ (ρ.injective (a.trans b.symm)))).elim, map_zero _, by simp, by simp]
  have IsMatrixLinearEqPred1230 : ∀ (σ : LinearRecurrenceNs94) v, Θ.map σ *ᵥ v = S σ (Θ *ᵥ S σ.symm v) := fun σ v => by rw [artin_galois_eq_of_matrix_lem_80, artin_galois_eq_lem_2548]
  refine ⟨L, φ, Θ, ι, ⟨hβ, core_arithmetic_eq_zero_lem_780, polynomialRingsDef_984, h_step_hyp_30392, ι2⟩, ⟨?_, fun x => ext_iff_mulVec.2 fun y => inj ?_⟩, matrix_linear_mem_of_matrix_lem_78 T (Θ := fun σ => Θ.map σ) h
    (fun σ => pl (σ.trans val_lt_lem_128) σ ((cm.2.2 σ θ h_le_hyp_7984).2.symm.trans (congrArg σ h_step_hyp_47404))) (fun σ x y => by rw [IsMatrixLinearEqPred1230, IsMatrixLinearEqPred1230, IsMatrixLinearEqPred1230, polynomialRingsDef_984, matrix_eq_lem_1498])
    (fun σ y => by rw [IsMatrixLinearEqPred1230, IsMatrixLinearEqPred1230, matrix_linear_eq_lem_2534, h_le_hyp_2194, matrix_eq_lem_1498, artin_galois_eq_lem_2548 σ (mvpoly_poly_eq_lem_10 J)]) (fun x a => core_arithmetic_eq_zero_lem_780 x fun ρ => ?_) fun x a => core_arithmetic_eq_zero_lem_780 x fun σ => artin_galois_exists_lem_988 h fun y => ?_,
    ?_, artin_galois_eq_lem_8666 t' cm P.matrix_linear_le_lem_378 (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ _, F σ p _ _⟩) (fun σ i => ex _ _ fun ρ => ?_)
      fun W s a v _ => ?_⟩
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero φ.mulVecLin).2 fun x (z : φ *ᵥ x = 0) => ?_)).trans
      (Module.finrank_fin_fun ℤ)
    have a : π (IsAbsPropPred2 x) = 0 := by
      rw [← hφ, ← matrix_eq_lem_372, z, show IsAbsPropPred2 0 = (0 : IsPolynomialRingsEqPred490 n ℂ) from funext fun _ => Int.cast_zero, mulVec_zero]
    have b := artin_galois_exists_lem_988 h fun y => (gen P (deriv_sum_eq_of_coeff_lem (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) matrix_linear_iff_lem_1272
      (IsAbsPropPred2 x)) (fun σ i => ⟨trivial, show B L' (IsAbsPropPred2 x) (S σ (P.e i)) = 0 by
        rw [← matrix_linear_eq_lem_7798 σ x, ← matrix_eq_lem_1498, ← p2 _ (submodule_mem_lem_332 i), ← core_arithmetic_ne_zero_lem_70, a, map_zero, LinearMap.zero_apply, map_zero]⟩) (convex_measure_iff_lem_52.2 fun _ => trivial : y ∈ core_arithmetic_le_lem ⊤)).2
    exact funext fun i => Int.cast_eq_zero.1 (congrFun b i)
  · simp only [← mulVec_mulVec, matrix_eq_lem_230, matrix_eq_lem_372 φ, hm, hφ, matrix_linear_le_lem_512]
  · obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have := a σ b
    rw [show Θ.map σ = Θ.map ρ.symm from Matrix.ext (pl _ _ c), IsMatrixLinearEqPred1230] at this
    exact by_contra fun d => artin_galois_exists_lem_728 d this
  · rw [det_sum_eq_of_matrix_lem, ← artin_galois_eq_lem_2548 σ y, ← h_le_hyp_2194, det_sum_eq_of_matrix_lem, a, neg_zero, map_zero, mulVec_zero, neg_zero]
  · have c : ∀ z, Commute (Ω.map (Int.cast : ℤ → ℚ)) (ad L ℚ z) := fun z => ext_iff_mulVec.2 fun y => convex_measure_eq_lem_6694 (ex _ _ fun σ => by
      simp only [← mulVec_mulVec, matrix_eq_lem_2240, matrix_eq_lem_2252, matrix_eq_lem_1344, h_step_hyp_61992, polynomialRingsDef_984, map_smul])
    rw [← (Pi.basisFun ℚ _).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := ind (AddSubgroup.map (AddMonoidHom.mk' (fun y => Θ *ᵥ coeff_deg_sum_mem_lem y) fun x y =>
      (congrArg _ (funext fun _ => Rat.cast_add _ _)).trans (mulVec_add _ _ _)) (Submodule.span ℚ _).toAddSubgroup) (fun k x =>
      ⟨_, Submodule.subset_span (s := {v | ∃ (ω : CoreArithmeticNs1920 n ℚ) (x : IsPolynomialRingsEqPred490 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
        v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ⟨_, submoduleDef_248 x, fun z => (c z).pow_left k, rfl⟩, show Θ *ᵥ coeff_deg_sum_mem_lem _ = _ by
        induction k with
        | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul, matrix_eq_lem_2252, hφ]; exact congrArg π (funext fun _ => Rat.cast_intCast _)
        | succ k ih => rw [pow_succ', ← mulVec_mulVec, matrix_eq_lem_2252, h_step_hyp_61992, ih, pow_succ', mul_smul]⟩) j
    rwa [Pi.basisFun_apply, ← convex_measure_eq_lem_6694 (ex _ _ fun σ => by rw [matrix_linear_eq_lem_1762, matrix_linear_eq_lem_1762, matrix_mem_lem_142]; exact y2 : coeff_deg_sum_mem_lem y = coeff_deg_sum_mem_lem (Pi.single j 1))]
  · rw [matrix_linear_eq_lem_2534, h_le_hyp_2194, artin_galois_eq_lem_8172, mulVec_smul, artin_galois_eq_lem_6302, Function.comp, ι2]
    split_ifs
    exacts [by rw [← core_arithmetic_ne_zero_lem_70, ← matrix_linear_le_lem_512, ← artin_galois_eq_lem_6302, ← matrix_eq_lem_1498, matrix_linear_eq_lem_5466, artin_galois_eq_lem_8172, map_smul], by simp]
  · rw [ex v (∑ τ ∈ T, S τ (ι (Θ *ᵥ S τ.symm v))) fun ρ => ?_]
    · exact sum_mem fun τ _ => a τ _ (core_arithmetic_prop_lem_1694 (artin_galois_prop_lem_1438 ιB matrix_linear_mem_lem_2038) (fun i => ⟨submodule_mem_lem_332 i, submodule_le_lem_174 i⟩) (Set.mem_of_eq_of_mem (h_step_hyp_30912 _).symm (p1 _)))
    obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have d : (σ.trans ρ) θ = θ := ρ.eq_symm_apply.1 c
    rw [map_sum, mulVec_sum, Finset.sum_eq_single_of_mem σ b fun τ u w => by
      rw [artin_galois_eq_lem_6302, ι2, if_neg fun e => w (MatrixLinearNs352 τ u σ b (ρ.injective (e.trans d.symm)))], artin_galois_eq_lem_6302, ι2, if_pos d, fx' _ d, h_step_hyp_30912, ← artin_galois_eq_lem_6302, artin_galois_eq_lem_2548]
theorem artin_galois_iff_lem_64 (h : J ∈ matrix_linear_nonempty_lem_12 L') {e f : Fin r → IsPolynomialRingsEqPred490 m ℂ} {π : IsPolynomialRingsEqPred490 m ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 m ℂ} (p1 : ∀ x, π x ∈ CoreArithmeticNs2152 L' e f) (p2 : ∀ w ∈ CoreArithmeticNs2152 L' e f, π w = w)
    (core_arithmetic_ne_zero_lem_70 : ∀ x y, B L' (π x) (π y) = B L' x (π y)) : (∀ x y, B L' x (π y) = B L' (π x) y) ∧
      ∀ y, (∀ i, B L' (Sum.elim e f i) y = 0) ↔ π y = 0 := by
  have a : ∀ x y, B L' x (π y) = B L' (π x) y := fun x y => by rw [← core_arithmetic_ne_zero_lem_70, det_sum_eq_of_matrix_lem, core_arithmetic_ne_zero_lem_70, ← det_sum_eq_of_matrix_lem]
  refine ⟨a, fun y => ⟨fun k => artin_galois_exists_lem_988 h fun z => (a y z).symm.trans (core_arithmetic_prop_lem_1694 (deriv_sum_eq_of_coeff_lem (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) matrix_linear_iff_lem_1272 y) (fun i =>
    ⟨⟨trivial, (det_sum_eq_of_matrix_lem _ _).trans (neg_eq_zero.2 (k (.inl i)))⟩, trivial, (det_sum_eq_of_matrix_lem _ _).trans (neg_eq_zero.2 (k (.inr i)))⟩) (p1 z)).2, fun k i => ?_⟩⟩
  rw [← p2 (Sum.elim e f i) (by cases i; exacts [submodule_mem_lem_332 _, submodule_le_lem_174 _]), ← a, k, map_zero]
end PureShimura.LT.A
