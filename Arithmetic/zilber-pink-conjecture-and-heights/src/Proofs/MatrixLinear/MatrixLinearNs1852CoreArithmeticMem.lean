import Proofs.MatrixLinear.MatrixLinearNs2894MatrixLinearLt

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642.MatrixLinearNs1852
open Matrix Complex CoreArithmeticNs192 Finset MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs2894
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie artinGaloisDef_1040 arithmeticAction den IsSubmoduleEqPred8 IsAbsExistsPred6 absDef_314 artinGaloisDef_132 toR combinatoricsGraphDef_32 ConvexMeasureNs1540 finrankDef_12 matrixLinearDef_666 norm_sum_le_lem PolynomialRingsNs660 coefficientNorm ArtinGaloisNs94 ArtinGaloisNs1838 ConvexMeasureNs386 MatrixLinearNs2856 ArtinGaloisNs2432 MatrixLinearNs2338 matrixMatrixDef_250 ArtinGaloisNs1668 submoduleAbsDef)
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 matrix_linear_nonempty_lem_12 matrix_linear_prop_of_mvpoly_poly_lem_2 matrixLinearDef_510 MatrixLinearNs718 IsFrame IsMatrixLinearEqPred634 SchemesCurvesGaloisNs)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ} (c : CombinatoricsGraphNs30 L J₀ g m) (h₀ : J₀ ∈ matrix_linear_nonempty_lem_12 L)

theorem core_arithmetic_mem_lem_390 (l1 : coefficientNorm) {𝔨 : Lie g} {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : τ ∈ IsAbsExistsPred6 𝔨 ↔ artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔨 :=
  ⟨fun ⟨_, _, a, b⟩ => (((l1 g).1 τ h).2.2.2.2 _).1 b ▸ a, fun a => ⟨h, _, a, (((l1 g).1 τ h).2.2.2.2 _).2 rfl⟩⟩

abbrev coreArithmeticDef_62 (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))

theorem matrix_linear_eq_lem_2974 (X : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℚ) :
    (fun i => ((X.map (Int.cast : ℤ → ℚ) *ᵥ x) i : ℝ)) = X.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (x i : ℝ) :=
  funext fun i => by simp [mulVec, dotProduct]

include h₀
theorem sum_eq_lem_20 {𝔨 : Lie g} {U : Submodule ℚ (Fin n → ℚ)} (h1 : ∀ A ∈ 𝔨, ∃ x ∈ U, ∃ w, A = contDef_18 ℚ c x + submoduleZmodSubmoduleDef ℚ c w)
    (h2 : ∀ x ∈ U, ∃ w, contDef_18 ℚ c x + submoduleZmodSubmoduleDef ℚ c w ∈ 𝔨) (x : Fin n → ℝ) : x ∈ coreArithmeticDef_62 U ↔ ∃ w, contDef_18 ℝ c x + submoduleZmodSubmoduleDef ℝ c w ∈ matrixLinearDef_666 𝔨 := by
  refine ⟨fun h => ?_, fun ⟨w, h⟩ => ?_⟩
  · have : coreArithmeticDef_62 U ≤ (matrixLinearDef_666 𝔨 ⊔ (submoduleZmodSubmoduleDef ℝ c).range).comap (contDef_18 ℝ c) := Submodule.span_le.2 (by
      rintro _ ⟨x, a, rfl⟩
      obtain ⟨w, b⟩ := h2 x a
      refine Submodule.mem_sup.2 ⟨toR _, Submodule.subset_span ⟨_, b, rfl⟩, _, ⟨-fun i => (w i : ℝ), rfl⟩, ?_⟩
      rw [matrix_linear_eq_lem_1430, matrix_eq_lem_174, matrix_eq_lem_2822, map_neg, add_neg_cancel_right])
    obtain ⟨A, a, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨-w, by rwa [← e, map_neg, add_neg_cancel_right]⟩
  · have : matrixLinearDef_666 𝔨 ≤ (coreArithmeticDef_62 U).map (contDef_18 ℝ c) ⊔ (submoduleZmodSubmoduleDef ℝ c).range := Submodule.span_le.2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨x, b, w, rfl⟩ := h1 A a
      exact Submodule.mem_sup.2 ⟨_, ⟨_, Submodule.subset_span ⟨x, b, rfl⟩, (matrix_eq_lem_174 c x).symm⟩, _, ⟨_, (matrix_eq_lem_2822 c w).symm⟩,
        (matrix_linear_eq_lem_1430 _ _).symm⟩)
    obtain ⟨_, ⟨y, b, rfl⟩, _, ⟨w', rfl⟩, e⟩ := Submodule.mem_sup.1 (this h)
    exact matrix_linear_eq_lem_11976 c h₀ (matrix_eq_lem_1214 c w') (matrix_eq_lem_1214 c w) e ▸ b

theorem matrix_linear_iff_of_submodule_lem_4 (l1 : coefficientNorm) (p : IsPolynomialRingsExistsPred100) {𝔨 : Lie g} {U : Submodule ℚ (Fin n → ℚ)}
    (k : ∀ x, x ∈ coreArithmeticDef_62 U ↔ ∃ w, contDef_18 ℝ c x + submoduleZmodSubmoduleDef ℝ c w ∈ matrixLinearDef_666 𝔨) {τ : ArtinGaloisNs1088 g} {x : Fin n → ℝ} (o : c.ArtinGaloisNs2824 τ x)
    (b : ∀ w, contDef_18 ℝ c x + submoduleZmodSubmoduleDef ℝ c w ∈ matrixLinearDef_666 𝔨 → τ ∈ IsAbsExistsPred6 𝔨) : τ ∈ IsAbsExistsPred6 𝔨 ↔ x ∈ PureShimura.IsAbsExistsPred6 L J₀ U := by
  refine ⟨fun h => ⟨matrix_linear_mem_lem_904 p h₀ o, ((coreArithmeticDef_62 U).smul_mem_iff (two_ne_zero (α := ℝ))).1 ((k _).2 ⟨c.t, ?_⟩)⟩,
    fun h => ((k x).1 h.2).elim b⟩
  rw [map_smul, ← abs_exists_lem_170, ← o.2]
  exact (core_arithmetic_mem_lem_390 l1 h.1).1 h

theorem matrix_linear_eq_of_matrix_lem_288 {R : Type} [Field R] [CharZero R] (M : Matrix (Fin n) (Fin n) R) :
    ∃ Φ : AbelianHeightsNs14 g R →ₗ[R] AbelianHeightsNs14 g R, ∀ x w, Φ (contDef_18 R c x + submoduleZmodSubmoduleDef R c w) = contDef_18 R c (M *ᵥ x) + submoduleZmodSubmoduleDef R c w := by
  obtain ⟨π, hπ⟩ := exp_prod_ne_zero_lem (R := R) c h₀
  refine ⟨LinearMap.id + contDef_18 R c ∘ₗ (M - 1).mulVecLin ∘ₗ π, fun x w => ?_⟩
  rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply, hπ, mulVecLin_apply,
    sub_mulVec, one_mulVec, map_sub]
  abel

theorem polynomial_rings_eq_lem_90 (γ : GL (Fin n) ℤ) (h : IsMatrixLinearEqPred634 L J₀ γ) : ∃ (φ : c.complexAnalyticDef_2 ≃ₗ⁅ℚ⁆ c.complexAnalyticDef_2) (ψ : AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ),
    (∀ A : c.complexAnalyticDef_2, ψ (toR A.1) = toR (φ A).1) ∧ ∀ x, c.matrixLinearDef_28 (PureShimura.arithmeticAction γ x) = ψ (c.matrixLinearDef_28 x) := by
  choose Φ hΦ using matrix_linear_eq_of_matrix_lem_288 (R := ℚ) c h₀
  obtain ⟨ψ, hψ⟩ := matrix_linear_eq_of_matrix_lem_288 c h₀ (artinGaloisDef_1108 ℝ γ)
  have mem : ∀ M (A : c.complexAnalyticDef_2), Φ M A.1 ∈ c.complexAnalyticDef_2 := fun M A => by
    obtain ⟨x, w, e⟩ := (matrix_linear_iff_lem_690 c _).1 A.2
    exact (matrix_linear_iff_lem_690 c _).2 ⟨M *ᵥ x, w, by rw [e, hΦ]⟩
  have core_arithmetic_iff_lem_206 : ∀ M M', M * M' = 1 → ∀ A : c.complexAnalyticDef_2, Φ M (Φ M' A.1) = A.1 := fun M M' i A => by
    obtain ⟨x, w, e⟩ := (matrix_linear_iff_lem_690 c _).1 A.2
    rw [e, hΦ, hΦ, mulVec_mulVec, i, one_mulVec]
  have li : ∀ A B : c.complexAnalyticDef_2, Φ (artinGaloisDef_1108 ℚ γ) (A.1 * B.1 - B.1 * A.1) =
      Φ (artinGaloisDef_1108 ℚ γ) A.1 * Φ (artinGaloisDef_1108 ℚ γ) B.1 - Φ (artinGaloisDef_1108 ℚ γ) B.1 * Φ (artinGaloisDef_1108 ℚ γ) A.1 := fun A B => by
    obtain ⟨x, w, e⟩ := (matrix_linear_iff_lem_690 c _).1 A.2
    obtain ⟨y, w', e'⟩ := (matrix_linear_iff_lem_690 c _).1 B.2
    have := hΦ (artinGaloisDef_1108 ℚ γ) (ad L ℚ x *ᵥ y) 0
    rw [map_zero, add_zero, add_zero] at this
    rw [e, e', matrix_linear_eq_lem_2164, this, hΦ, hΦ, matrix_linear_eq_lem_2164, mulVec_mulVec, mulVec_mulVec, matrix_linear_eq_lem_11240 h]
  refine ⟨{ toFun := fun A => ⟨_, mem (artinGaloisDef_1108 ℚ γ) A⟩
            map_add' := fun A B => Subtype.ext (map_add (Φ _) A.1 B.1)
            map_smul' := fun r A => Subtype.ext (map_smul (Φ _) r A.1)
            map_lie' := fun {A B} => Subtype.ext (li A B)
            invFun := fun A => ⟨_, mem (artinGaloisDef_1108 ℚ γ⁻¹) A⟩
            left_inv := fun A => Subtype.ext (core_arithmetic_iff_lem_206 _ _ (matrix_linear_eq_lem_8980 γ).2 A)
            right_inv := fun A => Subtype.ext (core_arithmetic_iff_lem_206 _ _ (matrix_linear_eq_lem_8980 γ).1 A) }, ψ, fun A => ?_, fun x => ?_⟩
  · obtain ⟨x, w, e⟩ := (matrix_linear_iff_lem_690 c _).1 A.2
    change _ = toR (Φ (artinGaloisDef_1108 ℚ γ) A.1)
    rw [e, hΦ, matrix_linear_eq_lem_1430, matrix_linear_eq_lem_1430, matrix_eq_lem_174, matrix_eq_lem_174, matrix_eq_lem_2822, hψ, matrix_linear_eq_lem_2974]
  · rw [abs_exists_lem_170, abs_exists_lem_170, ← map_smul (contDef_18 ℝ c) _ x, hψ, mulVec_smul, map_smul]
    rfl

omit h₀
theorem artin_galois_prop_lem_526 (l1 : coefficientNorm) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_5530 : ArtinGaloisNs2432) (p : IsPolynomialRingsExistsPred100) : IsPolynomialRingsEventuallyPred2 := fun g n m L J₀ c h₀ => by
  refine ⟨fun U hU => ?_, fun 𝔨 le ⟨τ₁, h₁⟩ => ?_, polynomial_rings_eq_lem_90 c h₀⟩
  · let 𝔨 : Lie g := { U.map (contDef_18 ℚ c) ⊔ (submoduleZmodSubmoduleDef ℚ c).range with
      lie_mem' := fun {A B} a b => by
        obtain ⟨_, ⟨x, a', rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
        obtain ⟨_, ⟨y, b', rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 b
        exact Submodule.mem_sup_left (S := U.map (contDef_18 ℚ c)) ⟨_, hU x a' y b', (matrix_linear_eq_lem_2164 c x y w w').symm⟩ }
    have h1 : ∀ A ∈ 𝔨, ∃ x ∈ U, ∃ w, A = contDef_18 ℚ c x + submoduleZmodSubmoduleDef ℚ c w := fun A a => by
      obtain ⟨_, ⟨x, a', rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
      exact ⟨x, a', w, rfl⟩
    have h2 : ∀ x ∈ U, ∀ w, contDef_18 ℚ c x + submoduleZmodSubmoduleDef ℚ c w ∈ 𝔨 := fun x a w => Submodule.mem_sup.2 ⟨_, ⟨x, a, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    have h3 : ∀ w, submoduleZmodSubmoduleDef ℝ c w ∈ matrixLinearDef_666 𝔨 := matrix_linear_mem_lem_480 𝔨 c.z fun i => by
      have := h2 0 U.zero_mem (Pi.single i 1)
      rwa [map_zero, zero_add, submoduleZmodSubmoduleDef, Fintype.linearCombination_apply_single, one_smul] at this
    refine ⟨𝔨, fun A a => (matrix_linear_iff_lem_690 c A).2 (let ⟨x, _, h⟩ := h1 A a; ⟨x, h⟩), fun τ x o =>
      matrix_linear_iff_of_submodule_lem_4 c h₀ l1 p (sum_eq_lem_20 c h₀ h1 fun x a => ⟨0, h2 x a 0⟩) o fun w b => (core_arithmetic_mem_lem_390 l1 o.1.1).2 ?_⟩
    rw [o.2]
    exact add_mem (Submodule.smul_mem _ _ (((matrixLinearDef_666 𝔨).add_mem_iff_left (h3 w)).1 b)) (h3 c.t)
  · let U := (𝔨.toSubmodule ⊔ (submoduleZmodSubmoduleDef ℚ c).range).comap (contDef_18 ℚ c)
    have h2 : ∀ x, x ∈ U ↔ ∃ w, contDef_18 ℚ c x + submoduleZmodSubmoduleDef ℚ c w ∈ 𝔨 := fun x => ⟨fun h => by
      obtain ⟨A, a, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 h
      exact ⟨-w, by rwa [← e, map_neg, add_neg_cancel_right]⟩, fun ⟨w, h⟩ =>
        Submodule.mem_sup.2 ⟨_, h, _, ⟨-w, rfl⟩, by rw [map_neg, add_neg_cancel_right]⟩⟩
    have sp : MatrixLinearNs2372.IsMatrixMatrixEqZeroPred2 𝔨 := fun A a => submodule_iff_lem_164 c core_arithmetic_le_lem_2090 A (le a)
    refine ⟨U, fun x a y b => ?_, fun τ x o => matrix_linear_iff_of_submodule_lem_4 c h₀ l1 p (sum_eq_lem_20 c h₀ (fun A a => ?_) fun x => (h2 x).1) o fun w b =>
      (((val_fld_5530 g τ₁).2.1 𝔨 ⟨h₁.1, sp, (core_arithmetic_mem_lem_390 l1 h₁.1).1 h₁⟩).2.2.1 τ).2 ⟨o.1.1, sp, fun A a => ?_⟩⟩
    · obtain ⟨w, a⟩ := (h2 x).1 a
      obtain ⟨w', b⟩ := (h2 y).1 b
      exact (h2 _).2 ⟨0, by rw [map_zero, add_zero, ← matrix_linear_eq_lem_2164 c x y w w']; exact 𝔨.lie_mem a b⟩
    · obtain ⟨x, w, e⟩ := (matrix_linear_iff_lem_690 c A).1 (le a)
      exact ⟨x, (h2 x).2 ⟨w, e ▸ a⟩, w, e⟩
    · have a' : toR A ∈ matrixLinearDef_666 𝔨 := Submodule.subset_span ⟨A, a, rfl⟩
      obtain ⟨y, w', rfl⟩ := (matrix_linear_iff_lem_690 c A).1 (le a)
      rw [matrix_linear_eq_lem_1430, matrix_eq_lem_174, matrix_eq_lem_2822] at a' ⊢
      rw [o.2, matrix_linear_eq_lem_6360, ← matrix_linear_eq_lem_2164 c x _ w fun i => (w' i : ℝ)]
      exact Submodule.smul_mem _ _ (((core_arithmetic_le_lem_1308 g).2.2 𝔨).2.2.1 _ b _ a')

end MatrixLinearNs642.MatrixLinearNs1852
