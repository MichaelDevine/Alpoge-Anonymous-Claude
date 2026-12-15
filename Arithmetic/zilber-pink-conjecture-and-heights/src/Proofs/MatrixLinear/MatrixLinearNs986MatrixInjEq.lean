import Proofs.CoreArithmetic.CoreArithmeticNs192MatrixMatrix34
set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs192.MatrixLinearNs986
open Matrix MatrixLinearNs2372
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev ψ : AbelianHeightsNs14 g ℚ →+* AbelianHeightsNs14 g ℝ := (Rat.castHom ℝ).mapMatrix
theorem matrix_inj_eq_lem_6 : Function.Injective (ψ (g := g)) := Matrix.map_injective (Rat.cast_injective (α := ℝ))
theorem matrix_linear_exists_lem_1206 (q : ℚ) (a : AbelianHeightsNs14 g ℚ) : ψ (q • a) = q • ψ a := by ext i j; simp [Rat.smul_def]

theorem polynomial_rings_eq_lem_90 {𝔥 : Lie g} {u v : AbelianHeightsNs14 g ℝ} (u1 : u * v = 1) (h : MatrixLinearNs1586 𝔥 u) (h' : MatrixLinearNs1586 𝔥 v) :
    ∃ φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥, ∀ A : 𝔥, u * ψ A.1 * v = ψ (φ A).1 := by
  have core_arithmetic_eq_lem_20322 := mul_eq_one_comm.1 u1
  choose B hB e using fun A : 𝔥 => h A.1 A.2
  have e' : ∀ A, ψ (B A) = u * ψ A.1 * v := fun A => by rw [show u * ψ A.1 = ψ (B A) * u from e A, mul_assoc, u1, mul_one]
  let f : 𝔥 →ₗ⁅ℚ⁆ 𝔥 :=
    { toFun := fun A => ⟨B A, hB A⟩
      map_add' := fun a b => Subtype.ext (matrix_inj_eq_lem_6 (by
        change ψ (B (a + b)) = ψ (B a + B b)
        rw [map_add, e', e', e', ← add_mul, ← mul_add, ← map_add]; rfl))
      map_smul' := fun q a => Subtype.ext (matrix_inj_eq_lem_6 (by
        change ψ (B (q • a)) = ψ (q • B a)
        rw [matrix_linear_exists_lem_1206, e', e', ← smul_mul_assoc, ← mul_smul_comm, ← matrix_linear_exists_lem_1206]; rfl))
      map_lie' := fun {a b} => Subtype.ext (matrix_inj_eq_lem_6 (by
        change ψ (B ⁅a, b⁆) = ψ (B a * B b - B b * B a)
        rw [e', show (⁅a, b⁆ : 𝔥).1 = a.1 * b.1 - b.1 * a.1 from rfl, map_sub, map_sub, map_mul, map_mul, map_mul,
          map_mul, e', e']
        linear_combination (norm := noncomm_ring) u * ψ b.1 * core_arithmetic_eq_lem_20322 * ψ a.1 * v - u * ψ a.1 * core_arithmetic_eq_lem_20322 * ψ b.1 * v)) }
  refine ⟨LieEquiv.ofBijective f ⟨fun a b hab => Subtype.ext (matrix_inj_eq_lem_6 ?_), fun a => ?_⟩, fun A => (e' A).symm⟩
  · have : u * ψ a.1 * v = u * ψ b.1 * v := (e' a).symm.trans ((congrArg (fun x : 𝔥 => ψ x.1) hab).trans (e' b))
    linear_combination (norm := noncomm_ring) v * this * u - core_arithmetic_eq_lem_20322 * (ψ a.1 - ψ b.1) * (v * u) - (ψ a.1 - ψ b.1) * core_arithmetic_eq_lem_20322
  · obtain ⟨b, hb, e⟩ := h' a.1 a.2
    refine ⟨⟨b, hb⟩, Subtype.ext (matrix_inj_eq_lem_6 ((e' _).trans ?_))⟩
    rw [mul_assoc, ← show v * ψ a.1 = ψ b * v from e, ← mul_assoc, u1, one_mul]

theorem conjecture_proved_entry (l1 : coefficientNorm) : IsCoreArithmeticEqPred2256 := by
  classical
  rintro act h_step_hyp_46878 g 𝔥 Γ mvpoly_poly_submodule_exists_lem_6 coeff_ne_zero_of_val_lem hn ⟨F, hF⟩ ⟨N₀, MatrixLinearNs996, hN⟩
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := act g
  have h_step_hyp_8732 : ∀ τ ∈ absDef_314 g, ∀ A, IsSubmoduleEqPred8 τ A ↔ A = artinGaloisDef_132 τ := fun τ hτ => ((l1 g).1 τ hτ).2.2.2.2
  have polynomial_rings_eq_lem : ∀ u : Γ, u.1.1 * u⁻¹.1.1 = 1 := fun u => congrArg (fun x : Γ => x.1.1) (mul_inv_cancel u)
  have rat : ∀ u : Γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (θ : AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ), (∀ A : 𝔥, θ (ψ A.1) = ψ (φ A).1) ∧
      ∀ τ ∈ IsAbsExistsPred6 𝔥, ∀ Y, IsSubmoduleEqPred8 τ Y → IsSubmoduleEqPred8 (convexMeasureDef_382 u.1.1 τ) (θ Y) := fun u => by
    obtain ⟨φ, hφ⟩ := polynomial_rings_eq_lem_90 (polynomial_rings_eq_lem u) (hn _ u.2) (hn _ u⁻¹.2)
    refine ⟨φ, LinearMap.mulLeftRight ℝ (u.1.1, u⁻¹.1.1), hφ, fun τ hτ Y hY => ?_⟩
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (polynomial_rings_le_lem_1128 _ u.1.2).2.2 τ hτ.1
    rw [h_step_hyp_8732 _ mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, (h_step_hyp_8732 τ hτ.1 Y).1 hY, inv_eq_right_inv (polynomial_rings_eq_lem u)]
    rfl
  let ι : IsMultiplicativeSpectrumPoint g →* symplecticGroup (Fin g) ℝ := MonoidHom.mk' (fun δ => ⟨matrixMatrixDef_34 δ, a2 δ⟩) fun _ _ =>
    Subtype.ext (Matrix.map_mul (f := Int.castRingHom ℝ))
  let H : Subgroup Γ := ι.range.comap Γ.subtype
  have hH : ∀ (u : Γ) (δ : IsMultiplicativeSpectrumPoint g), u.1.1 = matrixMatrixDef_34 δ → u ∈ H := fun u δ e => ⟨δ, Subtype.ext e.symm⟩
  have rep : ∀ (u : Γ) (δ : IsMultiplicativeSpectrumPoint g), u.1.1 = matrixMatrixDef_34 δ →
      CoreArithmeticNs42 𝔥 (fun u : Γ => convexMeasureDef_382 u.1.1) (fun u τ => (coreArithmeticDef_2830 u.1.1 τ).det) 1 u δ := fun u δ e τ _ => by
    dsimp only
    rw [e, (a1 δ τ).1, (a1 δ τ).2, pow_one]
    exact ⟨rfl, rfl⟩
  haveI : Finite (Γ ⧸ H) := Finite.of_surjective (fun v : F => ((v.1⁻¹ : Γ) : Γ ⧸ H)) fun q => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨v, core_arithmetic_eq_lem_15176, δ, e⟩ := hF u⁻¹
    exact ⟨⟨v, core_arithmetic_eq_lem_15176⟩, (QuotientGroup.eq.2 (hH _ δ e)).symm⟩
  haveI : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨τ₀, t1, Y, t2, matrix_linear_le_lem_2088⟩ := id coeff_ne_zero_of_val_lem
  choose n n0 hc using fun v : Γ => h_step_hyp_46878 g 𝔥 τ₀ ⟨t1, mvpoly_poly_submodule_exists_lem_6, (h_step_hyp_8732 τ₀ t1 Y).1 matrix_linear_le_lem_2088 ▸ t2⟩ v.1.1 v.1.2 (hn _ v.2)
  refine ⟨mvpoly_poly_submodule_exists_lem_6, coeff_ne_zero_of_val_lem, one_pos, fun τ hτ => ⟨a3 τ, fun γ => ⟨⟨((polynomial_rings_le_lem_1128 _ γ.1.2).2.2 τ hτ.1).1, ?_⟩, fun δ => ?_⟩⟩,
    fun γ => ⟨(polynomial_rings_le_lem_1128 _ γ.1.2).1.mono fun _ h => h.1, fun p q => ((polynomial_rings_le_lem_1128 _ γ.1.2).2.1 p q).mono fun _ h => h.1⟩, rat,
    fun γ τ hτ => ?_, H.normalCore, N₀ * ∏ v ∈ F, n v, inferInstance, inferInstance,
    mul_pos MatrixLinearNs996 (Finset.prod_pos fun v _ => n0 v), fun γ hγ => ?_, fun δ hδ h_le_hyp_3512 => ?_⟩
  · obtain ⟨φ, θ, h1, h2⟩ := rat γ
    obtain ⟨Y, core_arithmetic_le_lem_1694, y2⟩ := hτ.2
    refine ⟨θ Y, (Submodule.span_le (p := (matrixLinearDef_666 𝔥).comap θ)).2 ?_ core_arithmetic_le_lem_1694, h2 τ hτ Y y2⟩
    rintro _ ⟨A, hA, rfl⟩
    exact Submodule.subset_span ⟨_, (φ ⟨A, hA⟩).2, (h1 ⟨A, hA⟩).symm⟩
  · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ((polynomial_rings_le_lem_1128 _ γ.1.2).2.2 τ hτ.1).2.2.2 _ δ.1.2
    exact ⟨mvpoly_poly_eq_lem_1986, (congrArg det polynomial_rings_eq_lem_4406).trans (det_mul _ _)⟩
  · rw [pow_one, pow_one]
    exact ((polynomial_rings_le_lem_1128 _ γ.1.2).2.2 τ hτ.1).2.2.1
  · obtain ⟨δ, e⟩ := H.normalCore_le hγ
    exact ⟨δ, rep γ δ (congrArg Subtype.val e).symm⟩
  · obtain ⟨γ, e⟩ := hN δ (fun p q => (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans (hδ p q)) h_le_hyp_3512
    refine ⟨γ, fun b => ?_, rep γ δ e⟩
    obtain ⟨v, core_arithmetic_eq_lem_15176, ε, e1⟩ := hF b
    obtain ⟨δ', e2⟩ := hc v δ (fun p q => (Int.natCast_dvd_natCast.2
      ((Finset.dvd_prod_of_mem n core_arithmetic_eq_lem_15176).mul_left _)).trans (hδ p q)) h_le_hyp_3512
    have m1 := hH _ ε e1
    have log_sum_prod_exists_lem := hH (v * γ * v⁻¹) δ' (by
      change v.1.1 * γ.1.1 * v⁻¹.1.1 = _
      rw [show γ.1.1 = matrixMatrixDef_34 δ from e, e2, mul_assoc, polynomial_rings_eq_lem, mul_one])
    convert H.mul_mem (H.mul_mem m1 log_sum_prod_exists_lem) (H.inv_mem m1) using 1
    group
end CoreArithmeticNs192.MatrixLinearNs986
