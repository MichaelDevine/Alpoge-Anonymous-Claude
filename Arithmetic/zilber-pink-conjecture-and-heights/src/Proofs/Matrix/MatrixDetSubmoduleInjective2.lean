import Proofs.Matrix.MatrixDetSubgroup7
set_option autoImplicit false
noncomputable section
namespace AuxNs383.AuxNs2552
open Matrix aux_sym_9078
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev ψ : AuxNs196 g ℚ →+* AuxNs196 g ℝ := (Rat.castHom ℝ).mapMatrix
theorem aux_injective_lem_83 : Function.Injective (ψ (g := g)) := Matrix.map_injective (Rat.cast_injective (α := ℝ))
theorem aux_eq_lem_13089 (q : ℚ) (a : AuxNs196 g ℚ) : ψ (q • a) = q • ψ a := by ext i j; simp [Rat.smul_def]

theorem aux_decl_416 {𝔥 : Lie g} {u v : AuxNs196 g ℝ} (u1 : u * v = 1) (h : AuxStruct196 𝔥 u) (h' : AuxStruct196 𝔥 v) :
    ∃ φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥, ∀ A : 𝔥, u * ψ A.1 * v = ψ (φ A).1 := by
  have aux_sym_8753 := mul_eq_one_comm.1 u1
  choose B hB e using fun A : 𝔥 => h A.1 A.2
  have e' : ∀ A, ψ (B A) = u * ψ A.1 * v := fun A => by rw [show u * ψ A.1 = ψ (B A) * u from e A, mul_assoc, u1, mul_one]
  let f : 𝔥 →ₗ⁅ℚ⁆ 𝔥 :=
    { toFun := fun A => ⟨B A, hB A⟩
      map_add' := fun a b => Subtype.ext (aux_injective_lem_83 (by
        change ψ (B (a + b)) = ψ (B a + B b)
        rw [map_add, e', e', e', ← add_mul, ← mul_add, ← map_add]; rfl))
      map_smul' := fun q a => Subtype.ext (aux_injective_lem_83 (by
        change ψ (B (q • a)) = ψ (q • B a)
        rw [aux_eq_lem_13089, e', e', ← smul_mul_assoc, ← mul_smul_comm, ← aux_eq_lem_13089]; rfl))
      map_lie' := fun {a b} => Subtype.ext (aux_injective_lem_83 (by
        change ψ (B ⁅a, b⁆) = ψ (B a * B b - B b * B a)
        rw [e', show (⁅a, b⁆ : 𝔥).1 = a.1 * b.1 - b.1 * a.1 from rfl, map_sub, map_sub, map_mul, map_mul, map_mul,
          map_mul, e', e']
        linear_combination (norm := noncomm_ring) u * ψ b.1 * aux_sym_8753 * ψ a.1 * v - u * ψ a.1 * aux_sym_8753 * ψ b.1 * v)) }
  refine ⟨LieEquiv.ofBijective f ⟨fun a b hab => Subtype.ext (aux_injective_lem_83 ?_), fun a => ?_⟩, fun A => (e' A).symm⟩
  · have : u * ψ a.1 * v = u * ψ b.1 * v := (e' a).symm.trans ((congrArg (fun x : 𝔥 => ψ x.1) hab).trans (e' b))
    linear_combination (norm := noncomm_ring) v * this * u - aux_sym_8753 * (ψ a.1 - ψ b.1) * (v * u) - (ψ a.1 - ψ b.1) * aux_sym_8753
  · obtain ⟨b, hb, e⟩ := h' a.1 a.2
    refine ⟨⟨b, hb⟩, Subtype.ext (aux_injective_lem_83 ((e' _).trans ?_))⟩
    rw [mul_assoc, ← show v * ψ a.1 = ψ b * v from e, ← mul_assoc, u1, one_mul]

theorem aux_sym_8590 (l1 : AuxNs382) : auxDef_10655 := by
  classical
  rintro act h_step_41413 g 𝔥 Γ aux_sym_2720 aux_sym_8036 hn ⟨F, hF⟩ ⟨N₀, aux_sym_3759, hN⟩
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := act g
  have h_step_7673 : ∀ τ ∈ aux_sym_5808 g, ∀ A, auxDef_6068 τ A ↔ A = aux_sym_822 τ := fun τ hτ => ((l1 g).1 τ hτ).2.2.2.2
  have aux_sym_3 : ∀ u : Γ, u.1.1 * u⁻¹.1.1 = 1 := fun u => congrArg (fun x : Γ => x.1.1) (mul_inv_cancel u)
  have rat : ∀ u : Γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (θ : AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 g ℝ), (∀ A : 𝔥, θ (ψ A.1) = ψ (φ A).1) ∧
      ∀ τ ∈ aux_sym_108 𝔥, ∀ Y, auxDef_6068 τ Y → auxDef_6068 (aux_sym_4719 u.1.1 τ) (θ Y) := fun u => by
    obtain ⟨φ, hφ⟩ := aux_decl_416 (aux_sym_3 u) (hn _ u.2) (hn _ u⁻¹.2)
    refine ⟨φ, LinearMap.mulLeftRight ℝ (u.1.1, u⁻¹.1.1), hφ, fun τ hτ Y hY => ?_⟩
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (aux_sym_6438 _ u.1.2).2.2 τ hτ.1
    rw [h_step_7673 _ aux_sym_8407, aux_sym_6691, (h_step_7673 τ hτ.1 Y).1 hY, inv_eq_right_inv (aux_sym_3 u)]
    rfl
  let ι : aux_sym_5458 g →* symplecticGroup (Fin g) ℝ := MonoidHom.mk' (fun δ => ⟨aux_sym_833 δ, a2 δ⟩) fun _ _ =>
    Subtype.ext (Matrix.map_mul (f := Int.castRingHom ℝ))
  let H : Subgroup Γ := ι.range.comap Γ.subtype
  have hH : ∀ (u : Γ) (δ : aux_sym_5458 g), u.1.1 = aux_sym_833 δ → u ∈ H := fun u δ e => ⟨δ, Subtype.ext e.symm⟩
  have rep : ∀ (u : Γ) (δ : aux_sym_5458 g), u.1.1 = aux_sym_833 δ →
      aux_sym_96 𝔥 (fun u : Γ => aux_sym_4719 u.1.1) (fun u τ => (auxDef_13675 u.1.1 τ).det) 1 u δ := fun u δ e τ _ => by
    dsimp only
    rw [e, (a1 δ τ).1, (a1 δ τ).2, pow_one]
    exact ⟨rfl, rfl⟩
  haveI : Finite (Γ ⧸ H) := Finite.of_surjective (fun v : F => ((v.1⁻¹ : Γ) : Γ ⧸ H)) fun q => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨v, aux_sym_6589, δ, e⟩ := hF u⁻¹
    exact ⟨⟨v, aux_sym_6589⟩, (QuotientGroup.eq.2 (hH _ δ e)).symm⟩
  haveI : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨τ₀, t1, Y, t2, aux_sym_9222⟩ := id aux_sym_8036
  choose n n0 hc using fun v : Γ => h_step_41413 g 𝔥 τ₀ ⟨t1, aux_sym_2720, (h_step_7673 τ₀ t1 Y).1 aux_sym_9222 ▸ t2⟩ v.1.1 v.1.2 (hn _ v.2)
  refine ⟨aux_sym_2720, aux_sym_8036, one_pos, fun τ hτ => ⟨a3 τ, fun γ => ⟨⟨((aux_sym_6438 _ γ.1.2).2.2 τ hτ.1).1, ?_⟩, fun δ => ?_⟩⟩,
    fun γ => ⟨(aux_sym_6438 _ γ.1.2).1.mono fun _ h => h.1, fun p q => ((aux_sym_6438 _ γ.1.2).2.1 p q).mono fun _ h => h.1⟩, rat,
    fun γ τ hτ => ?_, H.normalCore, N₀ * ∏ v ∈ F, n v, inferInstance, inferInstance,
    mul_pos aux_sym_3759 (Finset.prod_pos fun v _ => n0 v), fun γ hγ => ?_, fun δ hδ h_step_12766 => ?_⟩
  · obtain ⟨φ, θ, h1, h2⟩ := rat γ
    obtain ⟨Y, aux_sym_2778, y2⟩ := hτ.2
    refine ⟨θ Y, (Submodule.span_le (p := (aux_sym_4713 𝔥).comap θ)).2 ?_ aux_sym_2778, h2 τ hτ Y y2⟩
    rintro _ ⟨A, hA, rfl⟩
    exact Submodule.subset_span ⟨_, (φ ⟨A, hA⟩).2, (h1 ⟨A, hA⟩).symm⟩
  · obtain ⟨aux_sym_8407, aux_sym_6691⟩ := ((aux_sym_6438 _ γ.1.2).2.2 τ hτ.1).2.2.2 _ δ.1.2
    exact ⟨aux_sym_8407, (congrArg det aux_sym_6691).trans (det_mul _ _)⟩
  · rw [pow_one, pow_one]
    exact ((aux_sym_6438 _ γ.1.2).2.2 τ hτ.1).2.2.1
  · obtain ⟨δ, e⟩ := H.normalCore_le hγ
    exact ⟨δ, rep γ δ (congrArg Subtype.val e).symm⟩
  · obtain ⟨γ, e⟩ := hN δ (fun p q => (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans (hδ p q)) h_step_12766
    refine ⟨γ, fun b => ?_, rep γ δ e⟩
    obtain ⟨v, aux_sym_6589, ε, e1⟩ := hF b
    obtain ⟨δ', e2⟩ := hc v δ (fun p q => (Int.natCast_dvd_natCast.2
      ((Finset.dvd_prod_of_mem n aux_sym_6589).mul_left _)).trans (hδ p q)) h_step_12766
    have m1 := hH _ ε e1
    have aux_sym_1112 := hH (v * γ * v⁻¹) δ' (by
      change v.1.1 * γ.1.1 * v⁻¹.1.1 = _
      rw [show γ.1.1 = aux_sym_833 δ from e, e2, mul_assoc, aux_sym_3, mul_one])
    convert H.mul_mem (H.mul_mem m1 aux_sym_1112) (H.inv_mem m1) using 1
    group
end AuxNs383.AuxNs2552
