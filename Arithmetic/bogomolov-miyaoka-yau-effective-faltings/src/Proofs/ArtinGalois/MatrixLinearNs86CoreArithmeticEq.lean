import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

namespace ArtinGaloisNs330

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem core_arithmetic_eq_lem_15176 (X : Frame k F) (f h : F) : mvpoly_poly_val_exists_lem X f h = f * X.D h := rfl

theorem artin_galois_eq_lem_4004 (X : Frame k F) : Transcendental k X.x := by
  haveI : CharZero k := MatrixLinearNs232.val_fld_5046 (F := F)
  intro hx
  have hi : IsIntegral k X.x := hx.isIntegral
  have hsep : (minpoly k X.x).Separable := (minpoly.irreducible hi).separable
  have h0 := X.D.map_aeval (minpoly k X.x) X.x
  rw [minpoly.aeval, X.D.map_zero, X.hD, smul_eq_mul, mul_one] at h0
  exact hsep.aeval_derivative_ne_zero (minpoly.aeval k X.x) h0.symm

theorem matrix_card_le_lem_18 (hC : LinearRecurrenceNs64) (X : Frame k F) (d : Derivation ℤ k k) :
    ∃ a : Derivation ℤ F F, ConvexMeasureNs256 d a := by
  haveI : CharZero k := MatrixLinearNs232.val_fld_5046 (F := F)
  have hnc : ∀ c : k, X.x ≠ algebraMap k F c := fun c h => by
    have := X.hD; rw [h, X.D.map_algebraMap] at this; exact zero_ne_one this
  haveI : FiniteDimensional (IntermediateField.adjoin k {X.x}) F := (hC.artinGaloisDef_748 k F X.x hnc).1
  let x' : IntermediateField.adjoin k {X.x} := ⟨X.x, IntermediateField.mem_adjoin_simple_self k X.x⟩
  have ht : Transcendental k x' := by
    rw [← transcendental_algebraMap_iff (algebraMap (IntermediateField.adjoin k {X.x}) F).injective]
    exact artin_galois_eq_lem_4004 X
  have htop : IntermediateField.adjoin k {x'} = ⊤ := by
    apply IntermediateField.map_injective (IntermediateField.adjoin k {X.x}).val
    rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  obtain ⟨A₁, hA₁, -⟩ := hC.val_fld_4538 k (IntermediateField.adjoin k {X.x}) x' ht htop d 0
  haveI : CharZero (IntermediateField.adjoin k {X.x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {X.x})).injective
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin k {X.x}) F := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨A, hA, -⟩ := hC.val_fld_6060 (IntermediateField.adjoin k {X.x}) F A₁
  refine ⟨A, fun c => ?_⟩
  rw [IsScalarTower.algebraMap_apply k (IntermediateField.adjoin k {X.x}) F, hA, hA₁,
    ← IsScalarTower.algebraMap_apply]

theorem artin_galois_eq_zero_lem_132 (hC : LinearRecurrenceNs64) (X : Frame k F) (δ : Derivation ℤ F F)
    (hk : ∀ c : k, δ (algebraMap k F c) = 0) (hx : δ X.x = 0) : δ = 0 := by
  let l : F →ₗ[k] F :=
    { toFun := δ, map_add' := δ.map_add, map_smul' := fun c f => by
        rw [Algebra.smul_def, δ.leibniz, hk]; simp [Algebra.smul_def] }
  let h_step_hyp_10260 : Derivation k F F := Derivation.mk' l (fun a b => δ.leibniz a b)
  have h := hC.val_fld_2134 k F X.D h_step_hyp_10260 X.x X.hD
  ext f
  have := congrArg (fun D : Derivation k F F => D f) h
  simpa [h_step_hyp_10260, l, hx] using this

theorem matrix_linear_eq_lem_9812 (a : Derivation ℤ F F) {u : F} (hu : u ≠ 0) (n : ℤ) :
    a (u ^ n) = n * u ^ n * (a u / u) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one₀ hu, a.leibniz, ih, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
  | pred m ih =>
    rw [zpow_sub_one₀ hu, a.leibniz, ih, a.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

end ArtinGaloisNs330

open ArtinGaloisNs330 in
theorem artin_galois_eq_zero_lem_268 : IsMatrixLinearEqPred1264 := by
  intro hC k F _ _ _ _ X
  have polynomial_rings_eq_lem_6780 : ∀ f (c : k), mvpoly_poly_val_exists_lem X f (algebraMap k F c) = 0 := fun f c => by
    rw [core_arithmetic_eq_lem_15176, X.D.map_algebraMap, mul_zero]
  have valDef_38 : ∀ f, mvpoly_poly_val_exists_lem X f X.x = f := fun f => by rw [core_arithmetic_eq_lem_15176, X.hD, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d f
    obtain ⟨a₀, h₀⟩ := matrix_card_le_lem_18 hC X d
    refine ⟨a₀ + mvpoly_poly_val_exists_lem X (f - a₀ X.x), ⟨fun c => ?_, ?_⟩, ?_⟩
    · rw [Derivation.add_apply, h₀, polynomial_rings_eq_lem_6780, add_zero]
    · rw [Derivation.add_apply, valDef_38]; ring
    · rintro a' ⟨h', hx'⟩
      have := artin_galois_eq_zero_lem_132 hC X (a' - (a₀ + mvpoly_poly_val_exists_lem X (f - a₀ X.x))) (fun c => by
          rw [Derivation.sub_apply, Derivation.add_apply, h', h₀, polynomial_rings_eq_lem_6780]; ring)
        (by rw [Derivation.sub_apply, Derivation.add_apply, valDef_38, hx']; ring)
      exact sub_eq_zero.mp this
  · intro f
    exact ⟨fun c => by rw [polynomial_rings_eq_lem_6780, Derivation.zero_apply, map_zero], fun h => rfl⟩
  · intro n f g q
    simp only [sum_eq_lem_6, core_arithmetic_eq_lem_15176, X.hD, mul_one, map_add, map_sub, Derivation.leibniz, Derivation.map_intCast,
      smul_eq_mul, mul_zero, add_zero]
    ring
  · intro d a ha
    refine ⟨fun a' ha' => ?_, fun n z q hz => ?_⟩
    · have := artin_galois_eq_zero_lem_132 hC X (a' - (a + mvpoly_poly_val_exists_lem X (a' X.x - a X.x))) (fun c => by
          rw [Derivation.sub_apply, Derivation.add_apply, ha', ha, polynomial_rings_eq_lem_6780]; ring)
        (by rw [Derivation.sub_apply, Derivation.add_apply, valDef_38]; ring)
      exact sub_eq_zero.mp this
    · have hcomm : ∀ h, a (X.D h) = X.D (a h) - X.D (a X.x) * X.D h := by
        have := artin_galois_eq_zero_lem_132 hC X (⁅a, X.D.restrictScalars ℤ⁆ + mvpoly_poly_val_exists_lem X (X.D (a X.x))) (fun c => by
            rw [Derivation.add_apply, Derivation.commutator_apply, polynomial_rings_eq_lem_6780]
            simp [ha c])
          (by rw [Derivation.add_apply, Derivation.commutator_apply, valDef_38]; simp [X.hD])
        intro h
        have h2 := congrArg (fun δ : Derivation ℤ F F => δ h) this
        simp only [Derivation.add_apply, Derivation.commutator_apply, core_arithmetic_eq_lem_15176, Derivation.zero_apply] at h2
        simp only [Derivation.coe_restrictScalars] at h2
        linear_combination h2
      have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hz
      rw [sum_eq_lem_6, a.leibniz_div, matrix_linear_eq_lem_9812 a hz n, hcomm z, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
