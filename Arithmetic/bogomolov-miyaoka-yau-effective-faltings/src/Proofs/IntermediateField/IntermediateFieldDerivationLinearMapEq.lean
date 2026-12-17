import Proofs.Derivation.DerivationMatrixDet33

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

namespace IntermediateFieldDerivationNs5

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_sym_6589 (X : Frame k F) (f h : F) : aux_sym_31 X f h = f * X.D h := rfl

theorem aux_lem_12907 (X : Frame k F) : Transcendental k X.x := by
  haveI : CharZero k := AuxNs699.fld_2218 (F := F)
  intro hx
  have hi : IsIntegral k X.x := hx.isIntegral
  have hsep : (minpoly k X.x).Separable := (minpoly.irreducible hi).separable
  have h0 := X.D.map_aeval (minpoly k X.x) X.x
  rw [minpoly.aeval, X.D.map_zero, X.hD, smul_eq_mul, mul_one] at h0
  exact hsep.aeval_derivative_ne_zero (minpoly.aeval k X.x) h0.symm

theorem aux_lem_19635 (hC : AuxNs2638) (X : Frame k F) (d : Derivation ℤ k k) :
    ∃ a : Derivation ℤ F F, AuxNs1031 d a := by
  haveI : CharZero k := AuxNs699.fld_2218 (F := F)
  have hnc : ∀ c : k, X.x ≠ algebraMap k F c := fun c h => by
    have := X.hD; rw [h, X.D.map_algebraMap] at this; exact zero_ne_one this
  haveI : FiniteDimensional (IntermediateField.adjoin k {X.x}) F := (hC.aux_sym_5160 k F X.x hnc).1
  let x' : IntermediateField.adjoin k {X.x} := ⟨X.x, IntermediateField.mem_adjoin_simple_self k X.x⟩
  have ht : Transcendental k x' := by
    rw [← transcendental_algebraMap_iff (algebraMap (IntermediateField.adjoin k {X.x}) F).injective]
    exact aux_lem_12907 X
  have htop : IntermediateField.adjoin k {x'} = ⊤ := by
    apply IntermediateField.map_injective (IntermediateField.adjoin k {X.x}).val
    rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  obtain ⟨A₁, hA₁, -⟩ := hC.fld_1995 k (IntermediateField.adjoin k {X.x}) x' ht htop d 0
  haveI : CharZero (IntermediateField.adjoin k {X.x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {X.x})).injective
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin k {X.x}) F := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨A, hA, -⟩ := hC.fld_2684 (IntermediateField.adjoin k {X.x}) F A₁
  refine ⟨A, fun c => ?_⟩
  rw [IsScalarTower.algebraMap_apply k (IntermediateField.adjoin k {X.x}) F, hA, hA₁,
    ← IsScalarTower.algebraMap_apply]

theorem eq_zero_of_derivation_alg_hom_lem_3 (hC : AuxNs2638) (X : Frame k F) (δ : Derivation ℤ F F)
    (hk : ∀ c : k, δ (algebraMap k F c) = 0) (hx : δ X.x = 0) : δ = 0 := by
  let l : F →ₗ[k] F :=
    { toFun := δ, map_add' := δ.map_add, map_smul' := fun c f => by
        rw [Algebra.smul_def, δ.leibniz, hk]; simp [Algebra.smul_def] }
  let h_step_9031 : Derivation k F F := Derivation.mk' l (fun a b => δ.leibniz a b)
  have h := hC.fld_949 k F X.D h_step_9031 X.x X.hD
  ext f
  have := congrArg (fun D : Derivation k F F => D f) h
  simpa [h_step_9031, l, hx] using this

theorem eq_of_derivation_lem_525 (a : Derivation ℤ F F) {u : F} (hu : u ≠ 0) (n : ℤ) :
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

end IntermediateFieldDerivationNs5

open IntermediateFieldDerivationNs5 in
theorem aux_lem_10099 : auxDef_9098 := by
  intro hC k F _ _ _ _ X
  have aux_sym_10083 : ∀ f (c : k), aux_sym_31 X f (algebraMap k F c) = 0 := fun f c => by
    rw [aux_sym_6589, X.D.map_algebraMap, mul_zero]
  have aux_sym_10462 : ∀ f, aux_sym_31 X f X.x = f := fun f => by rw [aux_sym_6589, X.hD, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d f
    obtain ⟨a₀, h₀⟩ := aux_lem_19635 hC X d
    refine ⟨a₀ + aux_sym_31 X (f - a₀ X.x), ⟨fun c => ?_, ?_⟩, ?_⟩
    · rw [Derivation.add_apply, h₀, aux_sym_10083, add_zero]
    · rw [Derivation.add_apply, aux_sym_10462]; ring
    · rintro a' ⟨h', hx'⟩
      have := eq_zero_of_derivation_alg_hom_lem_3 hC X (a' - (a₀ + aux_sym_31 X (f - a₀ X.x))) (fun c => by
          rw [Derivation.sub_apply, Derivation.add_apply, h', h₀, aux_sym_10083]; ring)
        (by rw [Derivation.sub_apply, Derivation.add_apply, aux_sym_10462, hx']; ring)
      exact sub_eq_zero.mp this
  · intro f
    exact ⟨fun c => by rw [aux_sym_10083, Derivation.zero_apply, map_zero], fun h => rfl⟩
  · intro n f g q
    simp only [aux_decl_27, aux_sym_6589, X.hD, mul_one, map_add, map_sub, Derivation.leibniz, Derivation.map_intCast,
      smul_eq_mul, mul_zero, add_zero]
    ring
  · intro d a ha
    refine ⟨fun a' ha' => ?_, fun n z q hz => ?_⟩
    · have := eq_zero_of_derivation_alg_hom_lem_3 hC X (a' - (a + aux_sym_31 X (a' X.x - a X.x))) (fun c => by
          rw [Derivation.sub_apply, Derivation.add_apply, ha', ha, aux_sym_10083]; ring)
        (by rw [Derivation.sub_apply, Derivation.add_apply, aux_sym_10462]; ring)
      exact sub_eq_zero.mp this
    · have hcomm : ∀ h, a (X.D h) = X.D (a h) - X.D (a X.x) * X.D h := by
        have := eq_zero_of_derivation_alg_hom_lem_3 hC X (⁅a, X.D.restrictScalars ℤ⁆ + aux_sym_31 X (X.D (a X.x))) (fun c => by
            rw [Derivation.add_apply, Derivation.commutator_apply, aux_sym_10083]
            simp [ha c])
          (by rw [Derivation.add_apply, Derivation.commutator_apply, aux_sym_10462]; simp [X.hD])
        intro h
        have h2 := congrArg (fun δ : Derivation ℤ F F => δ h) this
        simp only [Derivation.add_apply, Derivation.commutator_apply, aux_sym_6589, Derivation.zero_apply] at h2
        simp only [Derivation.coe_restrictScalars] at h2
        linear_combination h2
      have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hz
      rw [aux_decl_27, a.leibniz_div, eq_of_derivation_lem_525 a hz n, hcomm z, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
