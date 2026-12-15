import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinear40
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixExistsIdeal

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix

variable {g : ℕ}

private def disjointDef (g : ℕ) : (Fin g ⊕ Fin g → ℚ) ≃ₗ[ℚ] PolynomialRingsStruct384 (Fin g) := LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ

private theorem core_arithmetic_eq_of_matrix_lem_316 (Ω : Matrix (Fin g) (Fin g) ℂ) (x) :
    convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem (disjointDef g x)) = matrixMatrixDef_136 Ω *ᵥ ((↑) ∘ x) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem core_arithmetic_iff_lem_992 (x y) : IsMatrixSumEqPred2 (disjointDef g x) (disjointDef g y) = x ⬝ᵥ -J (Fin g) ℚ *ᵥ y := by
  rw [neg_mulVec, J, fromBlocks_mulVec]
  simp [disjointDef, IsMatrixSumEqPred2, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem core_arithmetic_eq_lem_21822 {x} : disjointDef g x ∈ MatrixLinearNs2444 _ ↔ ∃ m : _ → ℤ, x = (↑) ∘ m := by
  simp only [funext_iff, Function.comp_apply, ← Classical.skolem (p := fun i (z : ℤ) => x i = z)]
  simp [MatrixLinearNs2444, disjointDef, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, eq_comm]

theorem matrix_exists_lem_108 {Ω N : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : MatrixLinearNs1282 Ω) {p : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)}
    (linear : ∀ a, convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem (p a)) = N *ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)) (idempotent : ∀ a, p (p a) = p a) (proper : p ≠ .id)
    {d : ℕ} (d₀ : d ≠ 0) (integral : ∀ l ∈ MatrixLinearNs2444 _, d • p l ∈ MatrixLinearNs2444 _) :
    ∃ h < g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ) (φ : PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g))
      (ψ : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h)), MatrixLinearNs1282 W ∧ (∀ a, convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem (φ a)) = M *ᵥ convex_measure_exists_lem_240 W (linear_recurrence_eq_of_computable_lem a)) ∧
      (∀ a b, IsMatrixSumEqPred2 (φ a) (φ b) = IsMatrixSumEqPred2 a b) ∧ (∀ a, φ (ψ a) = p a) ∧ (∀ a, ψ (φ a) = a) ∧ ∀ a, φ a ∈ MatrixLinearNs2444 _ → a ∈ MatrixLinearNs2444 _ := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℚ) (x : β → ℚ) :
      ((↑) : ℚ → ℂ) ∘ (X *ᵥ x) = X.map (↑) *ᵥ ((↑) ∘ x) := by
    ext; simp [mulVec, dotProduct]
  obtain ⟨E, hE⟩ : ∃ E : Matrix _ _ ℚ, ∀ x, disjointDef g (E *ᵥ x) = p (disjointDef g x) :=
    ⟨LinearMap.toMatrix' ((disjointDef g).symm.conj p), fun x => by simp [LinearEquiv.conj_apply]⟩
  choose m hm using fun i => (core_arithmetic_eq_lem_21822 (x := d • E *ᵥ ((↑) ∘ (Pi.single i 1 : _ → ℤ)))).1 (by
    rw [map_nsmul, hE]; exact integral _ (core_arithmetic_eq_lem_21822.2 ⟨_, rfl⟩))
  have he : (of fun a b => m b a).map (↑) = (d : ℚ) • E := by
    ext a b
    simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun (hm b) a).symm
  generalize (of fun a b => m b a) = e at he
  have matrixDef_724 : E * E = E := ext_iff_mulVec.2 fun x => (disjointDef g).injective (by rw [← mulVec_mulVec, hE, hE, idempotent])
  obtain ⟨h, le, W, M, Φ, Ψ, hW, period, form, range, inv, int⟩ := matrix_exists_lem_50 (Rat.castHom ℂ)
    (N := N) (e := e) h_step_hyp_61992 (Int.natCast_ne_zero.2 d₀) (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_mul, natCast_zsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix e = _ from he, Matrix.smul_mul,
        Matrix.mul_smul, matrixDef_724, Nat.cast_smul_eq_nsmul])) (by
      have : matrixMatrixDef_136 Ω * E.map ((↑) : ℚ → ℂ) = N * matrixMatrixDef_136 Ω := by
        ext a b
        have := linear (disjointDef g (Pi.single b 1))
        rw [← hE, core_arithmetic_eq_of_matrix_lem_316, core_arithmetic_eq_of_matrix_lem_316, cast, mulVec_mulVec, mulVec_mulVec, show ((↑) : ℚ → ℂ) ∘ Pi.single b 1 =
          Pi.single b 1 by ext; simp [Pi.single_apply, apply_ite], mulVec_single_one, mulVec_single_one] at this
        exact congrFun this a
      rw [← this, ← Matrix.mul_smul]
      congr 1
      ext a b
      simpa using congrArg ((↑) : ℚ → ℂ) (congrFun₂ he a b))
  replace range : Φ * Ψ = E := smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 d₀) (range.trans he)
  refine ⟨h, le.lt_of_ne ?_, W, M, disjointDef g ∘ₗ Φ.mulVecLin ∘ₗ (disjointDef h).symm,
    disjointDef h ∘ₗ Ψ.mulVecLin ∘ₗ (disjointDef g).symm, hW, (disjointDef h).surjective.forall.2 fun x => ?_,
    (disjointDef h).surjective.forall₂.2 fun x y => ?_, (disjointDef g).surjective.forall.2 fun x => by simp [range, hE],
    fun a => by simp [inv], (disjointDef h).surjective.forall.2 fun x hx => ?_⟩
  · rintro rfl
    refine proper (LinearMap.ext ((disjointDef h).surjective.forall.2 fun x => ?_))
    rw [← hE, ← range, mul_eq_one_comm.1 inv, one_mulVec, LinearMap.id_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, mulVecLin_apply, core_arithmetic_eq_of_matrix_lem_316,
      cast, mulVec_mulVec]
    exact congrArg (· *ᵥ _) period
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, mulVecLin_apply, core_arithmetic_iff_lem_992]
    rw [← form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  · obtain ⟨n, hn⟩ := (core_arithmetic_eq_lem_21822 (x := Φ *ᵥ x)).1 (by simpa using hx)
    exact core_arithmetic_eq_lem_21822.2 (int x n hn)

theorem core_arithmetic_eq_of_inj_lem_68 {G A B : Type} [Monoid G] [AddCommGroup A] [AddCommGroup B] (ρ : G →* AddMonoid.End B)
    {ι : A →+ B} (inj : Function.Injective ι) (schemes_curves_eq_lem_248 : ∀ σ a, ∃ a', ι a' = ρ σ (ι a)) :
    ∃ ρ' : G →* AddMonoid.End A, ∀ σ a, ι (ρ' σ a) = ρ σ (ι a) := by
  choose u hu using schemes_curves_eq_lem_248
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (u σ) fun a b => inj (by simp only [map_add, hu]),
    AddMonoidHom.ext fun a => inj ((hu 1 a).trans (by rw [map_one]; rfl))⟩,
    fun σ τ => AddMonoidHom.ext fun a => inj ((hu _ a).trans (by
      rw [map_mul]; exact ((hu σ _).trans (congrArg _ (hu τ a))).symm))⟩, hu⟩

theorem core_arithmetic_eq_lem_17762 : IsNcardAbsExistsPred18 := by
  intro g k c Γ X p c₀ hp
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ MatrixLinearNs2444 (Fin g)) : (c * k) • p l ∈ MatrixLinearNs2444 _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    matrix_exists_lem_108 X.absDef_314 hN hp.idempotent hp.proper (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : PolynomialRingsStruct384 (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := core_arithmetic_eq_of_inj_lem_68 X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.schemes_curves_eq_lem_248 σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.matrixLinearDef_40 hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  refine ⟨h, lt, ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀, fun a ha => int a (X.le ha),
    fun l hl => ?_, fun σ => (law σ).1, fun σ => (law σ).2⟩, (Set.encard_le_encard ?_).trans (Set.encard_image_le ι _)⟩
  · change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (core_arithmetic_mem_lem_446 fun m hm => (core_arithmetic_eq_lem_9014 (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, core_arithmetic_eq_lem_14402, hp.adjoint, keep, core_arithmetic_eq_lem_11608]
  · rintro y ⟨hy, a, rfl⟩
    exact ⟨ψ a, fun σ => inj (by rw [hu, hι, range, hy σ]), by rw [hι, range]⟩

end CoreArithmeticNs2522
