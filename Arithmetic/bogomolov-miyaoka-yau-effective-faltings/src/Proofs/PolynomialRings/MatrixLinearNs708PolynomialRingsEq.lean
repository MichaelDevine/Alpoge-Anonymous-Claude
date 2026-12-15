module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs708
open MvPolynomial Arithmetic2.V.EffectiveForm

variable (S : MatrixLinearNs708)

private theorem polynomial_rings_eq_lem_2210 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.E Ω]
    (D : Derivation ℚ Ω Ω) : ∃ D' : Derivation S.E Ω Ω, ∀ x, D' x = D x := by
  have hE : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  refine ⟨{ toFun := D
            map_add' := D.map_add
            map_smul' := fun c x => ?_
            map_one_eq_zero' := D.map_one_eq_zero
            leibniz' := D.leibniz }, fun _ => rfl⟩
  have hc : D (algebraMap S.E Ω c) = 0 :=
    MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 D (hE.isAlgebraic c).algebraMap
  rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero,
    smul_eq_mul]

private theorem polynomial_rings_eq_lem_3358 {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω]
    (D : Derivation F Ω Ω) : ∃ D' : Derivation ℚ Ω Ω, ∀ x, D' x = D x :=
  ⟨{ toFun := D
     map_add' := D.map_add
     map_smul' := fun c x => map_rat_smul D c x
     map_one_eq_zero' := D.map_one_eq_zero
     leibniz' := D.leibniz }, fun _ => rfl⟩

theorem PolynomialRingsNs1844.abelian_heights_exists_of_prime_spectrum_lem_2 {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.PolynomialRingsNs1844 g θ P o ξ C) :
    ∃ t : Fin Γ.p → Fin Γ.a → C, ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D P b = ∑ j, algebraMap C Ω (t i j) * D (algebraMap C Ω (Γ.u j)) := by
  classical
  set y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t with hy
  have hbasis : IsTranscendenceBasis ℚ y := Γ.basis
  obtain ⟨e, he⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (E := ℚ) (C := Ω) (K := Ω) hbasis
  have matrix_linear_eq_lem_5150 : ∀ (D : Derivation ℚ Ω Ω) x, D x = ∑ k, D (y k) * e k x := by
    intro D x
    have h0 : (D - ∑ k, D (y k) • e k) x = 0 := by
      refine MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 _ ?_ (hbasis.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨j, rfl⟩
      simp [he, -Fintype.sum_sum_type]
    simpa [sub_eq_zero, -Fintype.sum_sum_type] using h0
  have hcomm : ∀ k l x, e k (e l x) = e l (e k x) := by
    intro k l x
    rw [← sub_eq_zero, ← Derivation.commutator_apply, matrix_linear_eq_lem_5150]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Derivation.commutator_apply, he, he]
    split_ifs <;> simp
  choose coreArithmeticDef_222 heE using fun k => polynomial_rings_eq_lem_2210 S (e k)
  have h_step_hyp_54974 : ∀ (D : Derivation S.E Ω Ω) b, S.artinGaloisDef_1510 D P b = S.ω.value_2 b o ξ (D.restrictScalars S.k) :=
    fun D b => S.G.zmod_eq_lem_400 S.homogeneous b (D.restrictScalars S.k) Γ.convex_measure_prop_lem_1812 Γ.mvpolyPolyCardDef_18
  have h_step_hyp_58712 : ∀ (D : Derivation S.E Ω Ω) b, S.artinGaloisDef_1510 D P b = ∑ l, aeval ξ (S.ω.c b o l) * D (ξ l) :=
    fun D b => h_step_hyp_54974 D b
  have matrixLinearDef_1242 : ∀ (D : Derivation S.E Ω Ω) i, ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D P b =
      ∑ k, D (y k) * ∑ b, Γ.lam i b • S.artinGaloisDef_1510 (coreArithmeticDef_222 k) P b := by
    intro D i
    obtain ⟨D₀, h_eq_hyp_3386⟩ := polynomial_rings_eq_lem_3358 D
    have h_ne_zero_hyp_490 : ∀ l, D (ξ l) = ∑ k, D (y k) * coreArithmeticDef_222 k (ξ l) := fun l => by
      rw [← h_eq_hyp_3386, matrix_linear_eq_lem_5150]
      simp only [h_eq_hyp_3386, heE]
    simp only [h_step_hyp_58712, Algebra.smul_def, h_ne_zero_hyp_490, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
  set τ : Fin Γ.p → Fin Γ.a → Ω := fun i j => ∑ b, Γ.lam i b • S.artinGaloisDef_1510 (coreArithmeticDef_222 (Sum.inl j)) P b with hτ
  have h_step_hyp_12576 : ∀ (s : Γ.T) j, coreArithmeticDef_222 (Sum.inr s) (algebraMap C Ω (Γ.u j)) = 0 := by
    intro s j
    rw [heE]
    simpa [hy] using he (Sum.inr s) (Sum.inl j)
  have witt_subspace_eq_zero_lem_174 : ∀ s i, ∑ b, Γ.lam i b • S.artinGaloisDef_1510 (coreArithmeticDef_222 (Sum.inr s)) P b = 0 :=
    fun s => (Γ.kernel _).1 (h_step_hyp_12576 s)
  have sumDef_264 : ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D P b = ∑ j, τ i j * D (algebraMap C Ω (Γ.u j)) := by
    intro D i
    rw [matrixLinearDef_1242, Fintype.sum_sum_type]
    simp only [witt_subspace_eq_zero_lem_174, mul_zero, Finset.sum_const_zero, add_zero, hy, Sum.elim_inl]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hclosed : ∀ s i j, e (Sum.inr s) (τ i j) = 0 := by
    intro s i j
    have hc : ∀ b, coreArithmeticDef_222 (Sum.inr s) (S.artinGaloisDef_1510 (coreArithmeticDef_222 (Sum.inl j)) P b) =
        coreArithmeticDef_222 (Sum.inl j) (S.artinGaloisDef_1510 (coreArithmeticDef_222 (Sum.inr s)) P b) := by
      intro b
      have h : coreArithmeticDef_222 (Sum.inr s) (S.ω.value_2 b o ξ (coreArithmeticDef_222 (Sum.inl j))) -
          coreArithmeticDef_222 (Sum.inl j) (S.ω.value_2 b o ξ (coreArithmeticDef_222 (Sum.inr s))) =
          S.ω.value_2 b o ξ (fun x => coreArithmeticDef_222 (Sum.inr s) (coreArithmeticDef_222 (Sum.inl j) x) - coreArithmeticDef_222 (Sum.inl j) (coreArithmeticDef_222 (Sum.inr s) x)) :=
        S.closed Ω o ξ Γ.mvpolyPolyCardDef_18 b ((coreArithmeticDef_222 (Sum.inr s)).restrictScalars S.k) ((coreArithmeticDef_222 (Sum.inl j)).restrictScalars S.k)
      rw [h_step_hyp_54974, h_step_hyp_54974, ← sub_eq_zero]
      refine h.trans (Finset.sum_eq_zero fun l _ => ?_)
      simp only [heE, hcomm, sub_self, mul_zero]
    rw [← heE, hτ, map_sum]
    calc ∑ b, coreArithmeticDef_222 (Sum.inr s) (Γ.lam i b • S.artinGaloisDef_1510 (coreArithmeticDef_222 (Sum.inl j)) P b)
        = ∑ b, coreArithmeticDef_222 (Sum.inl j) (Γ.lam i b • S.artinGaloisDef_1510 (coreArithmeticDef_222 (Sum.inr s)) P b) :=
          Finset.sum_congr rfl fun b _ => by rw [Derivation.map_smul, Derivation.map_smul, hc]
      _ = coreArithmeticDef_222 (Sum.inl j) (∑ b, Γ.lam i b • S.artinGaloisDef_1510 (coreArithmeticDef_222 (Sum.inr s)) P b) := (map_sum _ _ _).symm
      _ = 0 := by rw [witt_subspace_eq_zero_lem_174, map_zero]
  have halg : ∀ i j, IsAlgebraic (gen fun j => algebraMap C Ω (Γ.u j)) (τ i j) := by
    intro i j
    have : CharZero (gen fun j => algebraMap C Ω (Γ.u j)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (gen fun j => algebraMap C Ω (Γ.u j))).injective
    refine MatrixLinearNs1930.matrix_linear_prop_lem_2136 (fun D => ?_)
    obtain ⟨D₀, h_eq_hyp_3386⟩ := polynomial_rings_eq_lem_3358 D
    have hU : ∀ j, D₀ (algebraMap C Ω (Γ.u j)) = 0 := fun j => by
      rw [h_eq_hyp_3386]
      exact D.map_algebraMap ⟨_, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
    rw [← h_eq_hyp_3386, matrix_linear_eq_lem_5150, Fintype.sum_sum_type]
    simp [hy, hU, hclosed]
  choose t ht using fun i j => RingHom.mem_range.1 ((Γ.closure (τ i j)).2 (halg i j))
  refine ⟨t, fun D i => ?_⟩
  rw [sumDef_264]
  simp only [ht]

end Corollaries.LogCotangent.MatrixLinearNs708
