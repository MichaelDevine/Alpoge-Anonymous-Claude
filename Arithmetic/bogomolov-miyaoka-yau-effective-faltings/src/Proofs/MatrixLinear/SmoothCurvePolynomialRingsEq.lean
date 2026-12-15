import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace MatrixLinearNs2626

open Module IntermediateField IsLocalRing

variable {M : ArtinGaloisNs80}

def polynomial_rings_eq_lem_76 (ψ : M.K) (A : Subalgebra M.O M.K) : AddSubgroup M.K where
  carrier := {x | IsMvpolyPolyNeZeroPred8 ψ A x}
  add_mem' {x y} hx hy := by
    have hx' : IsMvpolyPolyNeZeroPred8 ψ A x := hx
    have hy' : IsMvpolyPolyNeZeroPred8 ψ A y := hy
    intro P hP hA hψ
    rw [mul_add]
    exact add_mem (hx' P hP hA hψ) (hy' P hP hA hψ)
  zero_mem' := by
    intro P _ _ _
    rw [mul_zero]
    exact P.zero_mem
  neg_mem' {x} hx := by
    have hx' : IsMvpolyPolyNeZeroPred8 ψ A x := hx
    intro P hP hA hψ
    rw [mul_neg]
    exact neg_mem (hx' P hP hA hψ)

lemma polynomial_rings_prop_of_mvpoly_poly_lem_770 {ψ : M.K} {A : Subalgebra M.O M.K} {a x : M.K} (ha : a ∈ A)
    (hx : IsMvpolyPolyNeZeroPred8 ψ A x) : IsMvpolyPolyNeZeroPred8 ψ A (a * x) := by
  intro P hP hA hψ
  rw [mul_left_comm]
  exact mul_mem (hA ha) (hx P hP hA hψ)

lemma matrix_linear_exists_lem_202 {Γ : CoreArithmeticNs1128 M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    {ψ t x : M.K} (hA : MatrixLinearStruct96 Γ Q A) (ht : MvpolyPolyStruct58 ψ A t) (hx : x ∈ A)
    (core_arithmetic_eq_lem_15176 : IsMvpolyPolyNeZeroPred8 ψ A x) : ∃ a' ∈ A, x = t * a' := by
  refine (ht.2 x hx).1 ?_
  refine hA.normal (x * ψ) ?_
  intro P hP h_eq_hyp_2550
  by_cases hψ : ψ ∈ P
  · exact mul_mem (h_eq_hyp_2550 hx) hψ
  · rw [mul_comm]
    exact core_arithmetic_eq_lem_15176 P hP h_eq_hyp_2550 hψ

lemma submodule_ne_zero_lem_2 {F K : Type} [Field F] [Field K] [Algebra F K] {ψ : K}
    (hψ : Transcendental F ψ) : Transcendental F ψ⁻¹ :=
  fun h => hψ (IsAlgebraic.inv_iff.mp h)

lemma matrix_linear_prop_lem_534 (h_step_hyp_3012 : IsFinrankSubmoduleValIffPred) {ψ : M.K} (hψ : Transcendental M.F ψ)
    (A : Subalgebra M.O M.K) {r : M.K} (hr : r ∈ convex_measure_eq_lem_122 M.F ψ⁻¹) :
    IsMvpolyPolyNeZeroPred8 ψ A (ψ⁻¹ * r) := by
  intro P hP _ h_mem_hyp_2264
  have hinv : ψ⁻¹ ∈ P := (P.mem_or_inv_mem ψ).resolve_left h_mem_hyp_2264
  have hsub := ((h_step_hyp_3012 M.F M.K M.function.1 ψ⁻¹ (submodule_ne_zero_lem_2 hψ)).2.1 P hP).2 hinv
  rw [← mul_assoc, mul_inv_cancel₀ hψ.ne_zero, one_mul]
  exact hsub hr

lemma artin_galois_eq_lem_688 {F K : Type} [Field F] [Field K] [Algebra F K] (ψ : K) : F⟮ψ⁻¹⟯ = F⟮ψ⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self F ψ)
  · rw [adjoin_simple_le_iff]
    simpa using inv_mem (mem_adjoin_simple_self F ψ⁻¹)

lemma tensorLiouvilleDef_6 {O F ι : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [Algebra O F]
    [IsFractionRing O F] [Fintype ι] (g : ι → F) (hg : ∃ i, g i ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ d : ι → O, (∀ i, algebraMap O F (d i) = c * g i) ∧ ∃ i, IsUnit (d i) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i => ValuationRing.valuation O F (g i)) ⟨hg.choose, Finset.mem_univ _⟩
  have coeff_ne_zero_of_val_lem : g i₀ ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hg
    have h1 := hi₀ i (Finset.mem_univ _)
    rw [h, map_zero] at h1
    exact hi ((Valuation.zero_iff _).mp (le_antisymm h1 zero_le))
  have hint : ∀ i, ∃ d : O, algebraMap O F d = (g i₀)⁻¹ * g i := by
    intro i
    rw [← ValuationRing.mem_integer_iff, Valuation.mem_integer_iff, map_mul, map_inv₀]
    rw [inv_mul_le_one₀]
    · exact hi₀ i (Finset.mem_univ _)
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr coeff_ne_zero_of_val_lem)
  choose d hd using hint
  refine ⟨(g i₀)⁻¹, inv_ne_zero coeff_ne_zero_of_val_lem, d, hd, i₀, ?_⟩
  have h1 : algebraMap O F (d i₀) = algebraMap O F 1 := by
    rw [hd, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, map_one]
  rw [IsFractionRing.injective O F h1]
  exact isUnit_one

lemma matrix_linear_eq_lem_78 (hPl : WittSubspaceNs360) (h_step_hyp_20206 : ArtinGaloisNs1996) {Γ : CoreArithmeticNs1128 M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} {ψ : M.K} (hA : MatrixLinearStruct96 Γ Q A) (t : Γ.V) (ht : MvpolyPolyStruct58 ψ A t.1)
    (π : M.O) (hπ : π ∈ maximalIdeal M.O) :
    ∃ α : Fin (finrankDef_16 M.PolynomialRingsStruct14 Q (Γ.ρ t)) → Γ.V, (∀ j, (α j).1 ∈ A) ∧
      ∀ (d : Fin (finrankDef_16 M.PolynomialRingsStruct14 Q (Γ.ρ t)) → M.O) (y : M.K), y ∈ A →
        IsMvpolyPolyNeZeroPred8 ψ A (∑ j, algebraMap M.O M.K (d j) * (α j).1 + algebraMap M.O M.K π * y) →
          ∀ j, d j ∈ maximalIdeal M.O := by
  classical
  obtain ⟨-, -, -, hW⟩ := hPl M.PolynomialRingsStruct14 Γ.L (h_step_hyp_20206 M Γ).2.1
  have hball : ∀ σ f, f ∈ core_arithmetic_mem_lem_4 M.PolynomialRingsStruct14 Q σ ↔ Q.valuation f ≤ Q.valuation σ :=
    fun σ => ((hW Q hA.base).2 σ).1
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : Fin (finrankDef_16 M.PolynomialRingsStruct14 Q (Γ.ρ t)) → Quot (core_arithmetic_mem_lem_4 M.PolynomialRingsStruct14 Q 1) (core_arithmetic_mem_lem_4 M.PolynomialRingsStruct14 Q (Γ.ρ t)),
      LinearIndependent M.PolynomialRingsStruct14 v := by
    by_cases hfin : FiniteDimensional M.PolynomialRingsStruct14 (Quot (core_arithmetic_mem_lem_4 M.PolynomialRingsStruct14 Q 1) (core_arithmetic_mem_lem_4 M.PolynomialRingsStruct14 Q (Γ.ρ t)))
    · exact ⟨_, (Module.finBasis M.PolynomialRingsStruct14 _).linearIndependent⟩
    · have h0 : finrankDef_16 M.PolynomialRingsStruct14 Q (Γ.ρ t) = 0 := Module.finrank_of_not_finite hfin
      have : IsEmpty (Fin (finrankDef_16 M.PolynomialRingsStruct14 Q (Γ.ρ t))) := by
        rw [h0]
        infer_instance
      exact ⟨fun j => (IsEmpty.false j).elim, linearIndependent_empty_type⟩
  have hlift : ∀ j, ∃ a : Γ.V, a.1 ∈ A ∧ ∃ h : Γ.ρ a ∈ core_arithmetic_mem_lem_4 M.PolynomialRingsStruct14 Q 1,
      Submodule.Quotient.mk ⟨Γ.ρ a, h⟩ = v j := by
    intro j
    obtain ⟨⟨f, hf⟩, hfv⟩ := Submodule.Quotient.mk_surjective _ (v j)
    have h_mem_hyp_2654 : f ∈ (Q : Set Γ.L) := by
      have h1 := (hball 1 f).1 hf
      rw [map_one] at h1
      exact (Q.valuation_le_one_iff f).1 h1
    rw [← hA.image] at h_mem_hyp_2654
    obtain ⟨a, h_le_hyp_12114, rfl⟩ := h_mem_hyp_2654
    exact ⟨a, h_le_hyp_12114, hf, hfv⟩
  choose α h_norm_le_hyp_12 h_step_hyp_14310 h_step_hyp_8196 using hlift
  refine ⟨α, h_norm_le_hyp_12, fun d y hy h_mem_hyp_1406 => ?_⟩
  have hxA : ∑ j, algebraMap M.O M.K (d j) * (α j).1 + algebraMap M.O M.K π * y ∈ A :=
    A.add_mem (A.sum_mem fun j _ => A.mul_mem (A.algebraMap_mem _) (h_norm_le_hyp_12 j))
      (A.mul_mem (A.algebraMap_mem _) hy)
  obtain ⟨a', h_step_hyp_57328, hxa⟩ := matrix_linear_exists_lem_202 hA ht hxA h_mem_hyp_1406
  have hx1 : (∑ j, ⟨_, Γ.base (d j)⟩ * α j + ⟨_, Γ.base π⟩ * ⟨y, hA.le hy⟩ : Γ.V) =
      t * ⟨a', hA.le h_step_hyp_57328⟩ := by
    apply Γ.V.subtype_injective
    simp only [map_add, map_sum, map_mul, ValuationSubring.subtype_apply]
    exact hxa
  have hx2 := congrArg Γ.ρ hx1
  simp only [map_add, map_sum, map_mul, Γ.const, (residue_eq_zero_iff π).mpr hπ, map_zero,
    zero_mul, add_zero] at hx2
  have h_step_hyp_42694 : Γ.ρ ⟨a', hA.le h_step_hyp_57328⟩ ∈ Q := by
    have : Γ.ρ ⟨a', hA.le h_step_hyp_57328⟩ ∈ (Q : Set Γ.L) := by
      rw [← hA.image]
      exact ⟨_, h_step_hyp_57328, rfl⟩
    exact this
  have hmem : ∑ j, residue M.O (d j) • Γ.ρ (α j) ∈ core_arithmetic_mem_lem_4 M.PolynomialRingsStruct14 Q (Γ.ρ t) := by
    rw [hball]
    simp only [Algebra.smul_def]
    rw [hx2, map_mul]
    exact mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 h_step_hyp_42694)
  have witt_subspace_eq_zero_lem_174 : ∑ j, residue M.O (d j) • v j = 0 := by
    have h1 : ∑ j, residue M.O (d j) • v j = (((core_arithmetic_mem_lem_4 M.PolynomialRingsStruct14 Q (Γ.ρ t)).submoduleOf
        (core_arithmetic_mem_lem_4 M.PolynomialRingsStruct14 Q 1)).mkQ (∑ j, residue M.O (d j) • (⟨Γ.ρ (α j), h_step_hyp_14310 j⟩ : core_arithmetic_mem_lem_4 M.PolynomialRingsStruct14 Q 1))) := by
      simp only [map_sum, map_smul, Submodule.mkQ_apply, h_step_hyp_8196]
    rw [h1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    show ((∑ j, residue M.O (d j) • (⟨Γ.ρ (α j), h_step_hyp_14310 j⟩ : core_arithmetic_mem_lem_4 M.PolynomialRingsStruct14 Q 1) : core_arithmetic_mem_lem_4 M.PolynomialRingsStruct14 Q 1) : Γ.L)
      ∈ core_arithmetic_mem_lem_4 M.PolynomialRingsStruct14 Q (Γ.ρ t)
    rw [Submodule.coe_sum]
    exact hmem
  intro j
  exact (residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp core_arithmetic_eq_lem_15176 _ witt_subspace_eq_zero_lem_174 j)

end MatrixLinearNs2626

theorem MatrixLinearNs2626 : IsMatrixLinearEqPred700 := by
  intro h_step_hyp_9082 h_step_hyp_3012 hPl h_step_hyp_20206 _ h_step_hyp_40702 M ι _ Γ Q A ψ hA hinj hψ t ht
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have h_mem_hyp_1878 : π ∈ IsLocalRing.maximalIdeal M.O := (IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit
  have nat_deg_lt_fld_2 : π ≠ 0 := hπ.ne_zero
  have h_step_hyp_30932 : algebraMap M.O M.K π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr nat_deg_lt_fld_2)
  have hl := fun i => MatrixLinearNs2626.matrix_linear_eq_lem_78 hPl h_step_hyp_20206 (hA i) (t i) (ht i) π h_mem_hyp_1878
  choose α h_norm_le_hyp_12 h_step_hyp_47452 using hl
  have happ : ∀ p : (Σ i, Fin (finrankDef_16 M.PolynomialRingsStruct14 (Q i) ((Γ i).ρ (t i)))), ∃ b ∈ convex_measure_eq_lem_122 M.F ψ⁻¹,
      ∀ k, ∃ a' ∈ A k, IsMvpolyPolyNeZeroPred8 ψ (A k) (b - (if k = p.1 then
        (algebraMap M.O M.K π)⁻¹ * (α p.1 p.2).1 else 0) - a') := by
    intro p
    refine h_step_hyp_40702 M ι Γ Q A ψ hA hinj hψ _ (fun k => ⟨π, nat_deg_lt_fld_2, ?_⟩)
    split_ifs with h
    · subst h
      rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ h_step_hyp_30932, one_mul]
      exact h_norm_le_hyp_12 _ _
    · rw [smul_zero]
      exact (A k).zero_mem
  choose b h_step_hyp_29220 w h_step_hyp_3576 hw using happ
  have h_mem_hyp_4190 : algebraMap M.O M.K π ∈ convex_measure_eq_lem_122 M.F ψ⁻¹ := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (convex_measure_eq_lem_122 M.F ψ⁻¹).algebraMap_mem _
  have h_step_hyp_9060 : ∀ p, algebraMap M.O M.K π * b p ∈ (convex_measure_eq_lem_122 M.F ψ⁻¹).toSubmodule :=
    fun p => (convex_measure_eq_lem_122 M.F ψ⁻¹).mul_mem h_mem_hyp_4190 (h_step_hyp_29220 p)
  have h_inj_hyp_124 := MatrixLinearNs2626.submodule_ne_zero_lem_2 hψ
  have h_eq_hyp_5802 := h_step_hyp_3012 M.F M.K M.function.1 ψ⁻¹ h_inj_hyp_124
  have hrank := h_eq_hyp_5802.2.2.2.2
  rw [MatrixLinearNs2626.artin_galois_eq_lem_688] at hrank
  have hind : LinearIndependent M.F (fun p => (Submodule.Quotient.mk
      (⟨algebraMap M.O M.K π * b p, h_step_hyp_9060 p⟩ : (convex_measure_eq_lem_122 M.F ψ⁻¹).toSubmodule) :
      Quot (convex_measure_eq_lem_122 M.F ψ⁻¹).toSubmodule
        ((convex_measure_eq_lem_122 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹)))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    obtain ⟨c, -, d, hd, ⟨k₀, j₀⟩, hu⟩ := MatrixLinearNs2626.tensorLiouvilleDef_6 (O := M.O) g coeff_ne_zero_of_val_lem
    have hg' : ((∑ p, g p • (⟨algebraMap M.O M.K π * b p, h_step_hyp_9060 p⟩ :
        (convex_measure_eq_lem_122 M.F ψ⁻¹).toSubmodule) : (convex_measure_eq_lem_122 M.F ψ⁻¹).toSubmodule) : M.K) ∈
        (convex_measure_eq_lem_122 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹) := by
      have h1 : Submodule.mkQ (((convex_measure_eq_lem_122 M.F ψ⁻¹).toSubmodule.map
          (LinearMap.mulLeft M.F ψ⁻¹)).submoduleOf
          (convex_measure_eq_lem_122 M.F ψ⁻¹).toSubmodule) (∑ p, g p • (⟨algebraMap M.O M.K π * b p, h_step_hyp_9060 p⟩ :
          (convex_measure_eq_lem_122 M.F ψ⁻¹).toSubmodule)) = 0 := by
        rw [map_sum]
        simpa only [map_smul, Submodule.mkQ_apply] using hg
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      exact h1
    rw [Submodule.coe_sum] at hg'
    obtain ⟨r, hr, hr'⟩ := Submodule.mem_map.mp hg'
    rw [LinearMap.mulLeft_apply] at hr'
    have hy : ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p) =
        ψ⁻¹ * (algebraMap M.F M.K c * r) := by
      rw [mul_left_comm, hr', Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [IsScalarTower.algebraMap_apply M.O M.F M.K, hd p, Submodule.coe_smul, Algebra.smul_def,
        map_mul, mul_assoc]
    have h_step_hyp_41694 : algebraMap M.F M.K c * r ∈ convex_measure_eq_lem_122 M.F ψ⁻¹ :=
      (convex_measure_eq_lem_122 M.F ψ⁻¹).mul_mem ((convex_measure_eq_lem_122 M.F ψ⁻¹).algebraMap_mem c) hr
    have hvy := MatrixLinearNs2626.matrix_linear_prop_lem_534 h_step_hyp_3012 hψ (A k₀) h_step_hyp_41694
    rw [← hy] at hvy
    have h_sum_hyp_8 : IsMvpolyPolyNeZeroPred8 ψ (A k₀) (∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p
        - (if k₀ = p.1 then (α p.1 p.2).1 else 0) - algebraMap M.O M.K π * w p k₀)) := by
      refine (MatrixLinearNs2626.polynomial_rings_eq_lem_76 ψ (A k₀)).sum_mem fun p _ => ?_
      refine MatrixLinearNs2626.polynomial_rings_prop_of_mvpoly_poly_lem_770 ((A k₀).algebraMap_mem _) ?_
      have h1 := MatrixLinearNs2626.polynomial_rings_prop_of_mvpoly_poly_lem_770 ((A k₀).algebraMap_mem π) (hw p k₀)
      have he : algebraMap M.O M.K π * b p - (if k₀ = p.1 then (α p.1 p.2).1 else 0) -
          algebraMap M.O M.K π * w p k₀ = algebraMap M.O M.K π * (b p - (if k₀ = p.1 then
          (algebraMap M.O M.K π)⁻¹ * (α p.1 p.2).1 else 0) - w p k₀) := by
        split_ifs
        · rw [mul_sub, mul_sub, ← mul_assoc, mul_inv_cancel₀ h_step_hyp_30932, one_mul]
        · ring
      rw [he]
      exact h1
    have hsplit : ∑ p : (Σ i, Fin (finrankDef_16 M.PolynomialRingsStruct14 (Q i) ((Γ i).ρ (t i)))),
        algebraMap M.O M.K (d p) * (if k₀ = p.1 then (α p.1 p.2).1 else 0) =
        ∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single k₀]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hx : IsMvpolyPolyNeZeroPred8 ψ (A k₀) (∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 +
        algebraMap M.O M.K π * ∑ p, algebraMap M.O M.K (d p) * w p k₀) := by
      have h1 : IsMvpolyPolyNeZeroPred8 ψ (A k₀) (_ - _) := (MatrixLinearNs2626.polynomial_rings_eq_lem_76 ψ (A k₀)).sub_mem hvy h_sum_hyp_8
      have he : ∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 +
          algebraMap M.O M.K π * ∑ p, algebraMap M.O M.K (d p) * w p k₀ =
          ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p) -
          ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p
            - (if k₀ = p.1 then (α p.1 p.2).1 else 0) - algebraMap M.O M.K π * w p k₀) := by
        rw [← hsplit, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      rw [he]
      exact h1
    have hyA : ∑ p, algebraMap M.O M.K (d p) * w p k₀ ∈ A k₀ :=
      (A k₀).sum_mem fun p _ => (A k₀).mul_mem ((A k₀).algebraMap_mem _) (h_step_hyp_3576 p k₀)
    have hmax := h_step_hyp_47452 k₀ (fun j => d ⟨k₀, j⟩) _ hyA hx j₀
    exact ((IsLocalRing.mem_maximalIdeal _).mp hmax) hu
  have hfd : FiniteDimensional (IntermediateField.adjoin M.F {ψ}) M.K :=
    (h_step_hyp_9082 M.F M.K M.function.1).1 ψ hψ
  have hpos : 0 < Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := Module.finrank_pos
  have : Module.Finite M.F (Quot (convex_measure_eq_lem_122 M.F ψ⁻¹).toSubmodule
      ((convex_measure_eq_lem_122 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹))) :=
    Module.finite_of_finrank_pos (hrank ▸ hpos)
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sigma, hrank] at hcard
  simpa only [Fintype.card_fin] using hcard

end Arithmetic2.SmoothCurve
