module
public import Proofs.MatrixLinear.DualMatrixLinearEqPart2
public import Proofs.MatrixLinear.DualCoreArithmetic2934
public import Proofs.MatrixLinear.DualMatrixLinearExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace MatrixLinearNs2070
open Polynomial IntermediateField
open scoped NNReal

theorem artin_galois_exists_of_coeff_lem_2 {E F : Type} [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0) (R : Subring F)
    (hE : ∀ e : E, v (algebraMap E F e) ≤ 1 → ∃ α ∈ R, ∃ β ∈ R, v β = 1 ∧ algebraMap E F e * β = α)
    {z : F} (hz : z ∈ R) {x : F} {a b : E[X]} (ha : ∀ i, v (algebraMap E F (a.coeff i)) ≤ 1)
    (hb : ∀ i, v (algebraMap E F (b.coeff i)) ≤ 1) (hbz : v (aeval z b) = 1) (hx : x * aeval z b = aeval z a) :
    ∃ α ∈ R, ∃ β ∈ R, v β = 1 ∧ x * β = α := by
  classical
  choose α hα β hβ h_ne_zero_hyp_1262 hαβ using hE
  obtain ⟨N, h_step_hyp_62530, h_le_hyp_4398⟩ : ∃ N, a.natDegree < N ∧ b.natDegree < N :=
    ⟨max a.natDegree b.natDegree + 1, by omega, by omega⟩
  have h_step_hyp_40776 : ∀ (p : E[X]) (hp : ∀ i, v (algebraMap E F (p.coeff i)) ≤ 1), ∀ i ∈ Finset.range N,
      algebraMap E F (p.coeff i) * ∏ j ∈ Finset.range N, β (p.coeff j) (hp j) ∈ R := by
    intro p hp i hi
    rw [← Finset.mul_prod_erase _ _ hi, ← mul_assoc, hαβ]
    exact R.mul_mem (hα _ _) (R.prod_mem fun j _ => hβ _ _)
  have hsum : ∀ (p : E[X]) (hp : ∀ i, v (algebraMap E F (p.coeff i)) ≤ 1), p.natDegree < N →
      aeval z p * ∏ j ∈ Finset.range N, β (p.coeff j) (hp j) ∈ R := by
    intro p hp h_dvd_hyp_62
    rw [aeval_eq_sum_range' h_dvd_hyp_62, Finset.sum_mul]
    refine R.sum_mem fun i hi => ?_
    rw [Algebra.smul_def, mul_right_comm]
    exact R.mul_mem (h_step_hyp_40776 p hp i hi) (R.pow_mem hz _)
  have hv1 : ∀ (p : E[X]) (hp : ∀ i, v (algebraMap E F (p.coeff i)) ≤ 1),
      v (∏ j ∈ Finset.range N, β (p.coeff j) (hp j)) = 1 := by
    intro p hp
    rw [map_prod]
    exact Finset.prod_eq_one fun j _ => h_ne_zero_hyp_1262 _ _
  refine ⟨aeval z a * (∏ j ∈ Finset.range N, β (a.coeff j) (ha j)) * ∏ j ∈ Finset.range N, β (b.coeff j) (hb j),
    R.mul_mem (hsum a ha h_step_hyp_62530) (R.prod_mem fun j _ => hβ _ _),
    aeval z b * (∏ j ∈ Finset.range N, β (b.coeff j) (hb j)) * ∏ j ∈ Finset.range N, β (a.coeff j) (ha j),
    R.mul_mem (hsum b hb h_le_hyp_4398) (R.prod_mem fun j _ => hβ _ _), ?_, ?_⟩
  · rw [map_mul, map_mul, hbz, hv1 a ha, hv1 b hb]
    simp
  · rw [show ∀ c d : F, x * (aeval z b * c * d) = x * aeval z b * d * c from fun c d => by ring, hx]

theorem artin_galois_le_of_coeff_lem_10 {K L : Type} [Field K] [Field L] [Algebra K L] (v : Valuation L ℝ≥0) {p : K[X]}
    (hp : p.Monic) (hc : ∀ i, v (algebraMap K L (p.coeff i)) ≤ 1) {y : L} (hy : aeval y p = 0) : v y ≤ 1 := by
  by_contra h
  push_neg at h
  have hy0 : (0 : ℝ≥0) < v y := lt_trans zero_lt_one h
  rw [hp.as_sum] at hy
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at hy
  have heq := eq_neg_of_add_eq_zero_left hy
  have hlt : v (∑ i ∈ Finset.range p.natDegree, algebraMap K L (p.coeff i) * y ^ i) < v y ^ p.natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ hy0.ne')
    intro i hi
    rw [map_mul, map_pow]
    calc v (algebraMap K L (p.coeff i)) * v y ^ i ≤ 1 * v y ^ i := mul_le_mul_of_nonneg_right (hc i) zero_le
      _ = v y ^ i := one_mul _
      _ < v y ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have h2 := congrArg v heq
  rw [map_pow, Valuation.map_neg] at h2
  rw [← h2] at hlt
  exact lt_irrefl _ hlt

theorem schemes_curves_mem_lem_314 (hS : IsArtinGaloisEqPred1130) (hT : MatrixLinearNs928) (h_step_hyp_35400 : MatrixLinearNs1802) : IsCoreArithmeticEqPred710 := by
  classical
  intro h_measurable_hyp_14 hGE h_eq_hyp_2758 h_step_hyp_12922 F₁ F₂ F _ _ _ _ _ _ i₁ i₂ s v₁ v₂ g T hP h₁ h₂
  obtain ⟨y, hy⟩ := h₂.etale
  set K₀ : IntermediateField ArtinGaloisStruct462 F₂ := adjoin ArtinGaloisStruct462 (Set.range T) with hK₀
  set E : IntermediateField ArtinGaloisStruct462 F := adjoin ArtinGaloisStruct462 (Set.range i₁ ∪ i₂ '' (K₀ : Set F₂)) with hE
  have h_mem_hyp_1636 : ∀ a, i₁ a ∈ E := fun a => subset_adjoin _ _ (Or.inl ⟨a, rfl⟩)
  have h_step_hyp_6048 : ∀ k : K₀, i₂ k ∈ E := fun k => subset_adjoin _ _ (Or.inr ⟨k, k.2, rfl⟩)
  let j₁ : F₁ →+* E := (i₁ : F₁ →+* F).codRestrict E h_mem_hyp_1636
  letI : Algebra F₁ E := j₁.toAlgebra
  haveI : IsScalarTower ArtinGaloisStruct462 F₁ E := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    change algebraMap ArtinGaloisStruct462 F c = i₁ (algebraMap ArtinGaloisStruct462 F₁ c)
    exact (i₁.commutes c).symm)
  let b : K₀ →+* E := ((i₂ : F₂ →+* F).comp (algebraMap K₀ F₂)).codRestrict E h_step_hyp_6048
  have val_fld_2864 : ∀ i, T i ∈ K₀ := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  let T' : Fin g → E := fun i => b ⟨T i, val_fld_2864 i⟩
  have matrix_linear_eq_lem_5150 : ∀ P : MvPolynomial (Fin g) F₁, algebraMap E F (MvPolynomial.aeval T' P) =
      ∑ d ∈ P.support, i₁ (P.coeff d) * i₂ (∏ i ∈ d.support, T i ^ d i) := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    simp only [map_sum, map_mul, map_prod, map_pow]
    rfl
  have hP' := hS _ _ _ _ _ _ _ _ hP
  have h_lin_indep_hyp_130 : LinearIndependent ArtinGaloisStruct462 (fun d : Fin g →₀ ℕ => ∏ i ∈ d.support, T i ^ d i) := by
    have := (MvPolynomial.basisMonomials (Fin g) ArtinGaloisStruct462).linearIndependent.map' (MvPolynomial.aeval T).toLinearMap
      (LinearMap.ker_eq_bot.2 h₂.frame.basis.1)
    convert this using 1
    funext d
    simp [MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial, Finsupp.prod]
  have hind : AlgebraicIndependent F₁ T' := by
    rw [algebraicIndependent_iff]
    intro P hP0
    let e := P.support.equivFin
    have matrixLinearDef_1242 := h_lin_indep_hyp_130.comp _ (Subtype.val_injective.comp e.symm.injective)
    rw [Fintype.linearIndependent_iff] at matrixLinearDef_1242
    have h_step_hyp_622 : ∀ c : Fin P.support.card → ArtinGaloisStruct462, ∑ j, algebraMap ArtinGaloisStruct462 F₂ (c j) *
        (∏ i ∈ (e.symm j : Fin g →₀ ℕ).support, T i ^ (e.symm j : Fin g →₀ ℕ) i) = 0 → ∀ j, c j = 0 :=
      fun c hc => matrixLinearDef_1242 c (by simpa [Algebra.smul_def] using hc)
    have hl := hP'.2.1 _ (fun j => ∏ i ∈ (e.symm j : Fin g →₀ ℕ).support, T i ^ (e.symm j : Fin g →₀ ℕ) i)
      (by
        letI : Algebra ArtinGaloisStruct462 F₂ := (algebraMap ArtinGaloisStruct462 F₂).toAlgebra
        exact Fintype.linearIndependent_iff.2 fun c hc => h_step_hyp_622 c (by
          simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hc))
    have h3 : ∑ j, i₁ (P.coeff (e.symm j)) *
        i₂ (∏ i ∈ (e.symm j : Fin g →₀ ℕ).support, T i ^ (e.symm j : Fin g →₀ ℕ) i) = 0 := by
      rw [e.symm.sum_comp (fun d : P.support =>
          i₁ (P.coeff d) * i₂ (∏ i ∈ (d : Fin g →₀ ℕ).support, T i ^ (d : Fin g →₀ ℕ) i)),
        Finset.sum_coe_sort P.support (fun d => i₁ (P.coeff d) * i₂ (∏ i ∈ d.support, T i ^ d i)), ← matrix_linear_eq_lem_5150, hP0,
        map_zero]
    letI : Algebra F₁ F := (i₁ : F₁ →+* F).toAlgebra
    have hz := Fintype.linearIndependent_iff.1 hl (fun j => P.coeff (e.symm j))
      (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h3)
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [MvPolynomial.coeff_zero]
    by_contra hd
    have h4 := hz (e ⟨d, MvPolynomial.mem_support_iff.2 hd⟩)
    simp only [Equiv.symm_apply_apply] at h4
    exact hd h4
  have htop : adjoin F₁ (Set.range T') = ⊤ := by
    let Q : IntermediateField ArtinGaloisStruct462 F := ((adjoin F₁ (Set.range T')).restrictScalars ArtinGaloisStruct462).map E.val
    have h_step_hyp_5246 : ∀ i, i₂ (T i) ∈ Q := fun i => (IntermediateField.mem_map _).2
      ⟨T' i, (IntermediateField.mem_restrictScalars ArtinGaloisStruct462).2 (subset_adjoin F₁ _ ⟨i, rfl⟩), rfl⟩
    have h_le_hyp_9034 : K₀.map i₂ ≤ Q := by
      rw [hK₀, IntermediateField.adjoin_map]
      exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact h_step_hyp_5246 i)
    have h_le_hyp_1350 : E ≤ Q := IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (by
        rintro _ ⟨a, rfl⟩
        exact (IntermediateField.mem_map _).2 ⟨algebraMap F₁ E a,
          (IntermediateField.mem_restrictScalars ArtinGaloisStruct462).2 ((adjoin F₁ (Set.range T')).algebraMap_mem a), rfl⟩)
      (by rintro _ ⟨k, hk, rfl⟩; exact h_le_hyp_9034 ⟨k, hk, rfl⟩))
    refine eq_top_iff.2 fun e _ => ?_
    obtain ⟨m, hm, h_step_hyp_3144⟩ := (IntermediateField.mem_map _).1 (h_le_hyp_1350 e.2)
    have h_step_hyp_27964 : m = e := Subtype.ext h_step_hyp_3144
    rw [← h_step_hyp_27964]
    exact (IntermediateField.mem_restrictScalars ArtinGaloisStruct462).1 hm
  obtain ⟨w, hw⟩ := hGE F₁ E g T' v₁ hind htop
  obtain ⟨hwP, h_mem_hyp_2902⟩ := h_eq_hyp_2758 F₁ E g T' s v₁ w h₁ htop hw
  have h_step_hyp_1304 : ∀ P : MvPolynomial (Fin g) ArtinGaloisStruct462,
      E.val (MvPolynomial.aeval T' P) = i₂ (MvPolynomial.aeval T P) := by
    intro P
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
    rfl
  have h_step_hyp_22678 : ∀ P : MvPolynomial (Fin g) ArtinGaloisStruct462, v₂ (MvPolynomial.aeval T P) = w (MvPolynomial.aeval T' P) := by
    intro P
    rw [h₂.matrix_linear_dvd_of_ideal_prime_lem P, ← MvPolynomial.aeval_map_algebraMap F₁, hw,
      MvPolynomial.support_map_of_injective _ (algebraMap ArtinGaloisStruct462 F₁).injective]
    refine Finset.sup_congr rfl fun d _ => ?_
    rw [MvPolynomial.coeff_map, h₁.const]
  have h_step_hyp_48690 : ∀ k : K₀, v₂ (algebraMap K₀ F₂ k) = w (b k) := by
    intro k
    obtain ⟨r, hr, q, hq, hk⟩ := IntermediateField.mem_adjoin_iff_div.1 k.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hq
    have h_le_hyp_8214 : ∀ P : MvPolynomial (Fin g) ArtinGaloisStruct462, ∀ h : MvPolynomial.aeval T P ∈ K₀,
        b ⟨_, h⟩ = MvPolynomial.aeval T' P := fun P h => Subtype.ext (h_step_hyp_1304 P).symm
    have h_step_hyp_8946 : ∀ P : MvPolynomial (Fin g) ArtinGaloisStruct462, MvPolynomial.aeval T P ∈ K₀ := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin ArtinGaloisStruct462 _ (by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
    have hk' : k = ⟨_, h_step_hyp_8946 P⟩ / ⟨_, h_step_hyp_8946 Q⟩ := Subtype.ext (by rw [hk]; rfl)
    rw [hk']
    simp only [map_div₀, h_le_hyp_8214]
    exact congrArg₂ (· / ·) (h_step_hyp_22678 P) (h_step_hyp_22678 Q)
  letI : Algebra K₀ E := b.toAlgebra
  have hb : ∀ k, algebraMap E F (b k) = i₂ k := fun k => rfl
  have hb' : ∀ k, ((b k : E) : F) = i₂ k := fun k => rfl
  have hcomp : IsCompositum (algebraMap K₀ F₂) (algebraMap K₀ E) (i₂ : F₂ →+* F) (algebraMap E F) := by
    refine ⟨RingHom.ext fun k => rfl, fun n x hx => ?_, ?_⟩
    · letI := (i₂ : F₂ →+* F).toAlgebra
      rw [Fintype.linearIndependent_iff] at hx ⊢
      have key := hT ArtinGaloisStruct462 F₁ F₂ F i₁ i₂ K₀ hP n (fun j => algebraMap E F (x j)) (fun j => (x j).2)
        (fun c hc => funext fun j => hx c ((algebraMap E F).injective (by
          rw [map_sum, map_zero]
          simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hb, hb'] using hc)) j)
      intro f hf
      exact congrFun (key f (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hf))
    · rw [eq_top_iff, ← hP.2.2]
      exact Subfield.closure_mono (Set.union_subset_union_right _ (by rintro _ ⟨a, rfl⟩; exact ⟨j₁ a, rfl⟩))
  have halg : Algebra.IsAlgebraic K₀ F₂ := by
    haveI := h₂.frame.basis.2
    infer_instance
  obtain ⟨v, hv₂, h_le_hyp_5604⟩ := h_measurable_hyp_14 K₀ F₂ E F (algebraMap K₀ F₂) (algebraMap K₀ E) i₂ (algebraMap E F) v₂ w hcomp
    ⟨fun x => by obtain ⟨p, hp, h⟩ := halg.isAlgebraic x; exact ⟨p, hp, h⟩⟩ h_step_hyp_48690
  have hcomap : v.comap (algebraMap E F) = w := Valuation.ext fun x => h_le_hyp_5604 x
  have hv₁ : ∀ x, v (i₁ x) = v₁ x := by
    intro x
    have h := hw (MvPolynomial.C x)
    rw [MvPolynomial.aeval_C] at h
    have : (i₁ x : F) = algebraMap E F (algebraMap F₁ E x) := rfl
    rw [this, h_le_hyp_5604, h]
    by_cases hx : x = 0
    · simp [hx]
    · rw [show MvPolynomial.C x = MvPolynomial.monomial 0 x from rfl, MvPolynomial.support_monomial, if_neg hx]
      simp
  have h_submodule_mem_hyp_62 : ConvexMeasureNs2102 E v (i₂ y) := h_step_hyp_35400 K₀ F₂ E F i₂ v₂ v y hcomp hv₂ hy
  obtain ⟨mvpolyPolyMatrixDef_154, h_ideal_eq_hyp_44⟩ := h_step_hyp_12922 E F s v (i₂ y) (by rw [hcomap]; exact hwP) h_submodule_mem_hyp_62
  refine ⟨v, mvpolyPolyMatrixDef_154, hv₁, hv₂, fun x hx => ?_⟩
  let R : Subring F := Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1})
  have hR₂ : ∀ a, v₂ a ≤ 1 → i₂ a ∈ R := fun a ha => Subring.subset_closure (Or.inr ⟨a, ha, rfl⟩)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ P : MvPolynomial (Fin g) F₁, (∀ d, v₁ (P.coeff d) ≤ 1) →
      algebraMap E F (MvPolynomial.aeval T' P) ∈ R := by
    intro P hP
    rw [matrix_linear_eq_lem_5150]
    refine R.sum_mem fun d _ => R.mul_mem (Subring.subset_closure (Or.inl ⟨P.coeff d, hP d, rfl⟩)) ?_
    simp only [map_prod, map_pow]
    exact R.prod_mem fun i _ => R.pow_mem (hR₂ _ (h₂.frame.mem i)) _
  have hyv : v₂ y ≤ 1 := artin_galois_le_of_coeff_lem_10 v₂ (minpoly.monic hy.1) hy.2.2.1 (minpoly.aeval _ _)
  obtain ⟨a, b', hab, hb1, hxb⟩ := h_ideal_eq_hyp_44 x hx
  obtain ⟨α, hα, β, hβ, h_ne_zero_hyp_1262, h_step_hyp_21112⟩ := artin_galois_exists_of_coeff_lem_2 v R (fun e he => by
      obtain ⟨A, B, hAB, hwB, heq⟩ := h_mem_hyp_2902 e (by rw [← h_le_hyp_5604]; exact he)
      exact ⟨_, matrix_linear_eq_of_mvpoly_poly_lem_444 A fun d => (hAB d).1, _, matrix_linear_eq_of_mvpoly_poly_lem_444 B fun d => (hAB d).2, by rw [h_le_hyp_5604]; exact hwB,
        by rw [← map_mul, heq]⟩)
    (hR₂ y hyv) (fun i => (hab i).1) (fun i => (hab i).2) hb1 hxb
  exact ⟨α, hα, β, hβ, h_ne_zero_hyp_1262, h_step_hyp_21112⟩

end MatrixLinearNs2070

public theorem artin_galois_eq_lem_7712 : IsCoreArithmeticEqPred710 := 
  MatrixLinearNs2070.schemes_curves_mem_lem_314 MatrixLinearNs2070.matrix_linear_eq_lem_13442 MatrixLinearNs2070.matrix_linear_eq_lem_2880 MatrixLinearNs2070.matrix_linear_eq_lem_5656

end Arithmetic2.AbelianHeights.Dual
