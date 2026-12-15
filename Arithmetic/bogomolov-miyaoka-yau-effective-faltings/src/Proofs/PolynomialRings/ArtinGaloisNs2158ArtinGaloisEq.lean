module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.CoreArithmetic.LogCotangentInjInjStruct

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2158
open MvPolynomial PolynomialRingsNs1216

variable (S : MatrixLinearNs708) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω] [IsScalarTower S.E C Ω]
  [IsScalarTower S.k C Ω] {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem artin_galois_eq_of_inj_lem_28 {K M : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] {A : Type} [CommRing A] [Algebra S.E A]
    (i : A →ₐ[S.E] K) (hi : Function.Injective i) (φ : A →ₐ[S.E] M) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)}
    (ho : S.ω.IsAbelianHeightsEqZeroPred8 o fun l => i (x l)) : ∃ p : S.G.CoreArithmeticNs62 M, p.ConvexMeasureNs74 fun l => φ (x l) := by
  refine CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous (fun j => ?_) ⟨o, ho.1, ?_⟩
  · have h1 : aeval (fun l => i (x l)) (map (algebraMap S.k S.E) (S.ρ j)) = 0 := by
      rw [aeval_map_algebraMap]
      exact ho.2.2 j
    rw [MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32] at h1
    have h2 : aeval x (map (algebraMap S.k S.E) (S.ρ j)) = 0 := hi (h1.trans (map_zero i).symm)
    have h3 := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 φ x (map (algebraMap S.k S.E) (S.ρ j))
    rwa [h2, map_zero, aeval_map_algebraMap] at h3
  · have hxo : x o = 1 := hi (by rw [map_one]; exact ho.2.1)
    show φ (x o) ≠ 0
    rw [hxo, map_one]
    exact one_ne_zero

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_514 {E Ω M : Type} [Field E] [Field Ω] [Algebra E Ω] [Field M] [Algebra E M]
    [IsAlgClosed M] {n : ℕ} (wittSubspaceDef_1026 k : Fin n → Ω) (x : Fin n → M)
    (φ₀ : (aeval wittSubspaceDef_1026 : MvPolynomial (Fin n) E →ₐ[E] Ω).range →ₐ[E] M)
    (hφ₀ : ∀ l, φ₀ ⟨wittSubspaceDef_1026 l, MvPolynomial.X l, aeval_X wittSubspaceDef_1026 l⟩ = x l)
    (R : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (hR : ∀ l, (R l).eval₂ (aeval wittSubspaceDef_1026).toRingHom (k l) = 0)
    (hlead : ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ χ : (Algebra.adjoin E (Set.range wittSubspaceDef_1026 ∪ Set.range k) →ₐ[E] M),
      ∀ l, χ ⟨wittSubspaceDef_1026 l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩ = x l := by
  classical
  let A := (aeval wittSubspaceDef_1026 : MvPolynomial (Fin n) E →ₐ[E] Ω).range
  have h_step_hyp_53930 : Function.Injective (algebraMap A Ω) := Subtype.val_injective
  let ι : MvPolynomial (Fin n) ℤ →+* A :=
    (aeval wittSubspaceDef_1026 : MvPolynomial (Fin n) E →ₐ[E] Ω).rangeRestrict.toRingHom.comp (MvPolynomial.map (algebraMap ℤ E))
  have h_step_hyp_35778 : ∀ l, ι (MvPolynomial.X l) = ⟨wittSubspaceDef_1026 l, MvPolynomial.X l, aeval_X wittSubspaceDef_1026 l⟩ := fun l =>
    Subtype.ext (by simp [ι])
  have h_mvpoly_poly_eq_hyp_32 : (algebraMap A Ω).comp ι = (aeval wittSubspaceDef_1026 : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · exact RingHom.congr_fun (RingHom.ext_int (((algebraMap A Ω).comp ι).comp MvPolynomial.C)
        ((aeval wittSubspaceDef_1026 : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).toRingHom.comp MvPolynomial.C)) c
    · show ((ι (MvPolynomial.X l) : A) : Ω) = aeval wittSubspaceDef_1026 (MvPolynomial.X l)
      rw [h_step_hyp_35778, aeval_X]
  have h_step_hyp_62016 : φ₀.toRingHom.comp ι = (aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] M).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((φ₀.toRingHom.comp ι).comp MvPolynomial.C)
        ((aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] M).toRingHom.comp MvPolynomial.C)) c
    · show φ₀ (ι (MvPolynomial.X l)) = aeval x (MvPolynomial.X l)
      rw [h_step_hyp_35778, hφ₀, aeval_X]
  have h_step_hyp_11298 : ∀ l, φ₀ (ι (R l).leadingCoeff) ≠ 0 := fun l => by
    have := RingHom.congr_fun h_step_hyp_62016 (R l).leadingCoeff
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this]
    exact hlead l
  set f : A := ∏ l, ι (R l).leadingCoeff with h_step_hyp_24744
  have h_ne_zero_hyp_570 : φ₀ f ≠ 0 := by
    rw [h_step_hyp_24744, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => h_step_hyp_11298 l
  have hf : f ≠ 0 := fun h => h_ne_zero_hyp_570 (by rw [h, map_zero])
  have hint : ∀ l, IsIntegral A (f • k l) := by
    intro l
    have coeff_ne_zero_of_val_lem : ι (R l).leadingCoeff ≠ 0 := fun h => h_step_hyp_11298 l (by rw [h, map_zero])
    have hp : Polynomial.aeval (k l) ((R l).map ι) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, h_mvpoly_poly_eq_hyp_32]
      exact hR l
    have h1 := isIntegral_leadingCoeff_smul _ _ hp
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ι coeff_ne_zero_of_val_lem] at h1
    rw [h_step_hyp_24744, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm, mul_smul]
    exact h1.smul _
  let T := Algebra.adjoin E (Set.range wittSubspaceDef_1026 ∪ Set.range k)
  have h_le_hyp_1160 : A ≤ T := by
    show (aeval wittSubspaceDef_1026 : MvPolynomial (Fin n) E →ₐ[E] Ω).range ≤ T
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact Algebra.adjoin_mono Set.subset_union_left
  letI : Algebra A T := (Subalgebra.inclusion h_le_hyp_1160).toRingHom.toAlgebra
  haveI : IsScalarTower E A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let χ : T →ₐ[A] Ω := { T.val.toRingHom with commutes' := fun _ => rfl }
  have hχ : ∀ y : T, ∃ m : ℕ, IsIntegral A (f ^ m • χ y) := by
    rintro ⟨y, hy⟩
    show ∃ m : ℕ, IsIntegral A (f ^ m • y)
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨0, by
          rw [pow_zero, one_smul]
          exact isIntegral_algebraMap (x := (⟨wittSubspaceDef_1026 l, MvPolynomial.X l, aeval_X wittSubspaceDef_1026 l⟩ : A))⟩
      · exact ⟨1, by rw [pow_one]; exact hint l⟩
    | algebraMap e =>
      exact ⟨0, by rw [pow_zero, one_smul]; exact isIntegral_algebraMap (x := algebraMap E A e)⟩
    | add a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨m + j, ?_⟩
      have e : f ^ (m + j) • (a + b) = f ^ j • (f ^ m • a) + f ^ m • (f ^ j • b) := by
        rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm j m]
      rw [e]
      exact (hm.smul _).add (hj.smul _)
    | mul a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨m + j, ?_⟩
      rw [pow_add, ← smul_mul_smul_comm]
      exact hm.mul hj
  obtain ⟨ψ, hψ, -⟩ := CoreArithmeticNs622.extend_2 (F := Ω) h_step_hyp_53930 χ f hf hχ φ₀.toRingHom h_ne_zero_hyp_570
  have h_step_hyp_58592 : ∀ a : A, ψ (algebraMap A T a) = φ₀ a := fun a => RingHom.congr_fun hψ a
  have hcomm : ∀ e : E, ψ (algebraMap E T e) = algebraMap E M e := fun e => by
    have := h_step_hyp_58592 (algebraMap E A e)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
    exact this
  exact ⟨{ ψ with commutes' := hcomm }, fun l => (h_step_hyp_58592 ⟨wittSubspaceDef_1026 l, MvPolynomial.X l, aeval_X wittSubspaceDef_1026 l⟩).trans (hφ₀ l)⟩

theorem polynomial_rings_prop_of_poly_lem_10 (δ : S.G.CoreArithmeticNs62 L) (tensorLiouvilleDef_130 : S.G.CoreArithmeticNs62 Ω) (h_eq_hyp_7248 : Fin (S.r + 1))
    (wittSubspaceDef_1026 : Fin (S.r + 1) → Ω) (hx : tensorLiouvilleDef_130.ConvexMeasureNs74 wittSubspaceDef_1026) (hxo : wittSubspaceDef_1026 h_eq_hyp_7248 = 1) (hΛ : S.ω.Λ h_eq_hyp_7248 = ∅)
    (hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.CoreArithmeticNs62 M),
      tensorLiouvilleDef_130.Specialises S.E X)
    (κ : S.G.CoreArithmeticNs62 C) (IsNormNormLePred : Fin (S.r + 1) → C) (hκ : κ.ConvexMeasureNs74 IsNormNormLePred) (h_step_hyp_49120 : IsNormNormLePred h_eq_hyp_7248 = 1)
    (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ))
    (hR : ∀ l, (R l).eval₂ (aeval wittSubspaceDef_1026).toRingHom (algebraMap C Ω (IsNormNormLePred l)) = 0)
    (hδ : δ.Specialises S.E (tensorLiouvilleDef_130 - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ))
    (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] [IsAlgClosed M]
    (X : S.G.CoreArithmeticNs62 M) (x : Fin (S.r + 1) → M) (hX : X.ConvexMeasureNs74 x) (h_step_hyp_9638 : x h_eq_hyp_7248 = 1)
    (hlead : ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ (η : S.G.CoreArithmeticNs62 M) (y : Fin (S.r + 1) → M), κ.Specialises S.E η ∧ δ.Specialises S.E (X - η) ∧ η.ConvexMeasureNs74 y ∧
      y h_eq_hyp_7248 = 1 := by
  obtain ⟨φ₀, hφ₀⟩ := MatrixLinearNs2620.mvpoly_poly_eq_lem_324 (E := S.E) wittSubspaceDef_1026 x
    ((CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 hx hX hxo h_step_hyp_9638).1 (hgen M X))
  obtain ⟨χ, h_sum_hyp_358⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_514 wittSubspaceDef_1026 (fun l => algebraMap C Ω (IsNormNormLePred l)) x φ₀ hφ₀ R hR hlead
  let T := Algebra.adjoin S.E (Set.range wittSubspaceDef_1026 ∪ Set.range fun l => algebraMap C Ω (IsNormNormLePred l))
  let sqrtDef_2 : Fin (S.r + 1) → T := fun l => ⟨wittSubspaceDef_1026 l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩
  let matrix_exists_lem_38 : Fin (S.r + 1) → T := fun l => ⟨algebraMap C Ω (IsNormNormLePred l), Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)⟩
  have h_step_hyp_41054 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ).ConvexMeasureNs74 fun l => T.val (matrix_exists_lem_38 l) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hκ
  have h_step_hyp_21952 : S.ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 fun l => T.val (matrix_exists_lem_38 l) :=
    ⟨hΛ, by simp [matrix_exists_lem_38, h_step_hyp_49120], fun i => h_step_hyp_41054.mvpoly_poly_iff_lem_6 S.homogeneous i⟩
  obtain ⟨η, hη⟩ := artin_galois_eq_of_inj_lem_28 S T.val Subtype.val_injective χ h_step_hyp_21952
  have hyo : χ (matrix_exists_lem_38 h_eq_hyp_7248) = 1 := by
    have : matrix_exists_lem_38 h_eq_hyp_7248 = 1 := Subtype.ext (by simp [matrix_exists_lem_38, h_step_hyp_49120])
    rw [this, map_one]
  have hκη : κ.Specialises S.E η := by
    refine (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 hκ hη h_step_hyp_49120 hyo).2 fun q hq => ?_
    have h1 := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (IsScalarTower.toAlgHom S.E C Ω) IsNormNormLePred q
    rw [hq, map_zero] at h1
    have h2 := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 T.val matrix_exists_lem_38 q
    have h3 : aeval matrix_exists_lem_38 q = 0 := Subtype.val_injective (h2.symm.trans h1)
    rw [MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32, h3, map_zero]
  obtain ⟨J, matrix_eq_zero_lem_168, -⟩ := S.convex_measure_eq_of_measurable_lem_46 T.val Subtype.val_injective χ
  have h1 : (tensorLiouvilleDef_130, X) ∈ J := (matrix_eq_zero_lem_168 _ _).2 ⟨sqrtDef_2, hx, by convert hX using 1; exact funext h_sum_hyp_358⟩
  have h2 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ, η) ∈ J := (matrix_eq_zero_lem_168 _ _).2 ⟨matrix_exists_lem_38, h_step_hyp_41054, hη⟩
  have h3 := J.sub_mem h1 h2
  rw [Prod.mk_sub_mk] at h3
  obtain ⟨z, matrix_linear_eq_lem_13028, hz2⟩ := (matrix_eq_zero_lem_168 _ _).1 h3
  exact ⟨η, _, hκη, hδ.trans (CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 T.val Subtype.val_injective χ z matrix_linear_eq_lem_13028 hz2), hη, hyo⟩

end Corollaries.LogCotangent.ArtinGaloisNs2158
