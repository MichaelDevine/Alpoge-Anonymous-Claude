import Proofs.SchemesCurves.AbelianVarietySchemesCurvesNs526
import Proofs.MatrixLinear.MatrixLinearNs962MatrixLe222Part2
import Proofs.MatrixLinear.MatrixLinearNs2430MatrixLinearLePart3
import Proofs.CoreArithmetic.CoreArithmeticNs2522IsomorphicPart2

namespace MatrixLinearNs2430

open RealInnerProductSpace Module

structure MatrixLinearNs2112 {M V : Type} [AddCommGroup M] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ι : M →+ V)
    (d : ℕ) : Prop where
  injective : Function.Injective ι
  integral : ∀ a b, ∃ z : ℤ, ⟪ι a, ι b⟫ = z
  dual : ∀ φ : M →+ ℤ, ∃ χ, ∀ m, ⟪ι m, ι χ⟫ = d * φ m

theorem MatrixLinearNs2112.matrix_linear_eq_lem_202 {M V : Type} [AddCommGroup M] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    {ι : M →+ V} {d : ℕ} (h : MatrixLinearNs2112 ι d) : PolynomialRingsNs68 ι := fun a ha => by
  obtain ⟨z, hz⟩ := h.integral a a
  have h0 : 0 < ‖ι a‖ := norm_pos_iff.2 ((map_ne_zero_iff _ h.injective).2 ha)
  rw [real_inner_self_eq_norm_sq] at hz
  have h1 : 0 < z := Int.cast_pos.1 (hz ▸ pow_pos h0 2)
  rw [← one_le_sq_iff₀ h0.le, hz]
  exact_mod_cast h1

theorem MatrixLinearNs2112.artin_galois_exists_lem_144 {M V : Type} [AddCommGroup M] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : M →+ V} {d t : ℕ} (h : MatrixLinearNs2112 ι d) (d₀ : d ≠ 0)
      (ht : finrank ℝ V ≤ t) :
    ∃ r ≤ t, ∃ x : Fin r → M, MatrixLinearNs1890 ι x (d * matrixLinearDef_866 t) ∧
      ∃ n : ℕ, n ≠ 0 ∧ ∀ m, ∃ c : Fin r → ℤ, n • m = ∑ i, c i • x i := by
  classical
  obtain ⟨κ, b, -, hs, hi⟩ :=
    exists_linearIndependent' ℝ fun b : {b // ‖ι b‖ ≤ (d * matrixLinearDef_866 t : ℕ)} => ι b
  have := hi.finite
  have := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  have basis : MatrixLinearNs1890 ι (fun k => (b (e k)).1) (d * matrixLinearDef_866 t) := by
    refine ⟨hi.comp e e.injective, fun m => ?_, fun k => (b _).2⟩
    obtain ⟨n, n₀, hn⟩ := norm_abs_ne_zero_of_finrank_lem ht h.matrix_linear_eq_lem_202 d₀ h.dual m
    rw [show Set.range (fun k => ι (b (e k))) = _ from e.surjective.range_comp fun k => ι (b k)]
    have key : ι (n • m) ∈ Submodule.span ℝ (Set.range fun k => ι (b k)) :=
      (AddSubgroup.closure_le ((Submodule.span ℝ (Set.range fun k =>
        ι (b k))).toAddSubgroup.comap ι)).2
        (fun c hc => hs.ge (Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩)) hn
    rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 n₀)] at key
  obtain ⟨c, hc, -⟩ := basis.matrix_linear_exists_lem_1376 h.matrix_linear_eq_lem_202 le_rfl
  exact ⟨_, hi.fintype_card_le_finrank.trans ht, _, basis, _, Nat.factorial_ne_zero _, fun m =>
    ⟨_, hc m⟩⟩

section CoreArithmeticNs920
open Matrix MatrixLinearNs962

variable {M V κ σ : Type} [AddCommGroup M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype κ] [DecidableEq κ]
  (b : Basis κ ℤ M) {ι : M →+ V} {d t T : ℕ}

omit [DecidableEq κ] in
private theorem matrix_linear_eq_lem_10520 (v : κ → V) (x y : κ → ℝ) :
    x ⬝ᵥ gram ℝ v *ᵥ y = ⟪Fintype.linearCombination ℝ v x, Fintype.linearCombination ℝ v y⟫ := by
  simp only [Fintype.linearCombination_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right,
    dotProduct, mulVec, gram_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq κ] in
private theorem norm_eq_lem_144 (v : κ → V) (x : κ → ℝ) :
    value_2 (gram ℝ v) x = ‖Fintype.linearCombination ℝ v x‖ ^ 2 := by
  rw [value_2, matrix_linear_eq_lem_10520, real_inner_self_eq_norm_sq]

omit [DecidableEq κ] in
private theorem matrix_linear_eq_lem_74 (ι : M →+ V) (m : M) :
    Fintype.linearCombination ℝ (fun k => ι (b k)) ((↑) ∘ b.equivFun m) = ι m := by
  conv_rhs => rw [← b.sum_equivFun m]
  simp only [Fintype.linearCombination_apply, Function.comp_apply, map_sum, map_zsmul,
    Int.cast_smul_eq_zsmul]

private theorem MatrixLinearNs2112.nat_deg_eq_of_lin_indep_deriv_lem (h : MatrixLinearNs2112 ι d) :
    LinearIndependent ℝ fun k => ι (b k) := by
  choose g hg using h.integral
  have cast : gram ℝ (fun k => ι (b k)) = (of fun i j => g (b i) (b j)).map (↑) :=
    Matrix.ext fun i j => hg _ _
  refine det_gram_ne_zero_iff_linearIndependent.1 ?_
  rw [cast, ← Int.cast_det, Int.cast_ne_zero]
  intro e
  obtain ⟨z, z₀, hz⟩ := exists_mulVec_eq_zero_iff.2 e
  obtain ⟨m, rfl⟩ := b.equivFun.surjective z
  have h1 := norm_eq_lem_144 (fun k => ι (b k)) ((↑) ∘ b.equivFun m)
  have h2 : (of fun i j => g (b i) (b j)).map (↑) *ᵥ ((↑) ∘ b.equivFun m : κ → ℝ) = 0 := by
    ext i
    exact ((Int.castRingHom ℝ).map_mulVec _ _ i).symm.trans (by rw [hz]; simp)
  rw [matrix_linear_eq_lem_74, value_2, cast, h2, dotProduct_zero] at h1
  have := h.matrix_linear_eq_lem_202 m fun m₀ => z₀ (by simp [m₀])
  nlinarith

private theorem matrix_eq_lem_406 {A : M →+ M} {B : V →ₗ[ℝ] V} (hA : ∀ m,
    ι (A m) = B (ι m)) (x : κ → ℝ) :
    Fintype.linearCombination ℝ (fun k => ι (b k)) ((LinearMap.toMatrix b b A.toIntLinearMap).map
      (↑) *ᵥ x) =
      B (Fintype.linearCombination ℝ (fun k => ι (b k)) x) := by
  rw [mulVec_eq_sum, map_sum, Fintype.linearCombination_apply ℝ _ x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [op_smul_eq_smul, map_smul, map_smul, ← hA, ← matrix_linear_eq_lem_74 b ι (A (b j))]
  congr 2
  ext i
  simp [LinearMap.toMatrix_apply]

private theorem MatrixLinearNs2112.matrix_eq_of_norm_lem (h : MatrixLinearNs2112 ι d) {A : σ →
    M →+ M} {B : σ → V →ₗ[ℝ] V}
    {adj : σ → σ} (hA : ∀ a m, ι (A a m) = B a (ι m)) (adjoint : ∀ a u v, ⟪B a u, v⟫ = ⟪u,
      B (adj a) v⟫)
    (bound : ∀ a v, ‖B a v‖ ≤ T * ‖v‖) :
    MatrixLinearNs106 (fun a => LinearMap.toMatrix b b (A a).toIntLinearMap) adj T (gram ℝ fun k =>
      ι (b k)) where
  posDef := posDef_gram_iff_linearIndependent.2 (h.nat_deg_eq_of_lin_indep_deriv_lem b)
  separated z z₀ := by
    obtain ⟨m, rfl⟩ := b.equivFun.surjective z
    rw [norm_eq_lem_144, matrix_linear_eq_lem_74]
    exact one_le_pow₀ (h.matrix_linear_eq_lem_202 m fun m₀ => z₀ (by simp [m₀]))
  adjoint a := by
    refine ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    rw [dotProduct_comm, dotProduct_comm _ x, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose,
      matrix_linear_eq_lem_10520, matrix_linear_eq_lem_10520, matrix_eq_lem_406 b (hA _),
        matrix_eq_lem_406 b (hA _), adjoint]
  bounded a x := by
    rw [norm_eq_lem_144, norm_eq_lem_144, matrix_eq_lem_406 b (hA _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound _ _) 2

private theorem MatrixLinearNs2112.IsConvexMeasureLePred100 [FiniteDimensional ℝ V] (h : MatrixLinearNs2112 ι d)
    (d₀ : d ≠ 0)
    (ht : finrank ℝ V ≤ t) (hT : (d * matrixLinearDef_866 t) ^ 2 ≤ T) :
      MatrixLinearReductionNs T (gram ℝ fun k => ι (b k)) := by
  obtain ⟨r, -, x, basis, -⟩ := h.artin_galois_exists_lem_144 d₀ ht
  have span : Submodule.span ℝ (Set.range fun k => ι (b k)) = Submodule.span ℝ (Set.range fun k =>
    ι (x k)) := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => basis.matrix_linear_eq_zero_of_matrix_sum_lem _))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ?_))
    rw [← Fintype.range_linearCombination]
    exact ⟨_, matrix_linear_eq_lem_74 b ι _⟩
  let e : κ ≃ Fin r := Fintype.equivOfCardEq <| by
    rw [← finrank_span_eq_card (h.nat_deg_eq_of_lin_indep_deriv_lem b), span,
      finrank_span_eq_card basis.independent]
  refine ⟨of fun i => b.equivFun (x (e i)), fun e₀ => ?_, fun i => ?_⟩
  · obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e₀
    have h1 : ∑ k, z (e.symm k) • x k = ∑ k, (0 : Fin r → ℤ) k • x k := b.equivFun.injective <| by
      rw [map_sum, ← e.sum_comp]
      simp only [map_smul, e.symm_apply_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        map_zero]
      exact (vecMul_eq_sum _ _).symm.trans hz
    exact z₀ (funext fun i => by simpa using congrFun (basis.matrix_linear_eq_of_sum_lem_44 h1) (e i))
  · refine ((norm_eq_lem_144 _ _).trans (congrArg (‖·‖ ^ 2) (matrix_linear_eq_lem_74 b ι _))).trans_le ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (basis.short _) 2).trans ?_
    exact_mod_cast hT

end CoreArithmeticNs920

theorem computable_eq_lem_728 : Computable computableDef_34 := by
  have hH := MatrixLinearNs962.computable_eq_lem_1166
  have hc := computable_eq_lem_864
  unfold computableDef_34
  fun_prop

theorem FinrankCardNormStruct : ∀ (M V σ : Type) [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [Fintype σ]
    (A : σ → M →+ M) (B : σ → V →ₗ[ℝ] V) (adj : σ → σ) (ι ι' : M →+ V) (d t : ℕ), finrank ℝ V ≤ t →
    Fintype.card σ ≤ t → d ≠ 0 → d ≤ t → MatrixLinearNs2112 ι d → MatrixLinearNs2112 ι' d →
    (∀ a m, ι (A a m) = B a (ι m)) → (∀ a m, ι' (A a m) = B a (ι' m)) → (∀ a u v, ⟪B a u, v⟫ = ⟪u,
      B (adj a) v⟫) →
    (∀ a v, ‖B a v‖ ≤ t * ‖v‖) →
    ∃ u : M ≃+ M, (∀ a m, u (A a m) = A a (u m)) ∧ ∀ m,
      ‖ι' (u m)‖ ^ 2 ≤ computableDef_34 t * ‖ι m‖ ^ 2 := by
  classical
  intro M V σ _ _ _ _ _ _ _ A B adj ι ι' d t ht hσ d₀ hd h h' hA hA' adjoint bound
  let b := Free.chooseBasis ℤ M
  have bound' : ∀ a v, ‖B a v‖ ≤ (t + (t * matrixLinearDef_866 t) ^ 2 : ℕ) * ‖v‖ := fun a v =>
    (bound a v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _))
      (norm_nonneg _))
  have hT : (d * matrixLinearDef_866 t) ^ 2 ≤ t + (t * matrixLinearDef_866 t) ^ 2 := le_add_left (by gcongr)
  obtain ⟨u, hu, comm, le⟩ := MatrixLinearNs962.artin_galois_ne_zero_lem
    (((h.nat_deg_eq_of_lin_indep_deriv_lem b).fintype_card_le_finrank.trans ht).trans (Nat.le_add_right _ _))
    (hσ.trans (Nat.le_add_right _ _)) (h.matrix_eq_of_norm_lem b hA adjoint bound')
      (h'.matrix_eq_of_norm_lem b hA' adjoint bound')
    (h.IsConvexMeasureLePred100 b d₀ ht hT) (h'.IsConvexMeasureLePred100 b d₀ ht hT)
  let f := Matrix.toLinAlgEquiv b u
  refine ⟨AddEquiv.ofBijective f.toAddMonoidHom ((End.isUnit_iff _).1
    (hu.map (Matrix.toLinAlgEquiv b))),
    fun a m => ?_, fun m => ?_⟩
  · have := congrArg (Matrix.toLinAlgEquiv b · m) (comm a)
    have e : Matrix.toLinAlgEquiv b (LinearMap.toMatrix b b (A a).toIntLinearMap) =
      (A a).toIntLinearMap :=
      Matrix.toLin_toMatrix b b _
    simp only [map_mul, e] at this
    exact this
  · have e : Matrix.mulVec (u.map ((↑) : ℤ → ℝ)) ((↑) ∘ b.equivFun m) = (↑) ∘ b.equivFun (f m) := by
      ext i
      refine ((Int.castRingHom ℝ).map_mulVec _ _ i).symm.trans ?_
      exact congrArg Int.cast (congrFun (Matrix.repr_toLin b b u m) i).symm
    have := le ((↑) ∘ b.equivFun m)
    rwa [e, norm_eq_lem_144, norm_eq_lem_144, matrix_linear_eq_lem_74, matrix_linear_eq_lem_74] at this

end MatrixLinearNs2430

section

open ExplicitBounds ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.PolynomialRingsNs24
namespace CoreArithmeticNs2522

open NumberField IntermediateField

theorem Isomorphic.mvpoly_poly_ideal_eq_lem {K : schemesCurvesDef_174} {A B : SchemesCurvesStruct128 K} (h : Isomorphic A B) :
    schemesCurvesDef_674 A = schemesCurvesDef_674 B := by
  obtain ⟨f, -⟩ := h
  exact congrArg (fun x => (WithBot.unbotD 0 x).toNat) (IsHomeomorph.topologicalKrullDim_eq _
    (AlgebraicGeometry.Scheme.homeoOfIso ((CategoryTheory.Over.forget _).mapIso f)).isHomeomorph)

end CoreArithmeticNs2522

end
