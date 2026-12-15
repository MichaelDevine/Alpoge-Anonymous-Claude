import Proofs.LinearRecurrence.MatrixLinearNs1090LinearRecurrenceNs94
import Proofs.MatrixLinear.LMvpolyPolyCoeff
import Proofs.CombinatoricsGraph.MatrixLinearNs416PolynomialRingsIff
import Proofs.MatrixLinear.MatrixLinearNs416TensorKronecker

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1090.MatrixLinearNs416
open Matrix PureShimura.L
theorem combinatorics_graph_eq_zero_of_mvpoly_poly_lem : IsPolyLogSuppNeZeroPred := fun ℓ _ j h => combinatorics_graph_eq_of_irred_card_lem_2 ℓ j h
section
variable {n d : ℕ} {R : Type} [CommRing R] (L : MatrixMatrixSumStruct n) {μ : Fin d → CoreArithmeticNs1920 d ℤ} (s1 : ∀ k l s, μ k s l = μ l s k)
  (s2 : ∀ k l, μ k * μ l = ∑ s, μ k s l • μ s)
def core_arithmetic_le_lem_36 : MatrixMatrixSumStruct (n * d) where
  c p := tensorKronecker (L.c (eq n d p).1) (μ (eq n d p).2)
  alt p q r := (congrArg₂ (· * ·) (L.alt (eq n d p).1 (eq n d q).1 (eq n d r).1) (s1 (eq n d p).2 (eq n d q).2 (eq n d r).2)).trans
    (neg_mul _ _)
  jac _ _ := sum_eq_of_matrix_lem_120 L.jac s1 s2 _ _ _ _
theorem core_arithmetic_eq_of_sum_lem_34 {u : IsPolynomialRingsEqPred490 d ℤ} (witt_subspace_eq_lem_2272 : ∑ k, u k • μ k = 1) (x : IsPolynomialRingsEqPred490 n R) :
    ad (core_arithmetic_le_lem_36 L s1 s2) R (core_arithmetic_eq_lem_154 1 (fun k => (u k : R)) *ᵥ x) = tensorKronecker (ad L R x) 1 := sum_eq_of_matrix_lem_66 witt_subspace_eq_lem_2272 x
theorem matrix_eq_lem_1098 : matrix_linear_mem_lem_2370 (core_arithmetic_le_lem_36 L s1 s2) R = tensorKronecker (matrix_linear_mem_lem_2370 L R) (of fun k l => (((μ k * μ l).trace : ℤ) : R)) := Matrix.ext fun p q => by
  show (((tensorKronecker (L.c (eq n d p).1) (μ (eq n d p).2) * tensorKronecker (L.c (eq n d q).1) (μ (eq n d q).2)).trace : ℤ) : R) = _
  rw [matrix_eq_lem_2986, matrix_eq_lem_1798, Int.cast_mul]
  rfl
end
theorem core_arithmetic_eq_lem_2456 : WittSubspaceStruct140 := fun D f m _ r => by
  obtain ⟨μ, u, w, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898, val_mem_lem_44⟩ := tensor_liouville_eq_lem_910 m r
  have pt : ∀ y ∈ matrix_linear_nonempty_lem_12 D.L, core_arithmetic_eq_lem_154 1 (fun k => (u k : ℝ)) *ᵥ y ∈ matrix_linear_nonempty_lem_12 (core_arithmetic_le_lem_36 D.L s1 s2) := fun y h => by
    refine ⟨?_, ?_⟩ <;> rw [core_arithmetic_eq_of_sum_lem_34 D.L s1 s2 witt_subspace_eq_lem_2272]
    · rw [pow_three, matrix_eq_lem_2986, matrix_eq_lem_2986, ← pow_three, h.1, mul_one, mul_one]
      exact map_neg (coreArithmeticDef_26 _) _
    · rw [matrix_sum_eq_lem_80, matrix_eq_lem_1098, matrix_eq_lem_2986, mul_one]
      exact matrix_eq_lem_1376 h.2 val_mem_lem_44
  refine ⟨⟨_, core_arithmetic_le_lem_36 D.L s1 s2, _, pt _ D.mem⟩, core_arithmetic_eq_lem_154 1 u, tensorKronecker 1 w, ⟨fun x => ?_, fun y h => ?_⟩, sum_eq_of_matrix_lem_274 witt_subspace_eq_lem_3180,
    ⟨m, (Polynomial.aeval_algHom_apply (matrix_linear_eq_lem_6312 D.n _) w f).trans (by rw [witt_subspace_le_lem_560, map_zero])⟩, matrix_linear_prop_of_matrix_bij_lem core_arithmetic_eq_lem_5898⟩
  · show (core_arithmetic_eq_lem_154 1 u).map Int.cast * _ = ad (core_arithmetic_le_lem_36 D.L s1 s2) ℚ ((core_arithmetic_eq_lem_154 1 u).map Int.cast *ᵥ x) * (core_arithmetic_eq_lem_154 1 u).map Int.cast
    rw [polynomial_rings_mem_lem_292, core_arithmetic_eq_of_sum_lem_34 D.L s1 s2 witt_subspace_eq_lem_2272, matrix_eq_lem_864, matrix_eq_lem_822, one_mulVec, one_mul, mul_one]
  · have e : ((core_arithmetic_eq_lem_154 (1 : CoreArithmeticNs1920 D.n ℤ) u).map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = core_arithmetic_eq_lem_154 1 fun k => (u k : ℝ) :=
      (Matrix.ext fun _ _ => Rat.cast_intCast _).trans (polynomial_rings_mem_lem_292 u)
    refine (congrArg (fun M => M *ᵥ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 (core_arithmetic_le_lem_36 D.L s1 s2) _) e).mpr ?_
    have k : Continuous fun x : IsPolynomialRingsEqPred490 D.n ℝ => core_arithmetic_eq_lem_154 1 (fun k => (u k : ℝ)) *ᵥ x := continuous_const.matrix_mulVec continuous_id
    exact (isPreconnected_connectedComponentIn.image _ k.continuousOn).subset_connectedComponentIn (F := matrix_linear_nonempty_lem_12 (core_arithmetic_le_lem_36 D.L s1 s2))
      ⟨_, mem_connectedComponentIn D.mem, rfl⟩ (Set.image_subset_iff.2 fun x q => pt x (connectedComponentIn_subset _ _ q)) ⟨y, h, rfl⟩

section
variable {n m : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {R S : Type} [CommRing R] [CommRing S]
theorem matrix_eq_lem_2750 (f : R →+* S) (x : IsPolynomialRingsEqPred490 n R) : (ad L R x).map f = ad L S (f ∘ x) := Matrix.ext fun i j => by
  simp [ad, Matrix.sum_apply]
theorem core_arithmetic_eq_of_matrix_lem_870 (f : R →+* S) {α : Matrix (Fin m) (Fin n) R} (h : ∀ x, α * ad L R x = ad L' R (α *ᵥ x) * α) (x) :
    α.map f * ad L S x = ad L' S (α.map f *ᵥ x) * α.map f := by
  refine matrix_linear_prop_of_mvpoly_poly_lem_16 (mulLeftLinearMap _ S (α.map f) ∘ₗ matrixDef_478 L S) (mulRightLinearMap _ S (α.map f) ∘ₗ matrixDef_478 L' S ∘ₗ (α.map f).mulVecLin) (fun i => ?_) x
  have := congrArg (·.map f) (h (Pi.single i 1))
  simp only [Matrix.map_mul, matrix_eq_lem_2750] at this
  rwa [show f ∘ (α *ᵥ Pi.single i 1) = α.map f *ᵥ (f ∘ Pi.single i 1) from funext (f.map_mulVec α _), matrix_linear_eq_lem_9516] at this
theorem core_arithmetic_eq_lem_21750 (f : R →+* S) {Ω : CoreArithmeticNs1920 n R} (h : ∀ x, Ω * ad L R x = ad L R x * Ω) (x) : ad L S x * Ω.map f = Ω.map f * ad L S x := by
  refine matrix_linear_prop_of_mvpoly_poly_lem_16 (LinearMap.mulRight S (Ω.map f) ∘ₗ matrixDef_478 L S) (LinearMap.mulLeft S (Ω.map f) ∘ₗ matrixDef_478 L S) (fun i => ?_) x
  have := congrArg (·.map f) (h (Pi.single i 1)).symm
  simp only [Matrix.map_mul, matrix_eq_lem_2750, matrix_linear_eq_lem_9516] at this
  exact this
theorem submodule_eq_zero_lem_22 {T : CoreArithmeticNs1920 n R} (b : ∀ x, ad L R x * T = T * ad L R x) (x : IsPolynomialRingsEqPred490 n R) : ad L R (T *ᵥ x) = T * ad L R x :=
  mulVec_injective (funext fun z => by rw [matrix_eq_lem_1910, mulVec_mulVec, b, ← mulVec_mulVec, matrix_eq_lem_1910 z, mulVec_neg, neg_neg, mulVec_mulVec])
end
theorem tensor_liouville_le_lem_2 : CoreArithmeticNs1856 := fun ℓ _ j D D₁ f ι Ω θ T P B z ir G hq => by
  obtain ⟨S, u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_eq_of_matrix_bij_lem B.bas (Int.castRingHom ℚ_[ℓ])
  let _ := j.toAlgebra
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := matrix_linear_prop_of_matrix_lem (θ := θ) (B.rel.1.map (Int.castRingHom ℚ_[ℓ])) ir ((sum_prod_le_of_norm_lem f θ).trans z)
    (B.rel.1.natDegree_map _) (poly_eq_zero_of_matrix_lem B.rel.2) u1 core_arithmetic_eq_lem_20322
  have hm := core_arithmetic_eq_of_matrix_lem_870 (Rat.castHom ℚ_[ℓ]) B.hom.1
  have e0 : (ι.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℚ_[ℓ]) = ι.map (Int.castRingHom ℚ_[ℓ]) := Matrix.ext fun _ _ => Rat.cast_intCast _
  have ce := core_arithmetic_eq_lem_21750 (Int.castRingHom ℚ_[ℓ]) B.cen
  have q0 := witt_subspace_eq_lem_336 0
  rw [e0] at hm
  rw [pow_zero, pow_zero, one_smul, Matrix.one_mul] at q0
  rw [show algebraMap ℚ_[ℓ] ℂ = j from rfl] at q0 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 polynomial_rings_eq_lem_2634
  choose P₁ hP using fun k => polynomial_rings_eq_lem_2634 (P k) (hq k)
  have mv : ∀ {p r : ℕ} (A : Matrix (Fin p) (Fin r) ℚ_[ℓ]) x, j ∘ (A *ᵥ x) = A.map j *ᵥ (j ∘ x) := fun A x => funext (j.map_mulVec A x)
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ x, Q * (ad D₁.L ℚ_[ℓ] x).map j = ad D.L ℂ (Q *ᵥ (j ∘ x)) * Q := fun x => by
    rw [← one_mulVec x, ← u1, Matrix.sum_mulVec]
    refine Finset.sum_induction _ (fun x => Q * (ad D₁.L ℚ_[ℓ] x).map j = ad D.L ℂ (Q *ᵥ (j ∘ x)) * Q) (fun x y a b => ?_) ?_ fun k _ => ?_
    · rw [matrix_linear_eq_lem_7480, Matrix.map_add _ (map_add j), Matrix.mul_add, a, b, show j ∘ (x + y) = j ∘ x + j ∘ y from funext fun _ => map_add j _ _,
        mulVec_add, matrix_linear_eq_lem_7480, Matrix.add_mul]
    · rw [sum_eq_zero_lem_176, show j ∘ (0 : IsPolynomialRingsEqPred490 D₁.n ℚ_[ℓ]) = 0 from funext fun _ => map_zero j, mulVec_zero, sum_eq_zero_lem_176, Matrix.map_zero _ (map_zero j),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← mulVec_mulVec]
      generalize S k *ᵥ x = y
      rw [mv, mulVec_mulVec, witt_subspace_eq_lem_336, smul_mulVec, one_mulVec, matrix_linear_eq_zero_lem_1314, ← mulVec_mulVec, submodule_eq_zero_lem_22 fun x => (Commute.pow_right (ce x) k).eq,
        Matrix.map_mul, ← Matrix.mul_assoc, core_arithmetic_exists_lem_182, Matrix.smul_mul, Matrix.smul_mul, matrix_linear_ne_zero_lem_334 _ _ (hm y).symm (ce _), matrix_eq_lem_2750]
  have matrix_linear_le_lem_238 : ∀ {A B C : CoreArithmeticNs1920 D₁.n ℚ_[ℓ]} {A' B' C' : CoreArithmeticNs1920 D.n ℂ}, Q * A.map j = A' * Q → Q * B.map j = B' * Q → Q * C.map j = C' * Q →
      A' * B' * C' = 0 → A * B * C = 0 := fun a b c e => core_arithmetic_exists_lem_1208 _ (by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a, Matrix.mul_assoc _ Q, b, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Q, c, ← Matrix.mul_assoc, e, Matrix.zero_mul])
  refine ⟨P₁, ⟨sub_eq_zero.1 (core_arithmetic_exists_lem_1208 _ ?_), fun k n => core_arithmetic_exists_lem_1208 _ (by rw [hP, G.off k n, Matrix.zero_mul]), fun k l n => core_arithmetic_exists_lem_1208 _ (by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hP, Matrix.mul_assoc, hP, ← Matrix.mul_assoc, G.matrix_linear_eq_lem_5210 k l n, Matrix.zero_mul]),
    fun k l m x n => matrix_linear_le_lem_238 (hP m) (mvpoly_poly_tot_deg_exists_lem_18 _) (hP l) (by rw [mv, mulVec_mulVec, hP, ← mulVec_mulVec]; exact G.matrix_linear_le_of_matrix_lem_2 k l m _ n)⟩,
    fun U h b coreArithmeticDef_2492 k linear_recurrence_eq_lem_476 => ?_, fun g g₁ a b h k l n => matrix_linear_le_lem_238 (hP l) (matrix_linear_ne_zero_lem_334 g₁ g a b) (hP k) (h k l n)⟩
  · rw [← RingHom.mapMatrix_apply, map_sub, map_sum, map_one, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_one]
    simp only [RingHom.mapMatrix_apply, hP]
    rw [← Matrix.sum_mul, G.sum, Matrix.one_mul, sub_self]
  · have e : P₁ k *ᵥ ι.map (Int.castRingHom ℚ_[ℓ]) *ᵥ (Rat.castHom ℚ_[ℓ] ∘ b) = 0 := by
      rw [← e0]
      exact (congrArg (P₁ k *ᵥ ·) (funext ((Rat.castHom ℚ_[ℓ]).map_mulVec _ b)).symm).trans (h _ ⟨b, coreArithmeticDef_2492, rfl⟩ k linear_recurrence_eq_lem_476)
    have := congrArg (fun x => Q *ᵥ (j ∘ x)) e
    simp only [mv] at this
    rw [mulVec_mulVec, hP, mulVec_mulVec, Matrix.mul_assoc, q0, Matrix.mul_one,
      show j ∘ (0 : IsPolynomialRingsEqPred490 D₁.n ℚ_[ℓ]) = 0 from funext fun _ => map_zero j, mulVec_zero] at this
    exact (congrArg (P k *ᵥ ·) (funext fun i => (map_ratCast j (b i)).symm)).trans this

end PureShimura.MatrixLinearNs1090.MatrixLinearNs416
