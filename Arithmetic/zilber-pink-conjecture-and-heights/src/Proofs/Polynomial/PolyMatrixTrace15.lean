import Proofs.Polynomial.PolyMatrixDet72
import Proofs.Matrix.MatrixDetTraceEq3
import Proofs.IntermediateField.IntermediateFieldPadicPoly7
import Proofs.Polynomial.PolyMatrixTrace10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4230.AuxNs1170
open Matrix aux_sym_6671.L
theorem aux_sym_676 : polyComplexDef_4 := fun ℓ _ j h => poly_complex_eq_zero_of_ring_hom_lem_2 ℓ j h
section
variable {n d : ℕ} {R : Type} [CommRing R] (L : MatrixSumStruct n) {μ : Fin d → aux_sym_5046 d ℤ} (s1 : ∀ k l s, μ k s l = μ l s k)
  (s2 : ∀ k l, μ k * μ l = ∑ s, μ k s l • μ s)
def aux_sym_117 : MatrixSumStruct (n * d) where
  c p := aux_sym_6806 (L.c (eq n d p).1) (μ (eq n d p).2)
  alt p q r := (congrArg₂ (· * ·) (L.alt (eq n d p).1 (eq n d q).1 (eq n d r).1) (s1 (eq n d p).2 (eq n d q).2 (eq n d r).2)).trans
    (neg_mul _ _)
  jac _ _ := sum_of_matrix_lem_9 L.jac s1 s2 _ _ _ _
theorem eq_of_sum_lem_16 {u : aux_sym_3583 d ℤ} (aux_sym_7098 : ∑ k, u k • μ k = 1) (x : aux_sym_3583 n R) :
    ad (aux_sym_117 L s1 s2) R (aux_decl_224 1 (fun k => (u k : R)) *ᵥ x) = aux_sym_6806 (ad L R x) 1 := sum_of_matrix_lem_6 aux_sym_7098 x
theorem trace_eq_lem_30 : aux_sym_9261 (aux_sym_117 L s1 s2) R = aux_sym_6806 (aux_sym_9261 L R) (of fun k l => (((μ k * μ l).trace : ℤ) : R)) := Matrix.ext fun p q => by
  show (((aux_sym_6806 (L.c (eq n d p).1) (μ (eq n d p).2) * aux_sym_6806 (L.c (eq n d q).1) (μ (eq n d q).2)).trace : ℤ) : R) = _
  rw [aux_eq_lem_16406, trace_eq_lem_55, Int.cast_mul]
  rfl
end
theorem aux_sym_1265 : auxDef_6276 := fun D f m _ r => by
  obtain ⟨μ, u, w, s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, aux_sym_2697, aux_sym_6329⟩ := aux_sym_10417 m r
  have pt : ∀ y ∈ aux_sym_8060 D.L, aux_decl_224 1 (fun k => (u k : ℝ)) *ᵥ y ∈ aux_sym_8060 (aux_sym_117 D.L s1 s2) := fun y h => by
    refine ⟨?_, ?_⟩ <;> rw [eq_of_sum_lem_16 D.L s1 s2 aux_sym_7098]
    · rw [pow_three, aux_eq_lem_16406, aux_eq_lem_16406, ← pow_three, h.1, mul_one, mul_one]
      exact map_neg (aux_sym_130 _) _
    · rw [matrix_eq_lem_116, trace_eq_lem_30, aux_eq_lem_16406, mul_one]
      exact of_matrix_lem_185 h.2 aux_sym_6329
  refine ⟨⟨_, aux_sym_117 D.L s1 s2, _, pt _ D.mem⟩, aux_decl_224 1 u, aux_sym_6806 1 w, ⟨fun x => ?_, fun y h => ?_⟩, sum_eq_of_matrix_lem_66 aux_sym_9858,
    ⟨m, (Polynomial.aeval_algHom_apply (aux_sym_5119 D.n _) w f).trans (by rw [aux_sym_4813, map_zero])⟩, sum_bijective_of_matrix_lem aux_sym_2697⟩
  · show (aux_decl_224 1 u).map Int.cast * _ = ad (aux_sym_117 D.L s1 s2) ℚ ((aux_decl_224 1 u).map Int.cast *ᵥ x) * (aux_decl_224 1 u).map Int.cast
    rw [aux_lem_14677, eq_of_sum_lem_16 D.L s1 s2 aux_sym_7098, aux_lem_9173, aux_eq_lem_4392, one_mulVec, one_mul, mul_one]
  · have e : ((aux_decl_224 (1 : aux_sym_5046 D.n ℤ) u).map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = aux_decl_224 1 fun k => (u k : ℝ) :=
      (Matrix.ext fun _ _ => Rat.cast_intCast _).trans (aux_lem_14677 u)
    refine (congrArg (fun M => M *ᵥ y ∈ aux_sym_94 (aux_sym_117 D.L s1 s2) _) e).mpr ?_
    have k : Continuous fun x : aux_sym_3583 D.n ℝ => aux_decl_224 1 (fun k => (u k : ℝ)) *ᵥ x := continuous_const.matrix_mulVec continuous_id
    exact (isPreconnected_connectedComponentIn.image _ k.continuousOn).subset_connectedComponentIn (F := aux_sym_8060 (aux_sym_117 D.L s1 s2))
      ⟨_, mem_connectedComponentIn D.mem, rfl⟩ (Set.image_subset_iff.2 fun x q => pt x (connectedComponentIn_subset _ _ q)) ⟨y, h, rfl⟩

section
variable {n m : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct m} {R S : Type} [CommRing R] [CommRing S]
theorem eq_of_ring_hom_lem_405 (f : R →+* S) (x : aux_sym_3583 n R) : (ad L R x).map f = ad L S (f ∘ x) := Matrix.ext fun i j => by
  simp [ad, Matrix.sum_apply]
theorem eq_of_matrix_ring_hom_lem_42 (f : R →+* S) {α : Matrix (Fin m) (Fin n) R} (h : ∀ x, α * ad L R x = ad L' R (α *ᵥ x) * α) (x) :
    α.map f * ad L S x = ad L' S (α.map f *ᵥ x) * α.map f := by
  refine aux_sym_378 (mulLeftLinearMap _ S (α.map f) ∘ₗ aux_sym_5248 L S) (mulRightLinearMap _ S (α.map f) ∘ₗ aux_sym_5248 L' S ∘ₗ (α.map f).mulVecLin) (fun i => ?_) x
  have := congrArg (·.map f) (h (Pi.single i 1))
  simp only [Matrix.map_mul, eq_of_ring_hom_lem_405] at this
  rwa [show f ∘ (α *ᵥ Pi.single i 1) = α.map f *ᵥ (f ∘ Pi.single i 1) from funext (f.map_mulVec α _), eq_of_ring_hom_lem_303] at this
theorem eq_of_ring_hom_lem_377 (f : R →+* S) {Ω : aux_sym_5046 n R} (h : ∀ x, Ω * ad L R x = ad L R x * Ω) (x) : ad L S x * Ω.map f = Ω.map f * ad L S x := by
  refine aux_sym_378 (LinearMap.mulRight S (Ω.map f) ∘ₗ aux_sym_5248 L S) (LinearMap.mulLeft S (Ω.map f) ∘ₗ aux_sym_5248 L S) (fun i => ?_) x
  have := congrArg (·.map f) (h (Pi.single i 1)).symm
  simp only [Matrix.map_mul, eq_of_ring_hom_lem_405, eq_of_ring_hom_lem_303] at this
  exact this
theorem aux_lem_11524 {T : aux_sym_5046 n R} (b : ∀ x, ad L R x * T = T * ad L R x) (x : aux_sym_3583 n R) : ad L R (T *ᵥ x) = T * ad L R x :=
  mulVec_injective (funext fun z => by rw [aux_eq_lem_10312, mulVec_mulVec, b, ← mulVec_mulVec, aux_eq_lem_10312 z, mulVec_neg, neg_neg, mulVec_mulVec])
end
theorem aux_sym_81 : AuxNs3175 := fun ℓ _ j D D₁ f ι Ω θ T P B z ir G hq => by
  obtain ⟨S, u1, aux_sym_8753⟩ := matrix_sum_eq_of_ring_hom_lem B.bas (Int.castRingHom ℚ_[ℓ])
  let _ := j.toAlgebra
  obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065⟩ := aux_sym_216 (θ := θ) (B.rel.1.map (Int.castRingHom ℚ_[ℓ])) ir ((aux_lem_6541 f θ).trans z)
    (B.rel.1.natDegree_map _) (poly_aeval_eq_zero_of_matrix_lem B.rel.2) u1 aux_sym_8753
  have hm := eq_of_matrix_ring_hom_lem_42 (Rat.castHom ℚ_[ℓ]) B.hom.1
  have e0 : (ι.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℚ_[ℓ]) = ι.map (Int.castRingHom ℚ_[ℓ]) := Matrix.ext fun _ _ => Rat.cast_intCast _
  have ce := eq_of_ring_hom_lem_377 (Int.castRingHom ℚ_[ℓ]) B.aux_sym_5619
  have q0 := aux_sym_1323 0
  rw [e0] at hm
  rw [pow_zero, pow_zero, one_smul, Matrix.one_mul] at q0
  rw [show algebraMap ℚ_[ℓ] ℂ = j from rfl] at q0 aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 aux_sym_4065
  choose P₁ hP using fun k => aux_sym_4065 (P k) (hq k)
  have mv : ∀ {p r : ℕ} (A : Matrix (Fin p) (Fin r) ℚ_[ℓ]) x, j ∘ (A *ᵥ x) = A.map j *ᵥ (j ∘ x) := fun A x => funext (j.map_mulVec A x)
  have aux_sym_5026 : ∀ x, Q * (ad D₁.L ℚ_[ℓ] x).map j = ad D.L ℂ (Q *ᵥ (j ∘ x)) * Q := fun x => by
    rw [← one_mulVec x, ← u1, Matrix.sum_mulVec]
    refine Finset.sum_induction _ (fun x => Q * (ad D₁.L ℚ_[ℓ] x).map j = ad D.L ℂ (Q *ᵥ (j ∘ x)) * Q) (fun x y a b => ?_) ?_ fun k _ => ?_
    · rw [aux_sym_5935, Matrix.map_add _ (map_add j), Matrix.mul_add, a, b, show j ∘ (x + y) = j ∘ x + j ∘ y from funext fun _ => map_add j _ _,
        mulVec_add, aux_sym_5935, Matrix.add_mul]
    · rw [aux_eq_zero_lem_1359, show j ∘ (0 : aux_sym_3583 D₁.n ℚ_[ℓ]) = 0 from funext fun _ => map_zero j, mulVec_zero, aux_eq_zero_lem_1359, Matrix.map_zero _ (map_zero j),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← mulVec_mulVec]
      generalize S k *ᵥ x = y
      rw [mv, mulVec_mulVec, aux_sym_1323, smul_mulVec, one_mulVec, aux_sym_8511, ← mulVec_mulVec, aux_lem_11524 fun x => (Commute.pow_right (ce x) k).eq,
        Matrix.map_mul, ← Matrix.mul_assoc, aux_sym_1492, Matrix.smul_mul, Matrix.smul_mul, aux_sym_4257 _ _ (hm y).symm (ce _), eq_of_ring_hom_lem_405]
  have aux_sym_1252 : ∀ {A B C : aux_sym_5046 D₁.n ℚ_[ℓ]} {A' B' C' : aux_sym_5046 D.n ℂ}, Q * A.map j = A' * Q → Q * B.map j = B' * Q → Q * C.map j = C' * Q →
      A' * B' * C' = 0 → A * B * C = 0 := fun a b c e => aux_sym_9620 _ (by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a, Matrix.mul_assoc _ Q, b, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Q, c, ← Matrix.mul_assoc, e, Matrix.zero_mul])
  refine ⟨P₁, ⟨sub_eq_zero.1 (aux_sym_9620 _ ?_), fun k n => aux_sym_9620 _ (by rw [hP, G.off k n, Matrix.zero_mul]), fun k l n => aux_sym_9620 _ (by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hP, Matrix.mul_assoc, hP, ← Matrix.mul_assoc, G.aux_sym_4253 k l n, Matrix.zero_mul]),
    fun k l m x n => aux_sym_1252 (hP m) (aux_sym_5026 _) (hP l) (by rw [mv, mulVec_mulVec, hP, ← mulVec_mulVec]; exact G.aux_sym_1028 k l m _ n)⟩,
    fun U h b aux_sym_9404 k aux_sym_5270 => ?_, fun g g₁ a b h k l n => aux_sym_1252 (hP l) (aux_sym_4257 g₁ g a b) (hP k) (h k l n)⟩
  · rw [← RingHom.mapMatrix_apply, map_sub, map_sum, map_one, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_one]
    simp only [RingHom.mapMatrix_apply, hP]
    rw [← Matrix.sum_mul, G.sum, Matrix.one_mul, sub_self]
  · have e : P₁ k *ᵥ ι.map (Int.castRingHom ℚ_[ℓ]) *ᵥ (Rat.castHom ℚ_[ℓ] ∘ b) = 0 := by
      rw [← e0]
      exact (congrArg (P₁ k *ᵥ ·) (funext ((Rat.castHom ℚ_[ℓ]).map_mulVec _ b)).symm).trans (h _ ⟨b, aux_sym_9404, rfl⟩ k aux_sym_5270)
    have := congrArg (fun x => Q *ᵥ (j ∘ x)) e
    simp only [mv] at this
    rw [mulVec_mulVec, hP, mulVec_mulVec, Matrix.mul_assoc, q0, Matrix.mul_one,
      show j ∘ (0 : aux_sym_3583 D₁.n ℚ_[ℓ]) = 0 from funext fun _ => map_zero j, mulVec_zero] at this
    exact (congrArg (P k *ᵥ ·) (funext fun i => (map_ratCast j (b i)).symm)).trans this

end aux_sym_6671.aux_sym_4230.AuxNs1170
