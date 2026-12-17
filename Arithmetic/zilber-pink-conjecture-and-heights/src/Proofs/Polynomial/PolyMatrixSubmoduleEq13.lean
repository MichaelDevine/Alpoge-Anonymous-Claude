import Proofs.Matrix.MatrixDetSubmodule37
import Proofs.Matrix.MatrixLinearMapAlgHomEq2
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff3
import Proofs.Polynomial.PolyMatrixDet66

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.LT.A.aux_sym_123
open Matrix aux_sym_6671.L Module Real
open aux_sym_6671.W (aux_sym_1372 aux_sym_816 auxDef_2239)
open NormedSpace (exp)
variable {n m : ℕ} {L : MatrixSumStruct n} {y : aux_sym_3583 n ℝ} {r : aux_sym_3583 n ℝ →ₗ[ℝ] aux_sym_5046 m ℝ} {j E P Q T : aux_sym_5046 m ℝ} {a f : aux_sym_5046 m ℚ}

theorem exp_eq_lem_72 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (δ : 𝔸) {φ : ℝ → 𝔸}
    (h : ∀ t, HasDerivAt φ (δ * φ t) t) : exp (-δ) * φ 1 = φ 0 := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • -δ) * φ t) 0 t := fun t =>
    ((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).congr_deriv (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
section
open scoped Matrix.Norms.Operator
theorem exp_eq_lem_10 (h : j * (j * E) = -E) : exp (-((π / 2) • j)) * (j * E) = E := by
  have := exp_eq_lem_72 ((π / 2) • j) (φ := fun t => cos (π / 2 * t) • E + sin (π / 2 * t) • (j * E)) fun t =>
    ((((hasDerivAt_id' t).const_mul (π / 2)).cos.smul_const E).fun_add
      (((hasDerivAt_id' t).const_mul (π / 2)).sin.smul_const (j * E))).congr_deriv (by
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, h]; module)
  simp only [mul_one, mul_zero, cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, zero_smul, one_smul, zero_add, add_zero] at this
  exact this
theorem exp_eq_lem_29 (h : y ∈ aux_sym_8060 L) (e : ∀ x, j * r x - r x * j = (2 : ℝ) • r (ad L ℝ y *ᵥ x)) (x : aux_sym_3583 n ℝ) :
    exp (-((π / 2) • j)) * r (aux_sym_2332 L y *ᵥ x) * exp ((π / 2) • j) = r x := by
  have c : ad L ℝ y *ᵥ ad L ℝ y *ᵥ ad L ℝ y *ᵥ x = -(ad L ℝ y *ᵥ x) := aux_iff_lem_1984.1 (aux_lem_13238 h x)
  have := aux_sym_1089 ((π / 2) • j) (φ := fun t => r x + r (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x) - cos (π * t) • r (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x) +
    sin (π * t) • r (ad L ℝ y *ᵥ x)) fun t => (((((hasDerivAt_id' t).const_mul π).cos.smul_const _).const_sub _).fun_add
      (((hasDerivAt_id' t).const_mul π).sin.smul_const _)).congr_deriv (by
      have e2 := e (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x)
      rw [c, map_neg] at e2
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
      linear_combination (norm := module) -((π / 2) • e x) - (π / 2 * (1 - cos (π * t))) • e2 -
        (π / 2 * sin (π * t)) • e (ad L ℝ y *ᵥ x))
  simp only [mul_one, mul_zero, cos_pi, sin_pi, cos_zero, sin_zero, zero_smul, one_smul, add_zero, add_sub_cancel_right, neg_smul,
    sub_neg_eq_add] at this
  rw [aux_sym_2332, add_mulVec, one_mulVec, two_smul, add_mulVec, sq, ← mulVec_mulVec, map_add, map_add, ← add_assoc]
  exact this
end

theorem eq_of_complex_lem_328 (w : aux_sym_3199.auxDef_375) (h : y ∈ aux_sym_8060 L) (aux_sym_4077 : Function.Injective r) (aux_sym_8370 : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x)
    {v₀ : aux_sym_3583 m ℂ} (aux_sym_6786 : ∀ v, ∃ A ∈ Algebra.adjoin ℂ (Set.range fun x => aux_sym_4958.aux_sym_5816 (r x)), A *ᵥ v₀ = v)
    (sp : ∀ A ∈ Algebra.adjoin ℂ (Set.range fun x => aux_sym_4958.aux_sym_5816 (r x)), A *ᵥ v₀ = 0 → A = 0) :
    ∃ H : aux_sym_5046 m ℝ, H.PosDef ∧ ∀ x, (r x)ᵀ * H = -(H * r (aux_sym_2332 L y *ᵥ x)) :=
  aux_sym_4958.aux_lem_26704 w (K.aux_sym_8534 L) (aux_sym_2332 L y).mulVecLin (K.aux_sym_5781 L) r aux_eq_lem_10312 (aux_decl_268 h) (aux_lem_19859 h.1).aux_sym_1028 aux_eq_lem_3627 (fun x z u =>
      (aux_eq_lem_8861 x z u).trans (by rw [aux_eq_lem_10312 x, mulVec_neg, dotProduct_neg, neg_neg, aux_eq_lem_3627]; rfl)) (fun x z =>
    show x ⬝ᵥ aux_sym_9261 L ℝ *ᵥ aux_sym_2332 L y *ᵥ z = (aux_sym_2332 L y *ᵥ x) ⬝ᵥ aux_sym_9261 L ℝ *ᵥ z by
      rw [mulVec_mulVec, ← aux_eq_lem_3989 h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]) (fun x d => by
      have := (aux_lem_13689 h).dotProduct_mulVec_pos d
      rwa [star_trivial, aux_sym_6671.L.aux_sym_9137, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec] at this)
    (fun u e => aux_eq_zero_lem_300 h (ext_iff_mulVec.2 fun x => (K.aux_eq_zero_lem_1820 (K.aux_eq_zero_lem_1125 h fun z => by
      rw [K.aux_eq_lem_1869, K.aux_eq_lem_6943, neg_eq_zero]; exact e x z)).trans (zero_mulVec x).symm)) aux_sym_4077 aux_sym_8370 aux_sym_6786 sp
section
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℝ 𝒜] {k : ℕ} (b : Basis (Fin k) ℝ 𝒜) (s : aux_sym_3583 n ℝ →ₗ[ℝ] 𝒜)
theorem aux_decl_411 (M : aux_sym_5046 k ℝ) (v : aux_sym_3583 k ℝ) : aux_sym_4958.aux_sym_5816 M *ᵥ aux_sym_135 v = aux_sym_135 (M *ᵥ v) := (eq_of_matrix_lem_759 M v).symm
theorem aux_decl_150 (l : Fin k) : aux_sym_135 (b.repr (b l)) = Pi.single l 1 := funext fun i => by
  by_cases e : l = i <;> simp [aux_sym_135, e, eq_comm]
theorem aux_eq_lem_8823 {M N : Matrix (Fin m) (Fin k) ℝ} (e : ∀ B, M *ᵥ b.repr B = N *ᵥ b.repr B) : M = N :=
  ext_iff_mulVec.2 fun v => (b.equivFun.surjective v).elim fun B g => g ▸ e B
theorem complex_eq_lem_479 (g : Algebra.adjoin ℝ (Set.range s) = ⊤) (v : aux_sym_3583 k ℂ) :
    ∃ A ∈ Algebra.adjoin ℂ (Set.range fun x => aux_sym_4958.aux_sym_5816 (Algebra.leftMulMatrix b (s x))), A *ᵥ aux_sym_135 (b.repr 1) = v :=
  ⟨∑ l, v l • aux_sym_4958.aux_sym_5816 (Algebra.leftMulMatrix b (b l)), sum_mem fun l _ => Subalgebra.smul_mem _ (by
    exact Algebra.adjoin_le (S := ((Algebra.adjoin ℂ (Set.range fun x => aux_sym_4958.aux_sym_5816 (Algebra.leftMulMatrix b (s x)))).restrictScalars ℝ).comap
      (aux_sym_4958.aux_sym_5816.comp (Algebra.leftMulMatrix b))) (by rintro _ ⟨x, rfl⟩; exact Algebra.subset_adjoin (R := ℂ) ⟨x, rfl⟩)
      (g.ge (Algebra.mem_top (x := b l)))) _, by
    simp only [sum_mulVec, smul_mulVec, aux_decl_411, Algebra.leftMulMatrix_mulVec_repr, mul_one, aux_decl_150]
    exact (pi_eq_sum_univ' v).symm⟩
theorem aux_lem_11230 : ∀ A ∈ Algebra.adjoin ℂ (Set.range fun x => aux_sym_4958.aux_sym_5816 (Algebra.leftMulMatrix b (s x))), A *ᵥ aux_sym_135 (b.repr 1) = 0 → A = 0 :=
  fun A g z => ext_of_mulVec_single fun l => by
  obtain ⟨M, u⟩ : ∃ M : aux_sym_5046 k ℝ, ∀ B, M *ᵥ b.repr B = b.repr (B * b l) :=
    ⟨_, LinearMap.toMatrix_mulVec_repr b b (LinearMap.mulRight ℝ (b l))⟩
  have c : Commute (aux_sym_4958.aux_sym_5816 M) A := Algebra.commute_of_mem_adjoin_of_forall_mem_commute g (by
    rintro _ ⟨x, rfl⟩
    exact Commute.map (aux_eq_lem_8823 b fun B => by simp only [← mulVec_mulVec, u, Algebra.leftMulMatrix_mulVec_repr, mul_assoc]) aux_sym_4958.aux_sym_5816)
  rw [← aux_decl_150 b, ← one_mul (b l), ← u, ← aux_decl_411, mulVec_mulVec, ← c.eq, ← mulVec_mulVec, z, mulVec_zero, zero_mulVec]
theorem push (ι : 𝒜 →ₐ[ℝ] aux_sym_5046 m ℝ) {H : aux_sym_5046 k ℝ} (H1 : H.PosDef) : ∃ G : aux_sym_5046 m ℝ, G.PosDef ∧ ∀ A B,
    (Algebra.leftMulMatrix b A)ᵀ * H = -(H * Algebra.leftMulMatrix b B) → ι B * G = -(G * (ι A)ᵀ) := by
  obtain ⟨p, hp⟩ : ∃ p : Fin m → Matrix (Fin m) (Fin k) ℝ, ∀ i (B : 𝒜), p i *ᵥ b.repr B = ι B *ᵥ Pi.single i 1 :=
    ⟨fun i => of fun u l => ι (b l) u i, fun i B => funext fun u => by
      conv_rhs => rw [← b.sum_repr B, mulVec_single_one, map_sum]
      simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]⟩
  have pl : ∀ i A, ι A * p i = p i * Algebra.leftMulMatrix b A := fun i A => aux_eq_lem_8823 b fun B => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hp, Algebra.leftMulMatrix_mulVec_repr, hp, mulVec_mulVec, map_mul]
  have s0 := fun i => H1.inv.posSemidef.mul_mul_conjTranspose_same (p i)
  have u := (isUnit_iff_isUnit_det H).1 H1.isUnit
  refine ⟨∑ i, p i * H⁻¹ * (p i)ᴴ, .of_dotProduct_mulVec_pos (posSemidef_sum _ fun i _ => s0 i).1 fun v v0 => ?_, fun A B e => ?_⟩
  · obtain ⟨i, d⟩ := Function.ne_iff.1 v0
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s0 i).dotProduct_mulVec_nonneg v) ⟨i, Finset.mem_univ i, ?_⟩
    have := H1.inv.dotProduct_mulVec_pos (x := (p i)ᴴ *ᵥ v) fun z => d (by
      have := dotProduct_mulVec v (p i) (b.repr 1)
      rwa [hp, map_one, one_mulVec, dotProduct_single, mul_one, ← mulVec_transpose, show (p i)ᵀ *ᵥ v = 0 from z, zero_dotProduct] at this)
    rwa [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
  · have : Algebra.leftMulMatrix b B * H⁻¹ = -(H⁻¹ * (Algebra.leftMulMatrix b A)ᵀ) := by
      linear_combination (norm := noncomm_ring) H⁻¹ * e * H⁻¹ - nonsing_inv_mul H u * Algebra.leftMulMatrix b B * H⁻¹ -
        H⁻¹ * (Algebra.leftMulMatrix b A)ᵀ * mul_nonsing_inv H u
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pl, Matrix.mul_assoc (p i), this,
      Matrix.mul_assoc _ (p i)ᵀ, ← transpose_mul, pl, transpose_mul, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
end
theorem aux_decl_282 (w : aux_sym_3199.auxDef_375) (h : y ∈ aux_sym_8060 L) (aux_sym_4077 : Function.Injective r) (aux_sym_8370 : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x) :
    ∃ G : aux_sym_5046 m ℝ, G.PosDef ∧ ∀ x, r (aux_sym_2332 L y *ᵥ x) * G = -(G * (r x)ᵀ) := by
  let 𝒜 := Algebra.adjoin ℝ (Set.range r)
  let b := finBasis ℝ 𝒜
  let s : aux_sym_3583 n ℝ →ₗ[ℝ] 𝒜 := r.codRestrict 𝒜.toSubmodule fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  have aux_sym_6682 : ∀ x z, s (ad L ℝ x *ᵥ z) = s x * s z - s z * s x := fun x z => Subtype.ext (aux_sym_8370 x z)
  obtain ⟨H, H1, H2⟩ := eq_of_complex_lem_328 (r := (Algebra.leftMulMatrix b).toLinearMap ∘ₗ s) w h
    (fun x z e => aux_sym_4077 (congrArg Subtype.val (Algebra.leftMulMatrix_injective b e))) (fun x z => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, aux_sym_6682, map_sub, map_mul]) (complex_eq_lem_479 b s (top_unique
      ((Algebra.adjoin_adjoin_coe_preimage (s := Set.range r)).ge.trans (Algebra.adjoin_mono fun A ⟨x, e⟩ => ⟨x, Subtype.ext e⟩))))
    (aux_lem_11230 b s)
  exact (push b 𝒜.val H1).imp fun G g => ⟨g.1, fun x => g.2 (s x) (s _) (H2 x)⟩

theorem aux_lem_14866 (φ : ℝ →ₗ[ℚ] ℚ) (f : aux_sym_5046 m ℚ) (P : aux_sym_5046 m ℝ) : (aux_sym_1372 f * P).map φ = f * P.map φ ∧ (P * aux_sym_1372 f).map φ = P.map φ * f :=
  ⟨Matrix.ext fun u v => by simp [aux_sym_1372, mul_apply, ← Rat.smul_def], Matrix.ext fun u v => by
    simp only [aux_sym_1372, mul_apply, map_apply, map_sum, mul_comm (P _ _), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm (f _ _)]⟩
theorem eq_of_linear_map_lem_18 (e : ∀ φ : ℝ →ₗ[ℚ] ℚ, P.map φ = Q.map φ) : P = Q := Matrix.ext fun u v => sub_eq_zero.1
  ((forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun₂ (e φ) u v)))
theorem aux_sym_4696 (i : Irreducible (minpoly ℚ a)) {c : aux_sym_5046 m ℚ} (k : c ∈ Algebra.adjoin ℚ {a}) (d : f ≠ 0) (e : f * c = 0) : c = 0 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at k
  obtain ⟨g, rfl⟩ := k
  refine minpoly.dvd_iff.1 (by_contra fun z => d ?_)
  obtain ⟨u, v, k⟩ := i.coprime_iff_not_dvd.2 z
  have := congrArg (fun q => f * Polynomial.aeval a q) k
  simp only [mul_comm v, map_add, map_mul, minpoly.aeval, mul_zero, zero_add, map_one, mul_one, ← mul_assoc] at this
  rw [← this, show f * Polynomial.aeval a g = 0 from e, zero_mul]
theorem aux_eq_lem_13231 (c : aux_sym_6941 Q T) (e : T * P = P * T) (μ : ℝ) : c.E μ * P = P * c.E μ :=
  c.aux_sym_8248 c (φ := id) (fun t _ v k => by rw [mulVec_mulVec, e, ← mulVec_mulVec, k, mulVec_smul]; rfl) _

theorem aux_eq_zero_lem_1708 (h : y ∈ aux_sym_8060 L) {A G : aux_sym_5046 m ℝ} (ar : ∀ x, A * r x = r x * A) (k : ∀ P, P * A = A * P → (∀ x, P * r x = r x * P) →
    (∀ x, r x * P = 0) → P = 0) (aux_sym_1323 : Q.PosDef) (i : G * Q = 1) (aux_sym_1492 : ∀ x, (r x)ᵀ * Q = -(Q * r (aux_sym_2332 L y *ᵥ x))) (v : aux_sym_3583 m ℝ)
    (e : ∀ x, r x *ᵥ v = 0) : v = 0 := by
  have aux_sym_4257 : Qᵀ = Q := aux_sym_1323.1
  have o : Q * ∑ l, -(r (aux_sym_2332 L y *ᵥ Pi.single l 1) * r (Pi.single l 1)) = ∑ l, (r (Pi.single l 1))ᵀ * Q * r (Pi.single l 1) := by
    simp only [Finset.mul_sum, aux_sym_1492, mul_neg, neg_mul, mul_assoc]
  obtain ⟨c⟩ := aux_nonempty_lem_25 aux_sym_1323 (T := ∑ l, -(r (aux_sym_2332 L y *ᵥ Pi.single l 1) * r (Pi.single l 1))) (by
    rw [← aux_sym_4257, ← transpose_mul, aux_sym_4257, o]
    simp only [transpose_sum, transpose_mul, transpose_transpose, aux_sym_4257, mul_assoc])
  have z : ∀ x, r x * c.E 0 = 0 := fun x => ext_iff_mulVec.2 fun u => by
    have t := congrArg (fun s => (c.E 0 *ᵥ u) ⬝ᵥ Q *ᵥ s) (c.aux_eq_lem_5794 0 u)
    rw [← mulVec_mulVec, zero_mulVec]
    generalize c.E 0 *ᵥ u = u at *
    simp only [zero_smul, mulVec_zero, dotProduct_zero] at t
    rw [mulVec_mulVec, o, sum_mulVec, dotProduct_sum] at t
    simp only [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose] at t
    rw [pi_eq_sum_univ' x, map_sum, sum_mulVec]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_smul, smul_mulVec, show r (Pi.single l 1) *ᵥ u = 0 from by_contra fun d => (aux_sym_1323.dotProduct_mulVec_pos d).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      aux_sym_1323.posSemidef.dotProduct_mulVec_nonneg _).1 t l (Finset.mem_univ l)), smul_zero]
  rw [← c.aux_eq_lem_14386 (a := 0) (v := v) (by simp [sum_mulVec, neg_mulVec, ← mulVec_mulVec, e]), k _ (aux_eq_lem_13231 c (by
    exact (Commute.sum_right _ _ _ fun l _ => (Commute.mul_right (ar _) (ar _)).neg_right).symm.eq) 0) (fun x => ?_) z,
    zero_mulVec]
  have t := congrArg transpose (z (aux_sym_2332 L y *ᵥ x))
  have t' := aux_sym_1492 (aux_sym_2332 L y *ᵥ x)
  have t'' : (c.E 0)ᵀ * Q = Q * c.E 0 := c.sym _
  rw [aux_decl_268 h] at t'
  rw [transpose_mul, transpose_zero] at t
  linear_combination (norm := noncomm_ring) G * (c.E 0)ᵀ * t' - G * t * Q - G * t'' * r x - i * c.E 0 * r x - z x
theorem aux_sym_216 (w : aux_sym_3199.auxDef_375) (h : y ∈ aux_sym_8060 L) (aux_sym_4077 : Function.Injective r) (aux_sym_8370 : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x)
    {A S : aux_sym_5046 m ℝ} {ω : aux_sym_5046 n ℝ} (ar : ∀ x, A * r x = r x * A) (aux_sym_7273 : ∀ x, r (ω *ᵥ x) = A * A * r x) (aux_sym_5193 : ω * aux_sym_2332 L y = aux_sym_2332 L y * ω)
    (ae : A * E = E * A) (aux_sym_2758 : E * E = E) (k : ∀ P, P * A = A * P → (∀ x, P * r x = r x * P) → P * E = E * P ∧
      (E * P = 0 → P = 0) ∧ ((∀ x, r x * P = 0) → P = 0)) (a0 : ∀ v, A *ᵥ v = 0 → v = 0) (s1 : Sᵀ = S)
    (s2 : ∀ x, (r x)ᵀ * S = -(S * r (aux_sym_2332 L y *ᵥ x))) (aux_sym_7098 : Aᵀ * S = -(S * A)) (aux_sym_9858 : ∀ v, E *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ S *ᵥ v) :
    S.PosDef := by
  have sg : ∀ Q T : aux_sym_5046 m ℝ, Q.PosDef → Tᵀ * Q = Q * T → T * A = A * T → (∀ x, T * r x = r x * T) →
      (∀ (μ : ℝ) v, E *ᵥ v = v → v ≠ 0 → T *ᵥ v = μ • v → 0 < μ) → (Q * T).PosDef := fun Q T q t1 t2 aux_sym_9222 aux_sym_8421 => by
    obtain ⟨c⟩ := aux_nonempty_lem_25 q t1
    have := c.pos id fun μ e => by
      obtain ⟨u, u0, g⟩ := c.aux_sym_7358 μ e
      obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := k _ (aux_eq_lem_13231 c t2 μ) fun x => aux_eq_lem_13231 c (aux_sym_9222 x) μ
      obtain ⟨v, d⟩ := not_forall.1 fun z => u0 (by rw [← c.aux_eq_lem_14386 g, aux_sym_5555 (ext_iff_mulVec.2 z), zero_mulVec])
      refine aux_sym_8421 μ _ (by rw [mulVec_mulVec, ← mul_assoc, aux_sym_2758]) (zero_mulVec v ▸ d) ?_
      rw [← aux_sym_5336, ← mulVec_mulVec]; exact c.aux_eq_lem_5794 μ _
    rwa [c.id] at this
  obtain ⟨G, g1, g2⟩ := aux_decl_282 w h aux_sym_4077 aux_sym_8370
  obtain ⟨Q, aux_sym_1323, i, i'⟩ : ∃ Q : aux_sym_5046 m ℝ, Q.PosDef ∧ G * Q = 1 ∧ Q * G = 1 := ⟨G⁻¹, g1.inv,
    mul_nonsing_inv G ((isUnit_iff_isUnit_det G).1 g1.isUnit), nonsing_inv_mul G ((isUnit_iff_isUnit_det G).1 g1.isUnit)⟩
  have aux_sym_1492 : ∀ x, (r x)ᵀ * Q = -(Q * r (aux_sym_2332 L y *ᵥ x)) := fun x => by
    linear_combination (norm := noncomm_ring) Q * g2 x * Q - i' * (r x)ᵀ * Q - Q * r (aux_sym_2332 L y *ᵥ x) * i
  have inv := aux_eq_zero_lem_1708 h ar (fun P u v => (k P u v).2.2) aux_sym_1323 i aux_sym_1492
  have a2 : A * A * G = G * (Aᵀ * Aᵀ) := sub_eq_zero.1 (ext_iff_mulVec.2 fun v => (inv _ fun x => by
    have t := g2 (ω *ᵥ aux_sym_2332 L y *ᵥ x)
    have t' := g2 (aux_sym_2332 L y *ᵥ x)
    rw [mulVec_mulVec _ _ ω, ← aux_sym_5193, ← mulVec_mulVec, aux_decl_268 h, aux_sym_7273, aux_sym_7273, transpose_mul, transpose_mul] at t
    rw [aux_decl_268 h] at t'
    rw [mulVec_mulVec, show r x * (A * A * G - G * (Aᵀ * Aᵀ)) = 0 by
      linear_combination (norm := noncomm_ring) t - t' * (Aᵀ * Aᵀ) - ar x * A * G - A * ar x * G, zero_mulVec]).trans (zero_mulVec v).symm)
  have a3 : Aᵀ * Aᵀ * Q = Q * (A * A) := by
    linear_combination (norm := noncomm_ring) -(Q * a2 * Q) - i' * Aᵀ * Aᵀ * Q + Q * A * A * i
  have p1 := (sg Q (-(A * A)) aux_sym_1323 (by rw [transpose_neg, transpose_mul, neg_mul, a3, mul_neg]) (by noncomm_ring) (fun x => by
    linear_combination (norm := noncomm_ring) -(A * ar x) - ar x * A) fun μ v e d g => by
      have := aux_sym_9858 (A *ᵥ v) (by rw [mulVec_mulVec, ← ae, ← mulVec_mulVec, e]) (mt (a0 v) d)
      rw [← vecMul_transpose A v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, aux_sym_7098, neg_mul, mul_assoc,
        ← mul_neg, ← mulVec_mulVec, g, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
      exact (mul_pos_iff_of_pos_right (aux_sym_9858 v e d)).1 this).add_posSemidef (aux_sym_1323.posSemidef.conjTranspose_mul_mul_same A)
  rw [conjTranspose_eq_transpose_of_trivial] at p1
  have p2 : ∀ x, (r x)ᵀ * (Q * -(A * A) + Aᵀ * Q * A) = -((Q * -(A * A) + Aᵀ * Q * A) * r (aux_sym_2332 L y *ᵥ x)) := fun x => by
    have t := congrArg transpose (ar x)
    have t' := ar (aux_sym_2332 L y *ᵥ x)
    rw [transpose_mul, transpose_mul] at t
    linear_combination (norm := noncomm_ring) -(aux_sym_1492 x * A * A) + t * Q * A + Aᵀ * aux_sym_1492 x * A - Q * A * t' - Q * t' * A + Aᵀ * Q * t'
  have aux_sym_838 : Aᵀ * (Q * -(A * A) + Aᵀ * Q * A) = -((Q * -(A * A) + Aᵀ * Q * A) * A) := by
    linear_combination (norm := noncomm_ring) a3 * A
  generalize Q * -(A * A) + Aᵀ * Q * A = R at *
  obtain ⟨T, rfl⟩ : ∃ T, S = R * T := ⟨R⁻¹ * S, (mul_nonsing_inv_cancel_left R S ((isUnit_iff_isUnit_det R).1 p1.isUnit)).symm⟩
  have aux_sym_2364 : Rᵀ = R := p1.1
  refine sg R T p1 (by rw [← s1, transpose_mul, aux_sym_2364]) (p1.isUnit.mul_left_cancel (by
    linear_combination (norm := noncomm_ring) aux_sym_7098 - aux_sym_838 * T)) (fun x => p1.isUnit.mul_left_cancel (by
    rw [← aux_decl_268 h x]; linear_combination (norm := noncomm_ring) s2 (aux_sym_2332 L y *ᵥ x) - p2 (aux_sym_2332 L y *ᵥ x) * T)) fun μ v e d g => ?_
  have := aux_sym_9858 v e d
  rw [← mulVec_mulVec, g, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_right (p1.dotProduct_mulVec_pos d)).1 this

theorem aux_sym_233 (w : aux_sym_3199.auxDef_375) : aux_sym_6529.auxDef_2938 := by
  rintro D m ρ ψ a y z t e ⟨cut, ⟨pr, a0⟩, aux_sym_947, -, -, sub⟩
  have h := aux_sym_10142 cut.aux_sym_10990.2.2.2
  obtain ⟨c1, -, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327, ω, aux_sym_6317, aux_sym_4986, -⟩ := pr.cm
  obtain ⟨-, -, -, aux_sym_7635, -, aux_sym_4725, aux_sym_5959⟩ := pr.inv 0
  have ty := (cut.inv 0).2.2.2
  obtain ⟨t1, t2⟩ := pr.two 0 y cut.aux_sym_10990.2.2.2 ty
  obtain ⟨⟨k, aux_sym_9724⟩, e0⟩ : (∃ k, ρ k ≠ 0) ∧ e 0 ≠ 0 := by
    obtain ⟨H, φ, c, y', t', -, -, s⟩ := sub 0
    obtain ⟨H', φ', c', e', s1, s2, -, aux_sym_7098⟩ := s 0
    have := mt (aux_sym_7098.aux_sym_3817.2.2.2 (aux_sym_135 H'.y₀)) fun z => s1.hom.1.1 (aux_injective_lem_170 z)
    exact ⟨not_forall.1 fun z => this (by simp [aux_sym_10278.aux_sym_4416, aux_sym_10278.aux_sym_9701, z]), fun z => this (by rw [← s2, z]; simp [aux_sym_10278.aux_sym_9701])⟩
  let F := (Rat.castHom ℝ).mapMatrix (m := Fin m)
  have aux_sym_9622 : ∀ M : aux_sym_5046 m ℚ, F Mᵀ = (F M)ᵀ := fun _ => rfl
  obtain ⟨r, hr⟩ : ∃ r : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_5046 m ℝ, ∀ x, r x = ∑ k, x k • aux_sym_1372 (ρ k) :=
    ⟨Fintype.linearCombination ℝ fun k => aux_sym_1372 (ρ k), fun _ => rfl⟩
  have r1 : ∀ k, r (Pi.single k 1) = F (ρ k) := fun k => by simp [hr, Pi.single_apply]; rfl
  have ex : ∀ f g : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_5046 m ℝ, (∀ k, f (Pi.single k 1) = g (Pi.single k 1)) → ∀ x, f x = g x := fun f g e =>
    LinearMap.congr_fun ((Pi.basisFun ℝ _).ext fun k => by rw [Pi.basisFun_apply, e])
  have h_step_26823 : ∀ (φ : ℝ →ₗ[ℚ] ℚ) x, (r x).map φ = ∑ k, (φ ∘ x) k • ρ k := fun φ x => Matrix.ext fun u v => by
    simp only [hr, aux_sym_1372, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, mul_comm (x _), ← Rat.smul_def, map_smul,
      Function.comp, mul_comm (ρ _ _ _)]
  have aux_sym_8370 : ∀ x z, r (ad D.L ℝ x *ᵥ z) = r x * r z - r z * r x := fun x z => by
    rw [hr, hr, hr]
    refine aux_sym_4242 _ (fun i j => ?_) x z
    change F _ * F _ - F _ * F _ = _
    rw [← map_mul, ← map_mul, ← map_sub, (pr.lie i j).1]
    ext; simp [F, aux_sym_1372, Matrix.sum_apply]
  have aux_sym_4077 : Function.Injective r := (injective_iff_map_eq_zero r).2 fun x z => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1
    fun φ => congrFun (((cut.aux_sym_10990.1.2 (LinearMap.ker (Fintype.linearCombination ℚ ρ)) fun u v (g : ∑ k, v k • ρ k = 0) =>
      (aux_sym_4242 ρ (fun i j => (pr.lie i j).1) u v).trans (by simp [g])).resolve_right fun g => aux_sym_9724 (by
        simpa using g.ge (Submodule.mem_top (x := Pi.single k 1)))).le (x := φ ∘ x) ((h_step_26823 φ x).symm.trans (by simp [z]))) i
  have ar : ∀ x, F a * r x = r x * F a := ex (LinearMap.mulLeft ℝ _ ∘ₗ r) (LinearMap.mulRight ℝ _ ∘ₗ r) fun k =>
    show F a * r _ = r _ * F a by rw [r1, ← map_mul, ← map_mul, (pr.lie k k).2.2]
  have h_step_17660 : ∀ x, (r x)ᵀ * F ψ = -(F ψ * r x) := ex (LinearMap.mulRight ℝ _ ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap ∘ₗ r)
    (-(LinearMap.mulLeft ℝ _ ∘ₗ r)) fun k => show (r _)ᵀ * F ψ = -(F ψ * r _) by
      rw [r1, ← aux_sym_9622, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left (pr.lie k k).2.1]
  have h_step_14709 : (F a)ᵀ * F ψ = -(F ψ * F a) := by rw [← aux_sym_9622, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left aux_sym_10146]
  have h_step_42832 : (F ψ)ᵀ = -F ψ := by rw [← aux_sym_9622, c1, map_neg]
  have ae : F a * F (e 0) = F (e 0) * F a := by rw [← map_mul, ← map_mul, aux_sym_4725]
  have key : ∀ P, P * F a = F a * P → (∀ x, P * r x = r x * P) → P * F (e 0) = F (e 0) * P ∧ (F (e 0) * P = 0 → P = 0) ∧
      ((∀ x, r x * P = 0) → P = 0) := fun P p1 p2 => by
    have s := fun φ : ℝ →ₗ[ℚ] ℚ => aux_sym_947 (P.map φ) ((aux_lem_14866 φ a P).2.symm.trans ((congrArg (·.map φ) p1).trans (aux_lem_14866 φ a P).1)) fun i =>
      (aux_lem_14866 φ _ P).2.symm.trans ((congrArg (·.map φ) (r1 i ▸ p2 _ : P * F (ρ i) = F (ρ i) * P)).trans (aux_lem_14866 φ _ P).1)
    have u : ∀ f, f ≠ 0 → F f * P = 0 → P = 0 := fun f d g => eq_of_linear_map_lem_18 fun φ => (aux_sym_4696 aux_sym_10046 (s φ) d ((aux_lem_14866 φ f P).1.symm.trans
      ((congrArg (·.map φ) g).trans (Matrix.map_zero _ φ.map_zero)))).trans (Matrix.map_zero _ φ.map_zero).symm
    exact ⟨eq_of_linear_map_lem_18 fun φ => (aux_lem_14866 φ _ P).2.trans ((Algebra.commute_of_mem_adjoin_singleton_of_commute (s φ) aux_sym_4725.symm).symm.eq.trans
      (aux_lem_14866 φ _ P).1.symm), u _ e0, fun g => u _ aux_sym_9724 (r1 k ▸ g _)⟩
  have zc : ∀ M, M * F a = F a * M → M * z = z * M := fun M => Algebra.commute_of_mem_adjoin_singleton_of_commute aux_sym_6327
  have ye : r y * F (e 0) = F (e 0) * r y := eq_of_linear_map_lem_18 fun φ => (aux_lem_14866 φ _ _).2.trans (Eq.trans (by
    rw [h_step_26823]; exact (aux_sym_5959 _).1 ((eq_of_matrix_linear_map_lem_13 φ _ y).symm.trans (congrArg _ ty))) (aux_lem_14866 φ _ _).1.symm)
  rw [aux_sym_6529.AuxNs11, ← hr] 
  rw [← hr] at t1 t2
  change _ * F _ = -F _ at t1
  change ∀ v, F _ *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (F ψ * _) *ᵥ v at t2
  change zᵀ * F ψ + F ψ * z = 0 at aux_sym_4544
  change (F ψ * _).PosDef
  have aux_sym_7167 : ∀ M, M * r y = r y * M → M * F a = F a * M → M * ((2 : ℝ) • r y + z) = ((2 : ℝ) • r y + z) * M := fun M u v => by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, u, zc M v]
  have aux_sym_4350 := exp_eq_lem_29 (r := r) (j := (2 : ℝ) • r y + z) h fun x => by
    rw [aux_sym_8370, add_mul, mul_add, zc _ (ar x).symm, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  have aux_sym_725 : F ψ * -((π / 2) • ((2 : ℝ) • r y + z)) = ((π / 2) • ((2 : ℝ) • r y + z))ᵀ * F ψ := by
    rw [transpose_smul, transpose_add, transpose_smul, smul_mul_assoc, add_mul, smul_mul_assoc, h_step_17660, eq_neg_of_add_eq_zero_left aux_sym_4544,
      mul_neg, mul_smul_comm, mul_add, mul_smul_comm]; module
  have aux_sym_641 := aux_sym_7167 _ ye.symm ae.symm
  have ja := aux_sym_7167 _ (ar y) rfl
  generalize (2 : ℝ) • r y + z = j at *
  have x1 := exp_eq_lem_10 (j := j) (E := F (e 0)) (by rw [← mul_assoc, ← sq, t1])
  have aux_sym_9368 := exp_eq_of_matrix_lem_4 aux_sym_725
  have aux_sym_9616 := exp_eq_of_matrix_lem_4 (φ := F a) (M := (π / 2) • j) (N := (π / 2) • j) (by rw [mul_smul_comm, smul_mul_assoc, ja])
  have aux_sym_647 := exp_eq_lem_88 ((π / 2) • j)
  rw [exp_transpose] at aux_sym_9368
  generalize exp ((π / 2) • j) = C, exp (-((π / 2) • j)) = C' at *
  have aux_sym_3929 : ∀ x, C * r x = r (aux_sym_2332 D.L y *ᵥ x) * C := fun x => by rw [← aux_sym_4350 x, ← mul_assoc, ← mul_assoc, aux_sym_647, one_mul]
  have aux_sym_3541 : C * F (e 0) = j * F (e 0) := by linear_combination (norm := noncomm_ring) aux_sym_647 * j * F (e 0) - C * x1
  obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := key (C * C + 1) (by linear_combination (norm := noncomm_ring) -(C * aux_sym_9616) - aux_sym_9616 * C) fun x => by
    rw [add_mul, mul_add, mul_assoc, aux_sym_3929, ← mul_assoc, aux_sym_3929, aux_decl_268 h, mul_assoc, mul_one, one_mul]
  have aux_sym_3114 := aux_sym_5555 (aux_sym_5336.symm.trans (by linear_combination (norm := noncomm_ring) C * aux_sym_3541 - C * aux_sym_641 + aux_sym_3541 * j + j * aux_sym_641 + t1))
  refine aux_sym_216 w h aux_sym_4077 aux_sym_8370 (ω := aux_sym_4062 ω) ar (ex (r ∘ₗ (aux_sym_4062 ω).mulVecLin) (LinearMap.mulLeft ℝ _ ∘ₗ r) fun k =>
    show r (aux_sym_4062 ω *ᵥ _) = F a * F a * r _ from ?_) ?_ ae (by rw [← map_mul, aux_sym_7635]) key (fun v g => ?_) ?_ (fun x => ?_) ?_ fun v g d => ?_
  · rw [r1, ← map_mul, ← map_mul, ← aux_sym_4986, mulVec_single_one, hr]
    ext; simp [F, aux_sym_1372, aux_sym_4062, Matrix.sum_apply]
  · have : Commute (aux_sym_4062 ω) (ad D.L ℝ y) := LinearMap.congr_fun ((Pi.basisFun ℝ _).ext (f₁ := LinearMap.mulLeft ℝ (aux_sym_4062 ω) ∘ₗ aux_sym_5248 D.L ℝ)
      (f₂ := LinearMap.mulRight ℝ (aux_sym_4062 ω) ∘ₗ aux_sym_5248 D.L ℝ) fun k => show aux_sym_4062 ω * ad D.L ℝ _ = ad D.L ℝ _ * aux_sym_4062 ω by
        rw [show Pi.basisFun ℝ _ k = aux_sym_8218 (Pi.single k 1) from funext fun i => by by_cases g : i = k <;> simp [aux_sym_8218, g], aux_eq_lem_11692, ← aux_eq_lem_15563,
          ← aux_eq_lem_15563, aux_sym_6317]) y
    exact (Commute.one_right _).add_right ((this.pow_right 2).smul_right 2)
  · refine eq_zero_of_mulVec_eq_zero (fun g => a0 ?_) g
    obtain ⟨u, u0, g⟩ := exists_vecMul_eq_zero_iff.2 (Rat.cast_eq_zero.1 (((Rat.castHom ℝ).map_det a).trans g))
    obtain ⟨i, d⟩ := Function.ne_iff.1 u0
    exact aux_sym_4696 aux_sym_10046 (Algebra.self_mem_adjoin_singleton ℚ a) (f := of fun _ => u) (fun z => d (congrFun₂ z i i))
      (Matrix.ext fun _ => congrFun g)
  · rw [transpose_mul, h_step_42832]
    linear_combination (norm := noncomm_ring) aux_sym_9368 - F ψ * aux_sym_3114 * C' + F ψ * C * aux_sym_647
  · rw [mul_assoc, aux_sym_3929, aux_decl_268 h, ← mul_assoc, h_step_17660, neg_mul, mul_assoc]
  · rw [← mul_assoc, h_step_14709, neg_mul, mul_assoc, aux_sym_9616, mul_assoc]
  · have := t2 v g d
    rwa [← mulVec_mulVec, ← congrArg (j *ᵥ ·) g, mulVec_mulVec v j, ← aux_sym_3541, ← mulVec_mulVec, g, mulVec_mulVec] at this

end aux_sym_6671.LT.A.aux_sym_123
