import Proofs.MatrixLinear.LTPrime224
import Proofs.MatrixLinear.LTacStep18
import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT
open Matrix Complex PureShimura.L PureShimura.Lie Module Polynomial
open scoped ComplexOrder
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {J y : IsPolynomialRingsEqPred490 n ℝ} {E : IntermediateField ℚ ℂ} {x z : IsPolynomialRingsEqPred490 n ℂ} {l : ℂ}

def matrixLinearDef_828 (n : ℕ) : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 n ℂ := (Algebra.linearMap ℚ ℂ).compLeft _
theorem matrix_linear_eq_lem_13454 (t : IsPolynomialRingsEqPred490 n ℚ) : ad L ℂ (matrixLinearDef_828 n t) = (ad L ℚ t).map (algebraMap ℚ ℂ) := submodule_matrix_mem_lem t
theorem matrix_linear_eq_lem_12662 (t u : IsPolynomialRingsEqPred490 n ℚ) : matrixLinearDef_828 n (ad L ℚ t *ᵥ u) = ad L ℂ (matrixLinearDef_828 n t) *ᵥ matrixLinearDef_828 n u :=
  matrix_linear_eq_lem_13454 (L := L) t ▸ funext fun i => (algebraMap ℚ ℂ).map_mulVec _ u i
theorem matrix_linear_eq_lem_13572 (t : IsPolynomialRingsEqPred490 n ℚ) : matrixLinearDef_828 n t = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 t) := funext fun _ => (ofReal_ratCast _).symm
section
variable (σ : ℂ ≃+* ℂ)
theorem matrix_eq_lem_910 (x z : IsPolynomialRingsEqPred490 n ℂ) : σ ∘ (ad L ℂ x *ᵥ z) = ad L ℂ (σ ∘ x) *ᵥ σ ∘ z := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem matrix_linear_eq_lem_13994 (c : ℂ) (x : IsPolynomialRingsEqPred490 n ℂ) : σ ∘ (c • x) = σ c • σ ∘ x := funext fun _ => map_mul σ _ _
theorem matrix_linear_eq_lem_2016 (t : IsPolynomialRingsEqPred490 n ℚ) : σ ∘ matrixLinearDef_828 n t = matrixLinearDef_828 n t := funext fun _ => map_ratCast σ _
theorem core_arithmetic_eq_lem_12940 (x : IsPolynomialRingsEqPred490 n ℂ) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem combinatorics_graph_ne_lem_46 (h : x ≠ 0) : σ ∘ x ≠ 0 := fun e => h (funext fun i => (map_eq_zero σ).1 (congrFun e i))
theorem matrix_linear_mem_lem_1770 (h : ad L ℂ (σ.symm ∘ x) *ᵥ z = l • z) : ad L ℂ x *ᵥ σ ∘ z = σ l • σ ∘ z := by
  rw [← matrix_linear_eq_lem_13994, ← h, matrix_eq_lem_910, core_arithmetic_eq_lem_12940]
end
theorem matrix_mem_lem_234 (h : ∀ k, x k ∈ E) (i j : Fin n) : ad L ℂ x i j ∈ E := by
  rw [ad, Matrix.sum_apply]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem E _)
theorem sum_exists_lem_160 (h : ∀ k, x k ∈ E) (h' : ∀ k, z k ∈ E) (i : Fin n) : (ad L ℂ x *ᵥ z) i ∈ E :=
  show ∑ k, ad L ℂ x i k * z k ∈ E from sum_mem fun k _ => mul_mem (matrix_mem_lem_234 h i k) (h' k)
theorem IsSubmoduleMatrixMatrixIffPred (h : x ≠ 0) : ∃ z : IsPolynomialRingsEqPred490 n ℂ, z ≠ 0 ∧ (∀ k, z k ∈ E) ∧ ∀ A : CoreArithmeticNs1920 n ℂ, (∀ i j, A i j ∈ E) → A *ᵥ x = 0 → A *ᵥ z = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  obtain ⟨φ, e⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff E _).1 hk)
  refine ⟨fun k => φ (x k), fun q => e (Subtype.ext (congrFun q k)), fun k => (φ (x k)).2, fun A a q => funext fun i => ?_⟩
  have := congrFun (matrix_linear_eq_lem_12494 φ (of fun i j => ⟨A i j, a i j⟩) x) i
  exact ((algebraMap E ℂ).map_mulVec _ _ i).symm.trans ((congrArg _ (this.symm.trans ((congrArg φ (congrFun q i)).trans
    φ.map_zero))).trans (map_zero _))
theorem mvpolyPolySumDef_28 (h : y ∈ matrix_linear_nonempty_lem_12 L) {t : IsPolynomialRingsEqPred490 n ℝ} (c : ad L ℝ y *ᵥ t = 0) : (x ≠ 0 → ad L ℂ (mvpoly_poly_eq_lem_10 t) *ᵥ x = l • x → star l = -l) ∧
    (ad L ℂ (mvpoly_poly_eq_lem_10 t) *ᵥ ad L ℂ (mvpoly_poly_eq_lem_10 t) *ᵥ x = 0 → ad L ℂ (mvpoly_poly_eq_lem_10 t) *ᵥ x = 0) := by
  have a := matrix_linear_eq_lem_8440 h.1 t
  rw [show matrixDef_210 L y *ᵥ t = t by rw [matrixDef_210, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, c, mulVec_zero, smul_zero, add_zero,
    one_mulVec]] at a
  have b := congrArg ofRealHom.mapMatrix (show (ad L ℝ t)ᵀ * -(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y) = -(-(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y) * ad L ℝ t) by
    linear_combination (norm := noncomm_ring) -(matrix_linear_eq_lem_290 t * matrixDef_210 L y) - matrix_linear_mem_lem_2370 L ℝ * a)
  have q : (ofRealHom.mapMatrix (-(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y))).PosDef := artin_galois_lt_lem_414 h.2
  rw [map_mul, map_neg _ (_ * ad L ℝ t), map_mul _ _ (ad L ℝ t), show ofRealHom.mapMatrix (ad L ℝ t) = _ from (matrix_eq_lem_400 t).symm,
    show ofRealHom.mapMatrix (ad L ℝ t)ᵀ = (ad L ℂ (mvpoly_poly_eq_lem_10 t))ᴴ from matrix_eq_lem_400 t ▸ Matrix.ext fun _ _ => (conj_ofReal _).symm] at b
  generalize ofRealHom.mapMatrix (-(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y)) = Q, ad L ℂ (mvpoly_poly_eq_lem_10 t) = A at b q ⊢
  have k : ∀ v, star (A *ᵥ x) ⬝ᵥ Q *ᵥ v = -(star x ⬝ᵥ Q *ᵥ A *ᵥ v) := fun v => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, b, neg_mulVec, dotProduct_neg, mulVec_mulVec]
  refine ⟨fun d e => mul_right_cancel₀ (q.dotProduct_mulVec_pos d).ne' ?_, fun e => by_contra fun d =>
    (q.dotProduct_mulVec_pos d).ne' (by rw [k, e, mulVec_zero, dotProduct_zero, neg_zero])⟩
  simpa only [e, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, neg_mul] using k x
theorem norm_le_of_matrix_abs_lem_2 (h : y ∈ matrix_linear_nonempty_lem_12 L) (d : x ≠ 0) (e : ad L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ x = l • x) : ∃ m : ℤ, |m| ≤ 1 ∧ l = I * m := by
  have := congrArg (· *ᵥ x) (matrix_linear_eq_lem_2648 h)
  simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at this
  have k : l * ((l - I) * (l + I)) = 0 := by linear_combination smul_left_injective ℂ d this - l * I_mul_I
  rcases mul_eq_zero.1 k with k | k
  · exact ⟨0, by simp, by simpa using k⟩
  rcases mul_eq_zero.1 k with k | k
  exacts [⟨1, by simp, by simpa [sub_eq_zero] using k⟩, ⟨-1, by simp, by simpa [add_eq_zero_iff_eq_neg] using k⟩]
theorem matrix_linear_iff_lem_452 {P : ℚ[X]} (d : P ≠ 0) (i : aeval I P = 0) (h : ∀ l : ℂ, aeval l P = 0 → star l = -l) :
    ∃ E, CombinatoricsGraphNs366 E ∧ ∀ l : ℂ, aeval l P = 0 → l ∈ E := by
  have m := fun (l : ℂ) k => IntermediateField.subset_adjoin ℚ _ ((mem_rootSet_of_ne (a := l) d).2 k)
  refine ⟨_, ⟨IntermediateField.finiteDimensional_adjoin fun l k => IsAlgebraic.isIntegral ⟨P, d, (mem_rootSet_of_ne d).1 k⟩,
    ⟨I, m I i, by simp⟩, fun σ a k => ?_⟩, m⟩
  induction k using IntermediateField.adjoin_induction with
  | mem a k =>
    replace k := (mem_rootSet_of_ne d).1 k
    have : aeval (σ a) P = 0 := (aeval_algHom_apply σ.toRingHom.toRatAlgHom a P).trans (by rw [k, map_zero])
    exact ⟨m _ this, by rw [h _ k, h _ this, map_neg]⟩
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
theorem ev (t : IsPolynomialRingsEqPred490 n ℚ) : aeval l (ad L ℚ t).charpoly = 0 ↔ ∃ x, x ≠ 0 ∧ ad L ℂ (matrixLinearDef_828 n t) *ᵥ x = l • x := by
  rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly, ← exists_mulVec_eq_zero_iff, matrix_linear_eq_lem_13454]
  simp only [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec, eq_comm]
theorem matrix_linear_iff_lem_918 (abs_subset_lem : F.IsAbsMemPred16) (h : J ∈ matrix_linear_nonempty_lem_12 L) : ∃ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∃ a : MatrixLinearNs1520 n, y ∈ matrixLinearDef_666 a ∧ ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0 := by
  let D : PolynomialRingsNs280 := ⟨n, L, J, h⟩
  obtain ⟨y, -, hy, cm⟩ := closure_nonempty_iff.1 ⟨J, (abs_subset_lem D).2.2 ⊤ J
    ⟨mem_connectedComponentIn h, fun _ _ _ _ => trivial, matrix_linear_mem_lem_2534⟩⟩
  obtain ⟨a, ⟨a1, a2⟩, a3⟩ := (wellFounded_gt (α := MatrixLinearNs1520 n)).has_min {a | y ∈ matrixLinearDef_666 a ∧ ∀ x ∈ a, ∀ z ∈ a, ad L ℚ x *ᵥ z = 0}
    ⟨D.submoduleDef_14 y, (matrix_linear_eq_lem_13516 hy).2.2, fun x u z v => cm.le (Submodule.subset_span ⟨x, u, z, v, rfl⟩)⟩
  refine ⟨y, hy, a, a1, fun z => ⟨fun u x v => a2 x v z u, fun k => (le_sup_left.eq_of_not_lt (a3 (a ⊔ ℚ ∙ z)
    ⟨matrix_linear_iff_lem_238.2 le_sup_left a1, fun x u w v => ?_⟩)).ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))⟩⟩
  obtain ⟨x, p, _, u', rfl⟩ := Submodule.mem_sup.1 u
  obtain ⟨w, q, _, v', rfl⟩ := Submodule.mem_sup.1 v
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 u'
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 v'
  simp [matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, matrix_linear_eq_zero_lem_986, matrix_eq_lem_1910 z w, k x p, k w q, a2 x p w q]
theorem polynomial_rings_eq_lem_2386 (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) [FiniteDimensional ℚ E] (d : x ≠ 0) (h : ∀ k, x k ∈ E) {W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)}
    (w : ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W) : ∃ t, t ≠ 0 ∧ matrixLinearDef_828 n t ∈ W := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 d
  have e := fun k => trace_eq_sum_embeddings ℂ (K := ℚ) (x := (⟨_, div_mem (h k) (h j)⟩ : E))
  have : Nonempty (E →ₐ[ℚ] ℂ) := ⟨E.val⟩
  refine ⟨fun k => Algebra.trace ℚ E ⟨_, div_mem (h k) (h j)⟩, fun q => ?_, Set.mem_of_eq_of_mem
    (funext fun k => (e k).trans (Finset.sum_apply k _ fun (τ : E →ₐ[ℚ] ℂ) k => τ ⟨_, div_mem (h k) (h j)⟩).symm)
    (sum_mem fun τ _ => ?_)⟩
  · have := (e j).symm.trans (congrArg _ (congrFun q j))
    rw [show (⟨_, div_mem (h j) (h j)⟩ : E) = 1 from Subtype.ext (div_self hj)] at this
    simp [finrank_pos.ne'] at this
  · obtain ⟨σ, s⟩ := (aut E.toSubfield (finBasis ℚ E).equivFun.injective.countable).1 τ.toRingHom
    exact Set.mem_of_eq_of_mem (funext fun k => (s ⟨_, div_mem (h k) (h j)⟩).symm.trans
      ((map_div₀ σ _ _).trans (div_eq_inv_mul _ _))) (W.smul_mem (σ (x j))⁻¹ (w σ))
theorem matrix_linear_ne_zero_of_submodule_lem_14 (h : y ∈ matrix_linear_nonempty_lem_12 L) {a : MatrixLinearNs1520 n} (a1 : y ∈ matrixLinearDef_666 a) (a2 : ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0) :
    ∃ (H : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)) (E : IntermediateField ℚ ℂ), CombinatoricsGraphNs366 E ∧ mvpoly_poly_eq_lem_10 y ∈ H ∧ (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ H, σ ∘ x ∈ H) ∧
      (∀ x ∈ H, ∀ z ∈ H, ad L ℂ x *ᵥ z = 0) ∧ (∀ z, (∀ x ∈ H, ad L ℂ x *ᵥ ad L ℂ x *ᵥ z = 0) → z ∈ H) ∧
      ∀ (β : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] ℂ) z, z ≠ 0 → (∀ x ∈ H, ad L ℂ x *ᵥ z = β x • z) → ∃ w : IsPolynomialRingsEqPred490 n ℂ, w ≠ 0 ∧ (∀ k, w k ∈ E) ∧
        ∀ x ∈ H, ad L ℂ x *ᵥ w = β x • w ∧ ad L ℂ x *ᵥ star w = -β x • star w := by
  have hc : ∀ x, x ∈ Submodule.span ℂ (matrixLinearDef_828 n '' a) ↔ ∀ t ∈ a, ad L ℂ (matrixLinearDef_828 n t) *ᵥ x = 0 := fun x =>
    (matrix_linear_mem_of_submodule_lem_112 (R := ℂ)).trans ⟨fun k t u => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      congrFun ((matrix_linear_eq_lem_13454 t ▸ matrix_linear_eq_lem_12494 φ _ x :).trans ((a2 _).1 (k φ) t u)) i, fun k φ => (a2 _).2 fun t u => by
      rw [← matrix_linear_eq_lem_12494, ← matrix_linear_eq_lem_13454, k t u]; exact funext fun _ => φ.map_zero⟩
  have lin : ∀ (β : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] ℂ) z, (∀ t ∈ a, ad L ℂ (matrixLinearDef_828 n t) *ᵥ z = β (matrixLinearDef_828 n t) • z) →
      ∀ x ∈ Submodule.span ℂ (matrixLinearDef_828 n '' a), ad L ℂ x *ᵥ z = β x • z := fun β z k x u => (matrix_eq_lem_1910 x z).trans
    ((Submodule.span_le (p := LinearMap.eqLocus (-(ad L ℂ z).mulVecLin) (β.smulRight z))).2
      (Set.image_subset_iff.2 fun t v => (matrix_eq_lem_1910 _ z).symm.trans (k t v)) u)
  have ty : ∀ t ∈ a, ad L ℝ (matrix_linear_prop_of_prime_lem_26 t) *ᵥ y = 0 := fun t u => matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (fun x v => by
    rw [matrix_linear_eq_lem_6016, (a2 x).1 v t u]; exact funext fun _ => Rat.cast_zero) y a1
  have sk := fun t u x l => mvpolyPolySumDef_28 (x := x) (l := l) h ((matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← matrix_linear_eq_lem_13572] at sk
  obtain ⟨T, rfl⟩ := IsNoetherian.noetherian a
  obtain ⟨E, cm, m⟩ := matrix_linear_iff_lem_452 (P := (X ^ 2 + C 1) * ∏ t ∈ T, (ad L ℚ t).charpoly) ((monic_X_pow_add_C _ two_ne_zero).mul
    (monic_prod_of_monic _ _ fun t _ => charpoly_monic _)).ne_zero (by simp) fun l k => by
      rw [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at k
      obtain k | ⟨t, u, k⟩ := k
      · obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (show l ^ 2 = I ^ 2 by simpa [add_eq_zero_iff_eq_neg] using k) <;> simp
      · obtain ⟨x, d, e⟩ := (ev t).1 k
        exact (sk t (Submodule.subset_span u) x l).1 d e
  refine ⟨_, E, cm, (hc _).2 fun t u => by rw [matrix_linear_eq_lem_13572, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, ty t u]; exact funext fun _ => ofReal_zero,
    fun σ x u => (hc _).2 fun t v => by rw [← matrix_linear_eq_lem_2016 σ, ← matrix_eq_lem_910, (hc x).1 u t v]; exact funext fun _ => map_zero σ,
    fun x u z v => (lin 0 z (fun t k => ((hc z).1 v t k).trans (zero_smul ℂ z).symm) x u).trans (zero_smul ℂ z),
    fun z k => (hc z).2 fun t u => (sk t u z 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩)), fun β z d k => ?_⟩
  replace k := fun t u => k _ (Submodule.subset_span ⟨t, u, rfl⟩)
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := IsSubmoduleMatrixMatrixIffPred (E := E) d
  replace complexAnalyticDef_128 : ∀ t ∈ Submodule.span ℚ (T : Set (IsPolynomialRingsEqPred490 n ℚ)), ad L ℂ (matrixLinearDef_828 n t) *ᵥ w = β (matrixLinearDef_828 n t) • w := fun t u => by
    have : β (matrixLinearDef_828 n t) ∈ E := (Submodule.span_le (p := E.toSubalgebra.toSubmodule.comap (β.restrictScalars ℚ ∘ₗ matrixLinearDef_828 n))).2
      (fun t v => m _ (by
        rw [map_mul, map_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero v ((ev t).2 ⟨z, d, k t (Submodule.subset_span v)⟩)))) u
    have := complexAnalyticDef_128 (ad L ℂ (matrixLinearDef_828 n t) - diagonal fun _ => β (matrixLinearDef_828 n t)) (fun i j => sub_mem (matrix_mem_lem_234 (fun _ => E.algebraMap_mem _) i j)
      (by rw [diagonal_apply]; split_ifs; exacts [this, zero_mem E])) (by rw [sub_mulVec, diagonal_const_mulVec, k t u, sub_self])
    rwa [sub_mulVec, diagonal_const_mulVec, sub_eq_zero] at this
  exact ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, fun x u => ⟨lin β w complexAnalyticDef_128 x u, lin (-β) _ (fun t v => (matrix_linear_mem_lem_1770 starRingAut ((matrix_linear_eq_lem_2016 _ t).symm ▸ complexAnalyticDef_128 t v)).trans
    (congrArg (· • star w) ((sk t v w _).1 abelianHeightsDef_260 (complexAnalyticDef_128 t v)))) x u⟩⟩

theorem core_arithmetic_eq_lem_13896 (abs_subset_lem : F.IsAbsMemPred16) (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) : IsMatrixLinearExistsPred480 := fun n L J h convex_measure_eq_lem_564 => by
  obtain ⟨y, hy, a, a1, a2⟩ := matrix_linear_iff_lem_918 abs_subset_lem h
  have p : y ∈ matrix_linear_nonempty_lem_12 L := connectedComponentIn_subset _ _ hy
  obtain ⟨H, E, cm, h1, h2, h3, h4, h5⟩ := matrix_linear_ne_zero_of_submodule_lem_14 p a1 a2
  obtain ⟨r, A, e, f, α, S, matrix_linear_le_lem_378, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (e f : Fin r → IsPolynomialRingsEqPred490 n ℂ)
      (α : Fin r → IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] ℂ) (s : Set (IsPolynomialRingsEqPred490 n ℂ)), (CombinatoricsGraphAlgNs A ∧ 0 < r) ∧
      (∀ i, e i ≠ 0 ∧ e i ∈ s ∧ ad L ℂ (e i) *ᵥ f i ∈ H ∧ (∀ x ∈ H, ad L ℂ x *ᵥ e i = α i x • e i) ∧
        (∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = α i x • y) → ∃ c : ℂ, c • e i = y) ∧
        ∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = -α i x • y) → ∃ c : ℂ, c • f i = y) ∧
      (∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ (i ≠ j → ad L ℂ (e i) *ᵥ f j = 0)) ∧
      (∀ x, ∀ y ∈ s, ad L ℂ x *ᵥ y ∈ s) ∧ (∀ W, Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → s ⊆ W) ∧
      ∀ v, ComplexAnalyticNs2 A v → ∃ y : IsPolynomialRingsEqPred490 n ℂ, y ≠ 0 ∧ ∀ x ∈ H, ad L ℂ x *ᵥ y = (∑ k, v k * α k x) • y := by
    letI := primeDef_224 L ℂ; letI := la L ℂ
    have := matrix_linear_eq_lem_12496 L ℂ h
    have := Fin.pos_iff_nonempty.1 convex_measure_eq_lem_564.1
    exact matrix_exists_lem_70 (H := ⟨H, fun u v => Set.mem_of_eq_of_mem (h3 _ u _ v) (zero_mem H)⟩) h3 h4
  choose w abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 using fun i => h5 _ _ (g1 i).1 (g1 i).2.2.2.1
  choose s hs using fun i => (g1 i).2.2.2.2.1 _ fun x u => (complexAnalyticDef_128 i x u).1
  choose c hc using fun i => (g1 i).2.2.2.2.2 _ fun x u => (complexAnalyticDef_128 i x u).2
  have s0 : ∀ i, s i ≠ 0 := fun i => left_ne_zero_of_smul (hs i ▸ abelianHeightsDef_260 i)
  have c0 : ∀ i, c i ≠ 0 := fun i => left_ne_zero_of_smul (hc i ▸ star_ne_zero.2 (abelianHeightsDef_260 i))
  have mvpoly_poly_eq_lem_1986 : ∀ i j, ad L ℂ (w i) *ᵥ (s j)⁻¹ • f j = (s i / s j) • ad L ℂ (e i) *ᵥ f j := fun i j => by
    rw [← hs, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, smul_smul, div_eq_mul_inv]
  have polynomial_rings_eq_lem_4406 : ∀ i, ad L ℂ (w i) *ᵥ (s i)⁻¹ • f i = ad L ℂ (e i) *ᵥ f i := fun i => by rw [mvpoly_poly_eq_lem_1986, div_self (s0 i), one_smul]
  have polynomial_rings_eq_lem_3516 : ∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ w i = A i j • w i := fun i j => by
    rw [← hs, mulVec_smul, (g2 i j).1, smul_comm]
  have polynomial_rings_exists_lem_690 : ∀ i, star (w i) = (c i * s i) • (s i)⁻¹ • f i := fun i => by rw [mul_smul, smul_inv_smul₀ (s0 i), hc]
  have absDef_436 := fun (σ : ℂ ≃+* ℂ) i => matrix_linear_mem_lem_1770 σ (complexAnalyticDef_128 i _ (h2 σ.symm _ h1)).1
  choose μ _ hμ using fun σ i => norm_le_of_matrix_abs_lem_2 p (combinatorics_graph_ne_lem_46 σ (abelianHeightsDef_260 i)) (absDef_436 σ i)
  have artin_galois_le_lem_2234 : ∀ W, Sub L W → (∀ i, w i ∈ W ∧ (s i)⁻¹ • f i ∈ W) → S ⊆ W := fun W u v => artin_galois_eq_lem_10278 W u fun i =>
    ⟨(W.smul_mem_iff (s0 i)).1 (hs i ▸ (v i).1), (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (v i).2⟩
  refine ⟨y, hy, E, r, A, cm, ⟨w, fun i => (s i)⁻¹ • f i, fun i => c i * s i, μ, matrix_linear_le_lem_378, fun i => ⟨abelianHeightsDef_260 i, fun k => ⟨complexAnalyticDef_38 i k, ?_⟩, polynomial_rings_exists_lem_690 i⟩,
    fun i j => ⟨(congrArg (ad L ℂ · *ᵥ _) (polynomial_rings_eq_lem_4406 j)).trans (polynomial_rings_eq_lem_3516 i j), fun d => (mvpoly_poly_eq_lem_1986 i j).trans (smul_eq_zero_of_right _ ((g2 i j).2 d))⟩,
    fun σ i => hμ σ i ▸ absDef_436 σ i, fun σ i j => h3 _ (h2 σ _ ((polynomial_rings_eq_lem_4406 i).symm ▸ (g1 i).2.2.1 :)) _ ((polynomial_rings_eq_lem_4406 j).symm ▸ (g1 j).2.2.1 :),
    ⟨⟨fun _ _ _ _ => matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial, fun _ _ => matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial⟩, fun W u => ?_⟩,
    fun W u v σ i j => ?_⟩, fun σ v k => ?_⟩
  · have st : ∀ k, star (w i) k ∈ E := fun k => (cm.2.2 starRingAut _ (complexAnalyticDef_38 i k)).1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (abelianHeightsDef_260 i)
    have := div_mem (sum_exists_lem_160 (L := L) (sum_exists_lem_160 (L := L) (complexAnalyticDef_38 i) st) (complexAnalyticDef_38 i) j) (add_mem (complexAnalyticDef_38 i j) (complexAnalyticDef_38 i j))
    rw [polynomial_rings_exists_lem_690, mulVec_smul, polynomial_rings_eq_lem_4406, matrix_linear_eq_zero_lem_1314, smul_mulVec, polynomial_rings_eq_lem_3516, matrix_linear_le_lem_378.1.two, two_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ (add_self_eq_zero.not.2 hj)] at this
    have := div_mem (st k) this
    rwa [polynomial_rings_exists_lem_690, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (mul_ne_zero (c0 i) (s0 i))] at this
  · let V := Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, ∃ x ∈ S, z = σ ∘ x}
    have le : V ≤ W := Submodule.span_le.2 fun _ ⟨σ, x, m, q⟩ => q ▸ artin_galois_le_lem_2234 ⟨⟨⟨{x | ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W}, fun a b σ =>
      Set.mem_of_eq_of_mem (funext fun _ => map_add σ _ _) (add_mem (a σ) (b σ))⟩, fun σ => Set.mem_of_eq_of_mem
      (funext fun _ => map_zero σ) W.zero_mem⟩, fun c x a σ => matrix_linear_eq_lem_13994 σ c x ▸ W.smul_mem _ (a σ)⟩
      (fun x a z b σ => Set.mem_of_eq_of_mem (matrix_eq_lem_910 σ x z) (u.1 _ (a σ) _ (b σ))) (fun i => ⟨fun σ => u.2 σ i,
        (Submodule.smul_mem_iff _ (mul_ne_zero (c0 i) (s0 i))).1 (polynomial_rings_exists_lem_690 i ▸ fun σ => u.2 (starRingAut.trans σ) i)⟩) m σ
    have := cm.1
    obtain ⟨t, t0, t1⟩ := polynomial_rings_eq_lem_2386 aut (abelianHeightsDef_260 ⟨0, matrix_linear_le_lem_378.2⟩) (complexAnalyticDef_38 _) (W := V) fun σ => by
      rw [← hs, matrix_linear_eq_lem_13994]; exact V.smul_mem _ (Submodule.subset_span ⟨σ, _, (g1 _).2.1, rfl⟩)
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun x _ => le (((convex_measure_eq_lem_564.2 ((V.restrictScalars ℚ).comap (matrixLinearDef_828 n))
      fun x z m => ?_).resolve_left fun q => t0 (q.le t1)).ge (Submodule.mem_top (x := x))))
    change matrixLinearDef_828 n (ad L ℚ x *ᵥ z) ∈ V
    rw [matrix_linear_eq_lem_12662]
    refine (Submodule.span_le (p := V.comap (ad L ℂ (matrixLinearDef_828 n x)).mulVecLin)).2 ?_ m
    rintro _ ⟨σ, v, k, rfl⟩
    exact Submodule.subset_span ⟨σ, _, coreArithmeticDef_2204 (matrixLinearDef_828 n x) v k, by rw [matrix_eq_lem_910, matrix_linear_eq_lem_2016]; rfl⟩
  · rw [matrix_linear_le_of_matrix_lem_2, ← hs j, mulVec_smul]
    exact W.smul_mem _ (artin_galois_le_lem_2234 W u v (coreArithmeticDef_2204 _ _ (g1 j).2.1))
  · obtain ⟨z, z0, matrix_linear_mem_lem_1776⟩ := artin_galois_eq_lem_1364 v k
    obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := norm_le_of_matrix_abs_lem_2 p (combinatorics_graph_ne_lem_46 σ z0) (matrix_linear_mem_lem_1770 σ (matrix_linear_mem_lem_1776 _ (h2 σ.symm _ h1)))
    simp only [map_sum, map_mul, map_intCast, hμ, mul_left_comm _ I, ← Finset.mul_sum, mul_right_inj' I_ne_zero] at log_sum_prod_exists_lem
    exact (show v ⬝ᵥ μ σ = m by exact_mod_cast log_sum_prod_exists_lem) ▸ m1

end PureShimura.LT
