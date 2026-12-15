import Proofs.ArtinGalois.E7ConvexMeasureEq
import Proofs.LinearRecurrence.KMatrixLinearNs2194

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.PolynomialRingsNs606 PureShimura.E PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module NumberField Polynomial
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978)
open PureShimura.LT.A.K (CoreArithmeticNs4008 submodule_mem_lem_198 linear_recurrence_le_lem_38 linear_recurrence_iff_lem_40 linear_recurrence_iff_lem_2)
open W (IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
open Algebra (adjoin)
section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {h v : IsPolynomialRingsEqPred490 n K} {p : ℤ → Prop} {g g' A M : CoreArithmeticNs1920 n K}
theorem abs_mem_lem_156 (i : g * g' = 1) (m : M ∈ adjoin K {A}) : g * M * g' ∈ adjoin K {g * A * g'} := by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (m ▸ rfl)
  | algebraMap c => rw [← Algebra.commutes, mul_assoc _ g, i, mul_one]; exact Subalgebra.algebraMap_mem _ c
  | add a b _ _ p q => rw [mul_add, add_mul]; exact add_mem p q
  | mul a b _ _ p q =>
    have := mul_mem p q
    rwa [mul_assoc (g * a), ← mul_assoc g', ← mul_assoc g', mul_eq_one_comm.1 i, one_mul, ← mul_assoc (g * a), mul_assoc g a] at this
variable [CharZero K]
theorem prod_eq_zero_lem_12 : v ∈ CoreArithmeticNs4008 L h p ↔ ∃ s : Finset ℤ, (∀ i ∈ s, p i) ∧ aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ v = 0 := by
  have e : ∀ (i : ℤ) w, aeval (ad L K h) (X - C i : ℤ[X]) *ᵥ w = ad L K h *ᵥ w - (i : K) • w := fun i w => by
    rw [map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
  have d : ∀ s t : Finset ℤ, s ⊆ t → ∀ w, aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ w = 0 →
      aeval (ad L K h) (∏ i ∈ t, (X - C i) : ℤ[X]) *ᵥ w = 0 := fun s t u w z => by
    rw [← Finset.prod_sdiff u, map_mul, ← mulVec_mulVec, z, mulVec_zero]
  refine ⟨linear_recurrence_le_lem_38 ⟨⟨⟨{v | ∃ s : Finset ℤ, (∀ i ∈ s, p i) ∧ aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ v = 0},
    fun ⟨s, a, b⟩ ⟨t, a', b'⟩ => ⟨s ∪ t, fun i u => (Finset.mem_union.1 u).elim (a i) (a' i), by
      rw [mulVec_add, d _ _ Finset.subset_union_left _ b, d _ _ Finset.subset_union_right _ b', add_zero]⟩⟩, ∅, by simp, mulVec_zero _⟩,
    fun c _ ⟨s, a, b⟩ => ⟨s, a, by rw [mulVec_smul, b, smul_zero]⟩⟩ fun i u w z => ⟨{i}, by simpa using u, by
      rw [Finset.prod_singleton, e, z, sub_self]⟩, ?_⟩
  rintro ⟨s, a, b⟩
  refine linear_recurrence_iff_lem_40 a ?_
  clear a
  induction s using Finset.induction_on generalizing v with
  | empty =>
    rw [Finset.prod_empty, map_one, one_mulVec] at b
    exact b ▸ zero_mem _
  | insert i s u ih =>
    rw [Finset.prod_insert u, mul_comm, map_mul, ← mulVec_mulVec] at b
    obtain ⟨w, m, q⟩ := linear_recurrence_le_lem_38 ((CoreArithmeticNs4008 L h (· ∈ s)).map (aeval (ad L K h) (X - C i : ℤ[X])).mulVecLin) (fun j r w z =>
      ⟨((j : K) - i)⁻¹ • w, Submodule.smul_mem _ _ (submodule_mem_lem_198 r z), by
        rw [map_smul, mulVecLin_apply, e, z, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 fun q => u ((Int.cast_injective (α := K) q : j = i) ▸ r))]⟩) (ih b)
    rw [← sub_add_cancel v w]
    refine add_mem (submodule_mem_lem_198 (Finset.mem_insert_self i s) (sub_eq_zero.1 ?_)) (linear_recurrence_iff_lem_40 (fun _ => Finset.mem_insert_of_mem) m)
    rw [← e, mulVec_sub, ← q, mulVecLin_apply, sub_self]
theorem matrix_linear_eq_zero_lem_488 (a : v ∈ wt L h 0) (b : v ∈ CoreArithmeticNs4008 L h (· > 0)) : v = 0 := by
  obtain ⟨M, -, q⟩ := LT.A.K.matrix_linear_iff_of_submodule_lem_24 L h (· = 0)
  have e1 := linear_recurrence_le_lem_38 ⊥ (fun i k => absurd k.2 k.1.ne') (q _ v b).1
  have e2 := linear_recurrence_le_lem_38 ⊥ (fun i k => absurd k.1 k.2) (q (· = 0) v (submodule_mem_lem_198 rfl (End.mem_eigenspace_iff.1 a))).2
  rwa [(Submodule.mem_bot K).1 e1, sub_zero] at e2
omit [CharZero K] in
theorem sqrt_norm_le_lem_4 : v ∈ wt L h 0 ↔ ad L K h *ᵥ v = 0 := End.mem_eigenspace_iff.trans (by simp)
variable {D : PolynomialRingsNs280} (𝔱 : MatrixLinearNs1520 D.n) (K)
def artinGaloisDef_970 : Subalgebra K (CoreArithmeticNs1920 D.n K) := adjoin K (ad D.L K '' (polynomialRingsDef_1212 K '' (𝔱 : Set _)))
variable {𝔱 K} {M N : CoreArithmeticNs1920 D.n K}
theorem submodule_mem_lem_278 {b} (m : b ∈ Submodule.span K (polynomialRingsDef_1212 K '' (𝔱 : Set _))) : ad D.L K b ∈ artinGaloisDef_970 K 𝔱 :=
  Algebra.span_le_adjoin _ _ (Submodule.apply_mem_span_image_of_mem_span (matrixDef_478 D.L K) m)
theorem abs_mem_lem_346 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (m : M ∈ artinGaloisDef_970 K 𝔱) : M.map f ∈ artinGaloisDef_970 K' 𝔱 := by
  induction m using Algebra.adjoin_induction with
  | mem g m =>
    obtain ⟨_, ⟨t, u, rfl⟩, rfl⟩ := m
    exact Algebra.subset_adjoin ⟨_, ⟨t, u, rfl⟩, by rw [matrix_sum_eq_lem_132, linear_recurrence_mem_lem_10]⟩
  | algebraMap c =>
    rw [show (algebraMap K (CoreArithmeticNs1920 D.n K) c).map f = algebraMap K' _ (f c) from diagonal_map (map_zero f)]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ p q => rw [Matrix.map_add _ (map_add f)]; exact add_mem p q
  | mul a b _ _ p q => rw [Matrix.map_mul]; exact mul_mem p q
theorem matrix_linear_mem_lem_2206 (c : D.cen 𝔱 = 𝔱) (m : M ∈ artinGaloisDef_970 K 𝔱) (m' : N ∈ artinGaloisDef_970 K 𝔱) : Commute M N := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute m' fun _ ⟨_, ⟨t, u, e⟩, e'⟩ =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute m fun _ ⟨_, ⟨t', u', f⟩, f'⟩ => sub_eq_zero.1 ?_).symm
  rw [← e', ← e, ← f', ← f, ← matrix_linear_eq_lem_4996, matrix_eq_lem_2538, matrix_linear_eq_of_matrix_lem_294, matrix_linear_iff_lem_1120.1 (c.ge u') t u, matrix_eq_lem_2538, sum_eq_zero_lem_176, matrix_sum_eq_zero_lem_10]
theorem matrix_linear_eq_lem_6894 (re : MatrixLinearNs986) {x} (p : D.ConvexMeasureNs1540 𝔱 x) (c : D.cen 𝔱 = 𝔱) (m : M ∈ artinGaloisDef_970 K 𝔱) (a : Lie.MatrixLinearNs34 D.L M) (o : IsOfFinOrder M)
    (τ : K ≃+* ℂ) (i j) : star (τ (M i j)) = τ (M i j) := by
  have m' := abs_mem_lem_346 τ.toRingHom m
  have a' := matrix_prime_eq_lem_6 τ.toRingHom a
  refine congrFun₂ (re _ D.L x (connectedComponentIn_subset _ _ p.1) _ (MatrixLinearNs2814.matrix_linear_mem_lem_2370 a'.2 (matrix_linear_eq_lem_110 a').1) (matrix_linear_mem_lem_2206 c m' ?_)
    (matrix_linear_mem_lem_2206 c m' (abs_mem_lem_346 (starRingEnd ℂ) m')) (τ.toRingHom.mapMatrix.toMonoidHom.isOfFinOrder o)) i j
  rw [matrix_eq_lem_400]
  exact abs_mem_lem_346 Complex.ofRealHom (submodule_mem_lem_278 p.2.2)
theorem matrix_linear_eq_lem_12748 (re : MatrixLinearNs986) (c : M ∈ coeff_eq_lem_6 D.L K) (d : M * M = M) (τ : K ≃+* ℂ) (i j) : star (τ (M i j)) = τ (M i j) := by
  have c' := sub_mem (one_mem _) (add_mem (coeff_mem_lem_224 τ.toRingHom c) (coeff_mem_lem_224 τ.toRingHom c))
  have d' : M.map τ.toRingHom * M.map τ.toRingHom = M.map τ.toRingHom := by rw [← Matrix.map_mul, d]
  have q : ∀ s, s = 1 - (M.map τ.toRingHom + M.map τ.toRingHom) → s * s = 1 := fun s e => by
    simp only [e, mul_sub, sub_mul, mul_add, add_mul, d', mul_one, one_mul]
    abel
  have := congrFun₂ (re _ D.L _ D.mem _ (mvpoly_poly_coeff_eq_lem_76 fun u v => by
    rw [mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, matrix_linear_mem_lem_1862 c', mulVec_mulVec v, q _ rfl, one_mulVec])
    (mvpoly_poly_eq_lem_914.1 c' _) (matrix_linear_eq_lem_2360 D.mem c' (coeff_mem_lem_224 (starRingEnd ℂ) c')) (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, (sq _).trans (q _ rfl)⟩)) i j
  simp only [map_apply, Matrix.sub_apply, Matrix.add_apply, star_sub, star_add, one_apply, apply_ite star, star_one, star_zero,
    sub_right_inj] at this
  rw [← two_mul, ← two_mul] at this
  exact mul_left_cancel₀ two_ne_zero this
end
variable {F : Type} [Field F] [NumberField F] {D₀ D : PolynomialRingsNs280} {l : ℕ} [Fact l.Prime] {ι : MatrixLinearNs898 D₀ D} {ω : F →+* CoreArithmeticNs1920 D.n ℚ} {e : CoreArithmeticNs1920 D₀.n F}
  {P : CombinatoricsGraphNs978 D₀.n D.n F} {i : F →+* IsAbsIffPred30 l} {ε : CoreArithmeticNs1920 D.n ℚ_[l]} {a b : IsPolynomialRingsEqPred490 D.n ℚ_[l]} {p : ℤ → Prop}
namespace CoreArithmeticInjNs2
variable (h : CoreArithmeticInjNs2 ι ω e P)
include h
theorem ev (Q : ℤ[X]) : ∀ b, core_arithmetic_ne_zero_lem_632 P i (aeval (ad D.L ℚ_[l] a) Q *ᵥ b) = aeval (ad D₀.L _ (core_arithmetic_ne_zero_lem_632 P i a)) Q *ᵥ core_arithmetic_ne_zero_lem_632 P i b := by
  induction Q using Polynomial.induction_on with
  | C c =>
    intro b
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_zsmul]
  | add p q u v => exact fun b => by rw [map_add, map_add, add_mulVec, map_add, u, v, add_mulVec]
  | monomial k c u =>
    intro b
    rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, u, h.matrix_linear_le_of_matrix_lem_2, mulVec_mulVec]
theorem matrix_linear_eq_zero_lem_184 (m : b ∈ CoreArithmeticNs4008 D.L a p) : core_arithmetic_ne_zero_lem_632 P i b ∈ CoreArithmeticNs4008 D₀.L (core_arithmetic_ne_zero_lem_632 P i a) p :=
  prod_eq_zero_lem_12.2 ((prod_eq_zero_lem_12.1 m).imp fun _ q => ⟨q.1, (h.ev _ b).symm.trans ((congrArg (core_arithmetic_ne_zero_lem_632 P i) q.2).trans (map_zero _))⟩)
theorem wittWittMvpolyDef_10 (t : ArtinGaloisNs1958 P i ε) (u : ε *ᵥ b = b) {Q : ℤ[X]} (z : aeval (ad D₀.L _ (core_arithmetic_ne_zero_lem_632 P i a)) Q *ᵥ core_arithmetic_ne_zero_lem_632 P i b = 0) :
    aeval (ad D.L ℚ_[l] a) Q *ᵥ b = 0 := by
  have := (t.ker _).1 ((h.ev Q b).trans z)
  rwa [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℤ _) (mvpoly_poly_eq_lem_914.1 t.c a)).eq,
    ← mulVec_mulVec, u] at this
theorem matrix_linear_mem_lem_2168 (t : ArtinGaloisNs1958 P i ε) (u : ε *ᵥ b = b) (m : core_arithmetic_ne_zero_lem_632 P i b ∈ CoreArithmeticNs4008 D₀.L (core_arithmetic_ne_zero_lem_632 P i a) p) : b ∈ CoreArithmeticNs4008 D.L a p :=
  prod_eq_zero_lem_12.2 ((prod_eq_zero_lem_12.1 m).imp fun _ q => ⟨q.1, h.wittWittMvpolyDef_10 t u q.2⟩)
theorem submodule_eq_lem_444 (t : ArtinGaloisNs1958 P i ε) (u : ε *ᵥ a = a) (m : abs_exists_lem D₀.L (core_arithmetic_ne_zero_lem_632 P i a) = ⊤) : abs_exists_lem D.L a = ⊤ := Submodule.eq_top_iff'.2 fun b => by
  rw [← add_sub_cancel (ε *ᵥ b) b, linear_recurrence_iff_lem_2]
  refine add_mem (h.matrix_linear_mem_lem_2168 t (by rw [mulVec_mulVec, t.id]) (linear_recurrence_iff_lem_2.1 (m.ge trivial))) (LT.A.K.submodule_mem_lem_292 trivial ?_)
  rw [mulVec_sub, ← linear_recurrence_ne_lem_2 t.c, u, sub_self]
theorem witt_subspace_exists_lem_2 (t : ArtinGaloisNs1958 P i ε) (u : ε *ᵥ a = a) (m : IsNilpotent (ad D₀.L _ (core_arithmetic_ne_zero_lem_632 P i a))) : IsNilpotent (ad D.L ℚ_[l] a) :=
  m.elim fun k q => ⟨k + 1, ext_iff_mulVec.2 fun b => by
    have := h.wittWittMvpolyDef_10 (a := a) (Q := X ^ k) t (show ε *ᵥ ad D.L _ a *ᵥ b = _ by rw [matrix_eq_lem_2606 t.c, ← linear_recurrence_ne_lem_2 t.c, u]) (by
      rw [aeval_X_pow, q, zero_mulVec])
    rwa [aeval_X_pow, mulVec_mulVec, ← pow_succ, ← zero_mulVec b] at this⟩
theorem computable_exists_lem_16 (x : MatrixLinearNs312 ι) {g} (u : g ∈ mvpolyPolyDef_42 D₀.L ℚ_[l]) : ∀ b, core_arithmetic_ne_zero_lem_632 P i (x.ex _ g *ᵥ b) = g.map (abelian_heights_le_lem_112 l) *ᵥ core_arithmetic_ne_zero_lem_632 P i b :=
  x.top (V := LinearMap.eqLocus (core_arithmetic_ne_zero_lem_632 P i ∘ₗ (x.ex _ g).mulVecLin) ((g.map (abelian_heights_le_lem_112 l)).mulVecLin.restrictScalars ℚ_[l] ∘ₗ core_arithmetic_ne_zero_lem_632 P i))
    fun X c b => show core_arithmetic_ne_zero_lem_632 P i (x.ex _ g *ᵥ _) = g.map (abelian_heights_le_lem_112 l) *ᵥ core_arithmetic_ne_zero_lem_632 P i _ by
      rw [mulVec_mulVec, polynomial_rings_iff_lem_98.1 (x.matrix_mem_lem_200 u) _ (matrix_linear_mem_lem_1180 c), ← mulVec_mulVec, mulVec_mulVec b, x.matrix_mem_lem_270 u, ← mulVec_mulVec]
      obtain ⟨f, rfl⟩ := h.cen.ge (mvpoly_poly_eq_lem_914.1 c)
      rw [h.core_arithmetic_eq_lem_16174, h.core_arithmetic_eq_lem_16174, h.coreArithmeticDef_34, h.coreArithmeticDef_34, mulVec_smul, sum_eq_lem_322, mulVec_mulVec, mulVec_mulVec, polynomial_rings_iff_lem_98.1 (matrix_mem_lem_156 (abelian_heights_le_lem_112 l) u) _ h.mvpoly_poly_eq_lem_1066.1]
omit [Fact l.Prime] in
theorem IsMatrixMatrixExistsPred12 {s : CoreArithmeticNs1920 D₀.n F} (c : s * e = e * s) (a : MatrixLinearNs2814 D₀.L s) (o : IsOfFinOrder s) {𝔱 : MatrixLinearNs1520 D₀.n} {x} (p : D₀.ConvexMeasureNs1540 𝔱 x)
    (f : ∀ b ∈ 𝔱, s *ᵥ polynomialRingsDef_1212 F b = polynomialRingsDef_1212 F b) : ∃ t, P * mvpolyPolyMvpolyDef_106 F t = s * P ∧ D.Hom D t ∧ IsOfFinOrder t ∧ t ∈ mvpolyPolyDef_42 D.L ℚ ∧
      ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b := by
  obtain ⟨t, q⟩ := h.lt.matrix_eq_lem_888 (s * P)
  rw [← Matrix.mul_assoc, ← c, Matrix.mul_assoc, h.lt.polynomial_rings_exists_lem] at q
  obtain ⟨N, MatrixLinearNs996, o⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  have o' : t ^ N = 1 := h.lt.matrix_exists_lem_128 (by
    rw [matrix_eq_lem_1778, Matrix.mul_one, ← Matrix.one_mul P, ← o, Matrix.mul_assoc, o, Matrix.one_mul, ← o]
    clear o MatrixLinearNs996
    induction N with
    | zero => rw [pow_zero, pow_zero, matrix_eq_lem_1778, Matrix.mul_one, Matrix.one_mul]
    | succ N ih => rw [pow_succ, matrix_eq_lem_2100, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, q, pow_succ, Matrix.mul_assoc])
  have f' : ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b := fun b u => h.lt.matrix_eq_lem_410 (by
    rw [← matrix_linear_eq_of_matrix_lem_294, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, q, mulVec_mulVec, Matrix.mul_assoc, mulVec_mulVec, h.io, c, ← mulVec_mulVec, f b u])
  obtain ⟨X, complexAnalyticDef_134⟩ := h.complexAnalyticDef_134
  have m := complexAnalyticDef_134.2.2.2.1 x p.1
  refine ⟨t, q, polynomial_rings_eq_of_mvpoly_poly_lem_664 (fun z => h.lt.matrix_exists_lem_128 ?_) ((mul_pow_sub_one MatrixLinearNs996.ne' t).trans o') m ?_, isOfFinOrder_iff_pow_eq_one.2 ⟨N, MatrixLinearNs996, o'⟩,
    matrix_linear_iff_lem_962.2 fun X c => h.lt.matrix_exists_lem_128 ?_, f'⟩
  · rw [matrix_eq_lem_2100, matrix_eq_lem_2100, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, ← matrix_eq_lem_2538, ← matrix_eq_lem_2538, h.logHeightFinrankDef_2, Matrix.mul_assoc, h.logHeightFinrankDef_2, Matrix.mul_assoc, q,
      ← Matrix.mul_assoc, a, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, mulVec_mulVec, q, Matrix.mul_assoc]
  · rwa [← matrix_linear_eq_of_matrix_lem_776, show coreArithmeticDef_224 (t * ι) x = coreArithmeticDef_224 ι x from (submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 (t * ι)).mulVecLin (submoduleMatrixMatrixDef_2 ι).mulVecLin)).2
      (fun b u => (matrix_eq_lem_1592 _ b).trans ((congrArg matrix_linear_prop_of_prime_lem_26 ((mulVec_mulVec _ _ _).symm.trans (f' b u))).trans (matrix_eq_lem_1592 _ b).symm)) p.2.2]
  · obtain ⟨f, rfl⟩ := h.cen.ge c
    rw [matrix_eq_lem_2100, matrix_eq_lem_2100, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, h.om, Matrix.mul_assoc, h.om, Matrix.smul_mul, q, Matrix.mul_smul]
theorem prod_mem_of_submodule_lem_12 (t : ArtinGaloisNs1958 P i ε) {h₁ : IsPolynomialRingsEqPred490 D₀.n (IsAbsIffPred30 l)} {s : Finset (IsPolynomialRingsEqPred490 D₀.n (IsAbsIffPred30 l))} (f : abs_exists_lem D₀.L h₁ = ⊤)
    (u : ∀ w ∈ insert h₁ (s : Set _), ∃ b, ε *ᵥ b = b ∧ core_arithmetic_ne_zero_lem_632 P i b = w)
    (v : ∀ a ∈ s, abs_exists_lem D₀.L a = ⊤ ∧ ∀ b, Lie.matrix_linear_le_of_matrix_lem_2 D₀.L _ h₁ b = 0 → Lie.matrix_linear_le_of_matrix_lem_2 D₀.L _ a b = 0)
    (w : ∀ b ∈ LinearMap.range (e.map i).mulVecLin, Lie.matrix_linear_le_of_matrix_lem_2 D₀.L _ h₁ b = 0 → b ∈ Submodule.span (IsAbsIffPred30 l) (s : Set _)) : ConvexMeasureNs1308 D ε := by
  obtain ⟨a, a1, rfl⟩ := u h₁ (.inl rfl)
  have z : ∀ b, Lie.matrix_linear_le_of_matrix_lem_2 D.L _ a b = 0 → Lie.matrix_linear_le_of_matrix_lem_2 D₀.L _ (core_arithmetic_ne_zero_lem_632 P i a) (core_arithmetic_ne_zero_lem_632 P i b) = 0 := fun b q =>
    (h.matrix_linear_le_of_matrix_lem_2 a b).symm.trans ((congrArg _ q).trans (map_zero _))
  refine ⟨a, a1, h.submodule_eq_lem_444 t a1 f, fun b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 => mvpoly_poly_eq_lem_1986 ▸ h.sum_eq_lem_20 t (fun f v m => ?_) (Submodule.span_mono (fun c m => ?_) (w _ ⟨_, h.combinatorics_graph_eq_lem_5482 b⟩ (z b polynomial_rings_eq_lem_4406)))⟩
  · rw [← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ m
    rintro _ ⟨X, c, s, s1, s2, witt_subspace_eq_lem_2272, rfl⟩
    exact Submodule.subset_span ⟨_, mvpoly_poly_eq_lem_914.1 (mul_mem (h.core_arithmetic_eq_lem_3926 f) (mvpoly_poly_eq_lem_914.2 c)), s, s1, s2, witt_subspace_eq_lem_2272, (mulVec_mulVec _ _ _).trans
      (congrArg (· *ᵥ s) (matrix_eq_lem_2100 _ _).symm)⟩
  · obtain ⟨c, c1, rfl⟩ := u c (.inr m)
    have k : ∀ b, Lie.matrix_linear_le_of_matrix_lem_2 D.L _ a b = 0 → Lie.matrix_linear_le_of_matrix_lem_2 D.L _ c b = 0 := fun b q => by
      have := (t.ker _).1 ((h.matrix_linear_le_of_matrix_lem_2 c b).trans ((v _ m).2 _ (z b q)))
      rwa [matrix_eq_lem_2606 t.c, ← linear_recurrence_ne_lem_2 t.c, c1] at this
    exact ⟨c, Submodule.subset_span ⟨1, mvpoly_poly_eq_lem_914.1 (one_mem _), c, h.submodule_eq_lem_444 t c1 (v _ m).1, LT.A.K.linear_recurrence_eq_zero_lem_76 (k a (matrix_linear_eq_zero_lem_986 a)), k,
      ((congrArg (· *ᵥ c) matrix_eq_lem_1778).trans (one_mulVec c)).symm⟩, rfl⟩
end CoreArithmeticInjNs2
end PureShimura.E7
