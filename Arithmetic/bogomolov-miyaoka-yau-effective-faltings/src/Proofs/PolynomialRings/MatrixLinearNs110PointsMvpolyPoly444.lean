import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

noncomputable section

open Set Topology Polynomial

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

open Arithmetic2.Hyperbolic (Space2 CombinatoricsGraphNs30 PolynomialRingsNs1774 mvpolyPolyDef_778 abelianHeightsDef_36 mvpolyPolyMvpolyDef_172)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

private def mvpolyPolyDef_444 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  eval₂RingHom (MvPolynomial.aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

private lemma artin_galois_eq_of_mvpoly_poly_lem_390 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyDef_778 ξ t S = mvpolyPolyDef_444 ξ t S := rfl

private lemma poly_eq_of_mvpoly_lem_124 (ξ : Fin n → K) (t : K) (c : MvPolynomial (Fin n) k) :
    mvpolyPolyDef_444 ξ t (C c) = MvPolynomial.aeval ξ c := by
  simp [mvpolyPolyDef_444]

variable [Algebra k ℂ]

private def mvpolyPolyDef_682 (p : Space2 n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  eval₂RingHom (MvPolynomial.aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

private lemma mvpoly_poly_eq_lem_2032 (p : Space2 n × ℂ) (c : MvPolynomial (Fin n) k) :
    mvpolyPolyDef_682 p (C c) = MvPolynomial.eval p.1 (MvPolynomial.map (algebraMap k ℂ) c) := by
  simp [mvpolyPolyDef_682, MvPolynomial.eval_map, MvPolynomial.aeval_def]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_148 (S : Polynomial (MvPolynomial (Fin n) k)) (p : Space2 n × ℂ) :
    abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 S) p = mvpolyPolyDef_682 p S := by
  simp only [abelianHeightsDef_36, mvpolyPolyMvpolyDef_172, mvpolyPolyDef_682, coe_eval₂RingHom, eval₂_map]
  refine congrArg (fun f => eval₂ f p.2 S) (RingHom.ext fun c => ?_)
  simp [MvPolynomial.eval_map, MvPolynomial.aeval_def]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1142 (T : Polynomial (MvPolynomial (Fin n) ℂ)) : Continuous (abelianHeightsDef_36 T) := by
  unfold abelianHeightsDef_36
  simp only [eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_974 (S : Polynomial (MvPolynomial (Fin n) k)) :
    Continuous fun p : Space2 n × ℂ => mvpolyPolyDef_682 p S := by
  exact (polynomial_rings_eq_of_mvpoly_poly_lem_1142 (mvpolyPolyMvpolyDef_172 S)).congr fun p => polynomial_rings_eq_of_mvpoly_poly_lem_148 S p

section Points

variable {R : Subalgebra k K}

private def PolynomialRingsNs1702.polynomialRingsDef_28 (φ : PolynomialRingsNs1702 R) : R →ₐ[k] ℂ := φ

private lemma PolynomialRingsNs1702.polynomial_rings_eq_lem_4206 (φ : PolynomialRingsNs1702 R) {s : K} (h : s ∈ R) : φ.val s = φ.polynomialRingsDef_28 ⟨s, h⟩ := by
  simp only [PolynomialRingsNs1702.val, h, ↓reduceDIte]
  rfl

private lemma PolynomialRingsNs1702.polynomial_rings_eq_zero_lem_18 (φ : PolynomialRingsNs1702 R) {s : K} (h : s ∉ R) : φ.val s = 0 := by
  simp only [PolynomialRingsNs1702.val, h, ↓reduceDIte]

private lemma PolynomialRingsNs1702.artin_galois_mem_lem_22 (φ : PolynomialRingsNs1702 R) {s s' : K} (hs : s ∈ R) (hs' : s' ∈ R) :
    φ.val (s + s') = φ.val s + φ.val s' := by
  rw [φ.polynomial_rings_eq_lem_4206 hs, φ.polynomial_rings_eq_lem_4206 hs', φ.polynomial_rings_eq_lem_4206 (add_mem hs hs'), ← map_add]
  rfl

private lemma PolynomialRingsNs1702.artin_galois_mem_lem_24 (φ : PolynomialRingsNs1702 R) {s s' : K} (hs : s ∈ R) (hs' : s' ∈ R) :
    φ.val (s * s') = φ.val s * φ.val s' := by
  rw [φ.polynomial_rings_eq_lem_4206 hs, φ.polynomial_rings_eq_lem_4206 hs', φ.polynomial_rings_eq_lem_4206 (mul_mem hs hs'), ← map_mul]
  rfl

private lemma PolynomialRingsNs1702.artin_galois_eq_zero_lem_8 (φ : PolynomialRingsNs1702 R) {s : K} (hs : s ∈ R) (m : ℕ) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [φ.polynomial_rings_eq_lem_4206 hs, φ.polynomial_rings_eq_lem_4206 (pow_mem hs m), ← map_pow]
  rfl

private lemma PolynomialRingsNs1702.polynomial_rings_mem_lem (φ : PolynomialRingsNs1702 R) (c : k) : φ.val (algebraMap k K c) = algebraMap k ℂ c := by
  rw [φ.polynomial_rings_eq_lem_4206 (R.algebraMap_mem c), ← φ.polynomialRingsDef_28.commutes c]
  rfl

private lemma PolynomialRingsNs1702.tensor_liouville_eq_zero_lem_2 (φ : PolynomialRingsNs1702 R) : φ.val (1 : K) = 1 := by
  simpa using φ.polynomial_rings_mem_lem 1

private lemma PolynomialRingsNs1702.artin_galois_eq_zero_lem_6 (φ : PolynomialRingsNs1702 R) : φ.val (0 : K) = 0 := by
  simpa using φ.polynomial_rings_mem_lem 0

omit [Algebra k ℂ] in
private lemma artin_galois_mem_of_mvpoly_poly_lem_90 {ξ : Fin n → K} (hξ : ∀ i, ξ i ∈ R) (c : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ξ c ∈ R := by
  have h : MvPolynomial.aeval ξ c ∈ Algebra.adjoin k (range ξ) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨c, rfl⟩
  exact Algebra.adjoin_le (range_subset_iff.2 hξ) h

private lemma PolynomialRingsNs1702.mvpoly_poly_mem_lem_304 (φ : PolynomialRingsNs1702 R) {ξ : Fin n → K} (hξ : ∀ i, ξ i ∈ R) (c : MvPolynomial (Fin n) k) :
    φ.val (MvPolynomial.aeval ξ c) = MvPolynomial.aeval (φ.suppCoeffDef ξ) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using φ.polynomial_rings_mem_lem a
  | add p q hp hq => rw [map_add, φ.artin_galois_mem_lem_22 (artin_galois_mem_of_mvpoly_poly_lem_90 hξ p) (artin_galois_mem_of_mvpoly_poly_lem_90 hξ q), hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, φ.artin_galois_mem_lem_24 (artin_galois_mem_of_mvpoly_poly_lem_90 hξ p) (artin_galois_mem_of_mvpoly_poly_lem_90 hξ _), hp, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X]
    rfl

omit [Algebra k ℂ] in
private lemma polynomial_rings_mem_of_mvpoly_poly_lem_208 {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : mvpolyPolyDef_444 ξ t S ∈ R := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a =>
    simp only [mvpolyPolyDef_444, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 hξ a) (pow_mem ht m)

private lemma PolynomialRingsNs1702.polynomial_rings_eq_of_mvpoly_poly_lem_1092 (φ : PolynomialRingsNs1702 R) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : φ.val (mvpolyPolyDef_444 ξ t S) = mvpolyPolyDef_682 (φ.suppCoeffDef ξ, φ.val t) S := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, φ.artin_galois_mem_lem_22 (polynomial_rings_mem_of_mvpoly_poly_lem_208 hξ ht p) (polynomial_rings_mem_of_mvpoly_poly_lem_208 hξ ht q), hp, hq, map_add]
  | monomial m a =>
    simp only [mvpolyPolyDef_444, mvpolyPolyDef_682, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [φ.artin_galois_mem_lem_24 (artin_galois_mem_of_mvpoly_poly_lem_90 hξ a) (pow_mem ht m), φ.artin_galois_eq_zero_lem_8 ht, φ.mvpoly_poly_mem_lem_304 hξ]

end Points

section Cover

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k}

omit [Algebra k ℂ] in
private lemma polynomial_rings_mem_lem_418 (i : Fin n) : ξ i ∈ mvpolyPolyMvpolyDef_406 ξ t Δ :=
  Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self i)))

omit [Algebra k ℂ] in
private lemma mvpoly_poly_mem_lem_176 : t ∈ mvpolyPolyMvpolyDef_406 ξ t Δ := Algebra.subset_adjoin (mem_insert _ _)

omit [Algebra k ℂ] in
private lemma mvpoly_poly_ne_zero_lem_230 : (MvPolynomial.aeval ξ Δ)⁻¹ ∈ mvpolyPolyMvpolyDef_406 ξ t Δ :=
  Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))

variable {Z : CombinatoricsGraphNs30 n}

private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) : MvPolynomial.aeval ξ Δ ≠ 0 := by
  obtain ⟨hdisc, ⟨P, hP, -, det_exists_lem_30⟩, -⟩ := IsConvexMeasureExistsPred82
  intro h0
  have hdvd : P ∣ C Δ := (det_exists_lem_30 _).1 (by rw [artin_galois_eq_of_mvpoly_poly_lem_390, poly_eq_of_mvpoly_lem_124, h0])
  have h1 : Z.eqn ∣ C Z.matrix_linear_eq_lem_10600 := by
    rw [hP, hdisc, ← Polynomial.map_C]
    exact Polynomial.map_dvd _ hdvd
  have h2 := Polynomial.natDegree_le_of_dvd h1 (Polynomial.C_ne_zero.2 Z.matrix_linear_ne_zero_lem_192)
  rw [Polynomial.natDegree_C] at h2
  exact absurd Z.degree_pos (by omega)

private lemma mvpoly_poly_eq_lem_1182 (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) {s : K} (hs : s ∈ mvpolyPolyMvpolyDef_406 ξ t Δ) :
    ∃ r : ℕ × Polynomial (MvPolynomial (Fin n) k), mvpolyPolyDef_444 ξ t r.2 = MvPolynomial.aeval ξ Δ ^ r.1 * s := by
  have hδ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 IsConvexMeasureExistsPred82
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨(0, X), by simp [mvpolyPolyDef_444]⟩
    · exact ⟨(1, 1), by simp [hδ]⟩
    · exact ⟨(0, C (MvPolynomial.X i)), by simp [mvpolyPolyDef_444]⟩
  | algebraMap c => exact ⟨(0, C (MvPolynomial.C c)), by simp [mvpolyPolyDef_444]⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨e, S⟩, hS⟩ := hx
    obtain ⟨⟨e', S'⟩, hS'⟩ := hy
    refine ⟨(e + e', C Δ ^ e' * S + C Δ ^ e * S'), ?_⟩
    simp only [map_add, map_mul, map_pow, poly_eq_of_mvpoly_lem_124] at hS hS' ⊢
    rw [hS, hS']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨⟨e, S⟩, hS⟩ := hx
    obtain ⟨⟨e', S'⟩, hS'⟩ := hy
    refine ⟨(e + e', S * S'), ?_⟩
    simp only [map_mul] at hS hS' ⊢
    rw [hS, hS']
    ring

private lemma mvpoly_poly_eq_lem_2268 (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) {s : K} (hs : s ∈ mvpolyPolyMvpolyDef_406 ξ t Δ) :
    ∀ᶠ e : ℕ in Filter.atTop, ∃ S : Polynomial (MvPolynomial (Fin n) k),
      mvpolyPolyDef_778 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s := by
  obtain ⟨⟨e₀, S⟩, hS⟩ := mvpoly_poly_eq_lem_1182 IsConvexMeasureExistsPred82 hs
  refine Filter.eventually_atTop.2 ⟨e₀, fun e he => ⟨C Δ ^ (e - e₀) * S, ?_⟩⟩
  rw [artin_galois_eq_of_mvpoly_poly_lem_390, map_mul, map_pow, poly_eq_of_mvpoly_lem_124, hS, ← mul_assoc, ← pow_add, Nat.sub_add_cancel he]

end Cover

section Lift

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : CombinatoricsGraphNs30 n}

open Classical in
private def matrixDef_224 (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) (q : Space2 n × ℂ) (s : K) : ℂ :=
  if h : s ∈ mvpolyPolyMvpolyDef_406 ξ t Δ then
    mvpolyPolyDef_682 q (Classical.choose (mvpoly_poly_eq_lem_1182 IsConvexMeasureExistsPred82 h)).2 / mvpolyPolyDef_682 q (C Δ) ^ (Classical.choose (mvpoly_poly_eq_lem_1182 IsConvexMeasureExistsPred82 h)).1
  else 0

omit [Algebra k ℂ] in
private lemma polynomial_rings_eq_zero_of_mvpoly_poly_lem_238 {s : K} {e e' : ℕ} {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (h : mvpolyPolyDef_444 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s) (h' : mvpolyPolyDef_444 ξ t S' = MvPolynomial.aeval ξ Δ ^ e' * s) :
    mvpolyPolyDef_444 ξ t (S * C Δ ^ e' - S' * C Δ ^ e) = 0 := by
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, poly_eq_of_mvpoly_lem_124, h, h']
  ring

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1300 (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) {q : Space2 n × ℂ}
    (det_exists_lem_30 : ∀ S : Polynomial (MvPolynomial (Fin n) k), mvpolyPolyDef_444 ξ t S = 0 → mvpolyPolyDef_682 q S = 0) (hd : mvpolyPolyDef_682 q (C Δ) ≠ 0) {s : K}
    (hs : s ∈ mvpolyPolyMvpolyDef_406 ξ t Δ) {e : ℕ} {S : Polynomial (MvPolynomial (Fin n) k)}
    (h : mvpolyPolyDef_444 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s) :
    matrixDef_224 IsConvexMeasureExistsPred82 q s = mvpolyPolyDef_682 q S / mvpolyPolyDef_682 q (C Δ) ^ e := by
  have hc := Classical.choose_spec (mvpoly_poly_eq_lem_1182 IsConvexMeasureExistsPred82 hs)
  simp only [matrixDef_224, hs, ↓reduceDIte]
  rw [div_eq_div_iff (pow_ne_zero _ hd) (pow_ne_zero _ hd), ← sub_eq_zero]
  have := det_exists_lem_30 _ (polynomial_rings_eq_zero_of_mvpoly_poly_lem_238 hc h)
  rwa [map_sub, map_mul, map_mul, map_pow, map_pow] at this

private def core_arithmetic_eq_lem_20738 (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) (q : Space2 n × ℂ)
    (det_exists_lem_30 : ∀ S : Polynomial (MvPolynomial (Fin n) k), mvpolyPolyDef_444 ξ t S = 0 → mvpolyPolyDef_682 q S = 0) (hd : mvpolyPolyDef_682 q (C Δ) ≠ 0) :
    mvpolyPolyMvpolyDef_406 ξ t Δ →ₐ[k] ℂ where
  toFun r := matrixDef_224 IsConvexMeasureExistsPred82 q r
  map_one' := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1300 IsConvexMeasureExistsPred82 det_exists_lem_30 hd (1 : mvpolyPolyMvpolyDef_406 ξ t Δ).2 (e := 0) (S := 1) (by simp)]
    simp
  map_mul' r r' := by
    obtain ⟨⟨e, S⟩, h⟩ := mvpoly_poly_eq_lem_1182 IsConvexMeasureExistsPred82 r.2
    obtain ⟨⟨e', S'⟩, h'⟩ := mvpoly_poly_eq_lem_1182 IsConvexMeasureExistsPred82 r'.2
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1300 IsConvexMeasureExistsPred82 det_exists_lem_30 hd r.2 h, polynomial_rings_eq_of_mvpoly_poly_lem_1300 IsConvexMeasureExistsPred82 det_exists_lem_30 hd r'.2 h',
      polynomial_rings_eq_of_mvpoly_poly_lem_1300 IsConvexMeasureExistsPred82 det_exists_lem_30 hd (r * r').2 (e := e + e') (S := S * S')
        (by simp only [map_mul, Subalgebra.coe_mul, h, h']; ring)]
    rw [map_mul, pow_add, mul_div_mul_comm]
  map_zero' := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1300 IsConvexMeasureExistsPred82 det_exists_lem_30 hd (0 : mvpolyPolyMvpolyDef_406 ξ t Δ).2 (e := 0) (S := 0) (by simp)]
    simp
  map_add' r r' := by
    obtain ⟨⟨e, S⟩, h⟩ := mvpoly_poly_eq_lem_1182 IsConvexMeasureExistsPred82 r.2
    obtain ⟨⟨e', S'⟩, h'⟩ := mvpoly_poly_eq_lem_1182 IsConvexMeasureExistsPred82 r'.2
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1300 IsConvexMeasureExistsPred82 det_exists_lem_30 hd r.2 h, polynomial_rings_eq_of_mvpoly_poly_lem_1300 IsConvexMeasureExistsPred82 det_exists_lem_30 hd r'.2 h',
      polynomial_rings_eq_of_mvpoly_poly_lem_1300 IsConvexMeasureExistsPred82 det_exists_lem_30 hd (r + r').2 (e := e + e') (S := C Δ ^ e' * S + C Δ ^ e * S')
        (by simp only [map_add, map_mul, map_pow, poly_eq_of_mvpoly_lem_124, Subalgebra.coe_add, h, h']; ring)]
    rw [map_add, map_mul, map_mul, map_pow, map_pow]
    field_simp
    ring
  commutes' c := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1300 IsConvexMeasureExistsPred82 det_exists_lem_30 hd (algebraMap k (mvpolyPolyMvpolyDef_406 ξ t Δ) c).2 (e := 0) (S := C (MvPolynomial.C c))
      (by simp [mvpolyPolyDef_444])]
    simp [mvpolyPolyDef_682]

end Lift

section Embedding

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : CombinatoricsGraphNs30 n}

private lemma PolynomialRingsNs1702.polynomial_rings_eq_of_mvpoly_poly_lem_1088 (φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ)) (S : Polynomial (MvPolynomial (Fin n) k)) :
    φ.val (mvpolyPolyDef_444 ξ t S) = mvpolyPolyDef_682 (φ.suppCoeffDef ξ, φ.val t) S :=
  φ.polynomial_rings_eq_of_mvpoly_poly_lem_1092 polynomial_rings_mem_lem_418 mvpoly_poly_mem_lem_176 S

private lemma PolynomialRingsNs1702.mvpoly_poly_eq_lem_282 (φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ)) :
    φ.val (MvPolynomial.aeval ξ Δ) = mvpolyPolyDef_682 (φ.suppCoeffDef ξ, φ.val t) (C Δ) := by
  rw [← φ.polynomial_rings_eq_of_mvpoly_poly_lem_1088, poly_eq_of_mvpoly_lem_124]

private lemma PolynomialRingsNs1702.polynomial_rings_ne_zero_lem_188 (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) (φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ)) :
    mvpolyPolyDef_682 (φ.suppCoeffDef ξ, φ.val t) (C Δ) ≠ 0 := by
  have hm : MvPolynomial.aeval ξ Δ ∈ mvpolyPolyMvpolyDef_406 ξ t Δ := artin_galois_mem_of_mvpoly_poly_lem_90 polynomial_rings_mem_lem_418 Δ
  have h := φ.artin_galois_mem_lem_24 hm mvpoly_poly_ne_zero_lem_230
  rw [mul_inv_cancel₀ (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 IsConvexMeasureExistsPred82), φ.tensor_liouville_eq_zero_lem_2, φ.mvpoly_poly_eq_lem_282] at h
  exact left_ne_zero_of_mul_eq_one h.symm

private lemma PolynomialRingsNs1702.polynomial_rings_eq_zero_of_mvpoly_poly_lem_126 (φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ)) {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : mvpolyPolyDef_444 ξ t S = 0) : mvpolyPolyDef_682 (φ.suppCoeffDef ξ, φ.val t) S = 0 := by
  rw [← φ.polynomial_rings_eq_of_mvpoly_poly_lem_1088, hS, φ.artin_galois_eq_zero_lem_6]

private lemma PolynomialRingsNs1702.polynomial_rings_eq_lem_1438 (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) (φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ)) (s : K) :
    φ.val s = matrixDef_224 IsConvexMeasureExistsPred82 (φ.suppCoeffDef ξ, φ.val t) s := by
  by_cases hs : s ∈ mvpolyPolyMvpolyDef_406 ξ t Δ
  · obtain ⟨⟨e, S⟩, h⟩ := mvpoly_poly_eq_lem_1182 IsConvexMeasureExistsPred82 hs
    have hd := φ.polynomial_rings_ne_zero_lem_188 IsConvexMeasureExistsPred82
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1300 IsConvexMeasureExistsPred82 (fun _ => φ.polynomial_rings_eq_zero_of_mvpoly_poly_lem_126) hd hs h, eq_div_iff (pow_ne_zero _ hd)]
    have h' := congrArg φ.val h
    rw [φ.polynomial_rings_eq_of_mvpoly_poly_lem_1088, φ.artin_galois_mem_lem_24 (pow_mem (artin_galois_mem_of_mvpoly_poly_lem_90 polynomial_rings_mem_lem_418 Δ) _) hs,
      φ.artin_galois_eq_zero_lem_8 (artin_galois_mem_of_mvpoly_poly_lem_90 polynomial_rings_mem_lem_418 Δ), φ.mvpoly_poly_eq_lem_282] at h'
    rw [h', mul_comm]
  · simp [matrixDef_224, hs, φ.polynomial_rings_eq_zero_lem_18 hs]

private lemma polynomial_rings_eq_lem_6942 (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) :
    IsEmbedding fun φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ) => (φ.suppCoeffDef ξ, φ.val t) := by
  let D : Set (Space2 n × ℂ) := {q | mvpolyPolyDef_682 q (C Δ) ≠ 0}
  let F : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ) → D := fun φ => ⟨(φ.suppCoeffDef ξ, φ.val t), φ.polynomial_rings_ne_zero_lem_188 IsConvexMeasureExistsPred82⟩
  let H : D → K → ℂ := fun q s => matrixDef_224 IsConvexMeasureExistsPred82 q.1 s
  have hG : (fun φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ) => fun s => φ.val s) = H ∘ F :=
    funext fun φ => funext fun s => φ.polynomial_rings_eq_lem_1438 IsConvexMeasureExistsPred82 s
  have hind : IsInducing fun φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ) => fun s => φ.val s := ⟨rfl⟩
  have hF : Continuous F := Continuous.subtype_mk
    ((continuous_pi fun i => (continuous_apply (ξ i)).comp hind.continuous).prodMk
      ((continuous_apply t).comp hind.continuous)) _
  have hH : Continuous H := continuous_pi fun s => by
    by_cases h : s ∈ mvpolyPolyMvpolyDef_406 ξ t Δ
    · simp only [H, matrixDef_224, h, ↓reduceDIte]
      exact ((polynomial_rings_eq_of_mvpoly_poly_lem_974 _).comp continuous_subtype_val).div
        (((polynomial_rings_eq_of_mvpoly_poly_lem_974 _).comp continuous_subtype_val).pow _) fun q => pow_ne_zero _ q.2
    · simp only [H, matrixDef_224, h, ↓reduceDIte]
      exact continuous_const
  refine ⟨IsInducing.subtypeVal.comp (IsInducing.of_comp hF hH (hG ▸ hind)), fun φ φ' h => ?_⟩
  have core_arithmetic_eq_lem_15176 : ∀ s, φ.val s = φ'.val s := fun s => by
    have := congrFun (congrArg H (Subtype.ext h : F φ = F φ')) s
    rwa [← Function.comp_apply (f := H), ← hG, ← Function.comp_apply (f := H) (g := F), ← hG] at this
  exact AlgHom.ext fun r => by
    have := core_arithmetic_eq_lem_15176 r
    rwa [φ.polynomial_rings_eq_lem_4206 r.2, φ'.polynomial_rings_eq_lem_4206 r.2] at this

end Embedding

section Range

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : CombinatoricsGraphNs30 n}

private lemma polynomial_rings_eq_lem_2908 (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) :
    range (fun φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ) => (φ.suppCoeffDef ξ, φ.val t)) = Z.matrix_linear_nonempty_lem_12 := by
  obtain ⟨hdisc, ⟨P, hP, -, det_exists_lem_30⟩, -⟩ := id IsConvexMeasureExistsPred82
  have h_diff_hyp_96 : ∀ q : Space2 n × ℂ, MvPolynomial.eval q.1 Z.matrix_linear_eq_lem_10600 = mvpolyPolyDef_682 q (C Δ) := fun q => by
    rw [hdisc, mvpoly_poly_eq_lem_2032]
  ext q
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hP, polynomial_rings_eq_of_mvpoly_poly_lem_148]
      exact φ.polynomial_rings_eq_zero_of_mvpoly_poly_lem_126 ((det_exists_lem_30 P).2 dvd_rfl)
    · rw [h_diff_hyp_96]
      exact φ.polynomial_rings_ne_zero_lem_188 IsConvexMeasureExistsPred82
  · rintro ⟨h0, hd⟩
    rw [h_diff_hyp_96] at hd
    have h_step_hyp_49452 : ∀ S : Polynomial (MvPolynomial (Fin n) k), mvpolyPolyDef_444 ξ t S = 0 → mvpolyPolyDef_682 q S = 0 :=
      fun S hS => by
        obtain ⟨Q, rfl⟩ := (det_exists_lem_30 S).1 hS
        rw [map_mul, ← polynomial_rings_eq_of_mvpoly_poly_lem_148, ← hP, h0, zero_mul]
    let φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ) := core_arithmetic_eq_lem_20738 IsConvexMeasureExistsPred82 q h_step_hyp_49452 hd
    refine ⟨φ, Prod.ext (funext fun i => ?_) ?_⟩
    · change φ.val (ξ i) = q.1 i
      rw [φ.polynomial_rings_eq_lem_4206 (polynomial_rings_mem_lem_418 i)]
      change matrixDef_224 IsConvexMeasureExistsPred82 q (ξ i) = q.1 i
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1300 IsConvexMeasureExistsPred82 h_step_hyp_49452 hd (polynomial_rings_mem_lem_418 i) (e := 0) (S := C (MvPolynomial.X i)) (by simp [mvpolyPolyDef_444])]
      simp [mvpolyPolyDef_682]
    · change φ.val t = q.2
      rw [φ.polynomial_rings_eq_lem_4206 mvpoly_poly_mem_lem_176]
      change matrixDef_224 IsConvexMeasureExistsPred82 q t = q.2
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1300 IsConvexMeasureExistsPred82 h_step_hyp_49452 hd mvpoly_poly_mem_lem_176 (e := 0) (S := X) (by simp [mvpolyPolyDef_444])]
      simp [mvpolyPolyDef_682]

end Range

theorem complex_analytic_eq_lem_46 : IsNormExistsPred2 := by
  intro k K _ _ _ _ n ξ t Δ Z IsConvexMeasureExistsPred82
  refine ⟨polynomial_rings_eq_lem_6942 IsConvexMeasureExistsPred82, polynomial_rings_eq_lem_2908 IsConvexMeasureExistsPred82, polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 IsConvexMeasureExistsPred82,
    fun S => ⟨polynomial_rings_mem_of_mvpoly_poly_lem_208 polynomial_rings_mem_lem_418 mvpoly_poly_mem_lem_176 S, fun φ => ?_⟩,
    fun s hs => mvpoly_poly_eq_lem_2268 IsConvexMeasureExistsPred82 hs⟩
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_148]
  exact φ.polynomial_rings_eq_of_mvpoly_poly_lem_1088 S

end Arithmetic2.MilnorWood.MatrixLinearNs110
