import Proofs.SchemesCurves.HyperbolicHyperbolicFinite

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic

namespace ArtinGaloisNs486

theorem artin_galois_eq_of_mvpoly_poly_lem_112 {k R σ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    {p : MvPolynomial σ k} {m : ℕ} (hp : p.IsHomogeneous m) (r : R) (x : σ → R) :
    aeval (fun i => r * x i) p = r ^ m * aeval x p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp [hp, hq, mul_add]
  | monomial d c hd =>
    have hm : ∑ i ∈ d.support, d i = m := by
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
      exact hd
    rw [aeval_monomial, aeval_monomial]
    simp_rw [mul_pow]
    rw [Finsupp.prod_mul]
    simp only [Finsupp.prod, Finset.prod_pow_eq_pow_sum, hm]
    ring

theorem schemes_curves_eq_of_mvpoly_poly_lem {k R σ τ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (y : τ → R) (A : σ → MvPolynomial τ k) (p : MvPolynomial σ k) :
    aeval y (aeval A p) = aeval (fun i => aeval y (A i)) p :=
  aeval_bind₁ y A p

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_40 {k R σ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (y : σ → R) (p : MvPolynomial σ k) (h : ∀ m, aeval y (homogeneousComponent m p) = 0) :
    aeval y p = 0 := by
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun m _ => h m

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def IsMvpolyPolyExistsPred228 {N : ℕ} (x : Fin N → L) (z : L) : Prop :=
  ∃ (d : ℕ) (P Q : MvPolynomial (Fin N) k), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
    aeval x P = z * aeval x Q

theorem artin_galois_prop_lem_392 {N : ℕ} (x : Fin N → L) (j : Fin N) (hx : x j = 1) {z : L}
    (hz : z ∈ IntermediateField.adjoin k (Set.range x)) : IsMvpolyPolyExistsPred228 (k := k) x z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact ⟨1, X i, X j, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hx], by simp [hx]⟩
  | algebraMap c =>
    exact ⟨0, C c, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨d, P, Q, hP, hQ, h_ne_zero_hyp_604, hPQ⟩ := hz
    obtain ⟨d', P', Q', hP', hQ', h_eq_hyp_802, hPQ'⟩ := hw
    refine ⟨d + d', P * Q' + Q * P', Q * Q', (hP.mul hQ').add (hQ.mul hP'), hQ.mul hQ', ?_, ?_⟩
    · simp [h_ne_zero_hyp_604, h_eq_hyp_802]
    · simp only [map_add, map_mul, hPQ, hPQ']
      ring
  | inv z _ hz =>
    obtain ⟨d, P, Q, hP, hQ, h_ne_zero_hyp_604, hPQ⟩ := hz
    by_cases h : z = 0
    · exact ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp [h]⟩
    · refine ⟨d, Q, P, hQ, hP, ?_, ?_⟩
      · rw [hPQ]
        exact mul_ne_zero h h_ne_zero_hyp_604
      · rw [hPQ]
        field_simp
  | mul z w _ _ hz hw =>
    obtain ⟨d, P, Q, hP, hQ, h_ne_zero_hyp_604, hPQ⟩ := hz
    obtain ⟨d', P', Q', hP', hQ', h_eq_hyp_802, hPQ'⟩ := hw
    refine ⟨d + d', P * P', Q * Q', hP.mul hP', hQ.mul hQ', ?_, ?_⟩
    · simp [h_ne_zero_hyp_604, h_eq_hyp_802]
    · simp only [map_mul, hPQ, hPQ']
      ring

theorem card_exists_of_log_height_lem {N : ℕ} (x : Fin N → L) (j : Fin N) (hx : x j = 1) {ι : Type}
    [Finite ι] (z : ι → L) (hz : ∀ i, z i ∈ IntermediateField.adjoin k (Set.range x)) :
    ∃ (d : ℕ) (P : ι → MvPolynomial (Fin N) k) (Q : MvPolynomial (Fin N) k),
      (∀ i, (P i).IsHomogeneous d) ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
        ∀ i, aeval x (P i) = z i * aeval x Q := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι,
      ∃ (d : ℕ) (P : ι → MvPolynomial (Fin N) k) (Q : MvPolynomial (Fin N) k),
      (∀ i ∈ s, (P i).IsHomogeneous d) ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
        ∀ i ∈ s, aeval x (P i) = z i * aeval x Q by
    obtain ⟨d, P, Q, hP, hQ, h_ne_zero_hyp_604, hPQ⟩ := h Finset.univ
    exact ⟨d, P, Q, fun i => hP i (Finset.mem_univ i), hQ, h_ne_zero_hyp_604, fun i => hPQ i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 0, 1, by simp, isHomogeneous_one _ _, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, P, Q, hP, hQ, h_ne_zero_hyp_604, hPQ⟩ := ih
    obtain ⟨d', P', Q', hP', hQ', h_eq_hyp_802, hPQ'⟩ := artin_galois_prop_lem_392 (k := k) x j hx (hz a)
    refine ⟨d + d', fun i => if i = a then Q * P' else P i * Q', Q * Q', ?_, hQ.mul hQ', ?_, ?_⟩
    · intro i hi
      by_cases h : i = a
      · simpa [h] using hQ.mul hP'
      · simpa [h] using (hP i ((Finset.mem_insert.1 hi).resolve_left h)).mul hQ'
    · simp [h_ne_zero_hyp_604, h_eq_hyp_802]
    · intro i hi
      by_cases h : i = a
      · subst h
        simp only [↓reduceIte, map_mul, hPQ']
        ring
      · simp only [h, ↓reduceIte, map_mul, hPQ i ((Finset.mem_insert.1 hi).resolve_left h)]
        ring


section SchemesCurvesPointsNs

variable {k : Type} [Field k] (V : PolynomialRingsNs1224 k)

theorem mvpoly_poly_mem_lem_88 (p : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.artinGaloisDef_50 p = algebraMap _ V.MvpolyPolyStruct28 (Ideal.Quotient.mk V.ideal p) := by
  let f : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.MvpolyPolyStruct28 :=
    (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.MvpolyPolyStruct28).comp
      (Ideal.Quotient.mkₐ k V.ideal)
  have hf : aeval V.artinGaloisDef_50 = f := MvPolynomial.algHom_ext fun i => by
    simp [f, PolynomialRingsNs1224.artinGaloisDef_50]
  rw [hf]
  rfl

theorem artin_galois_iff_of_mvpoly_poly_lem_34 (p : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.artinGaloisDef_50 p = 0 ↔ p ∈ V.ideal := by
  rw [mvpoly_poly_mem_lem_88, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_104 {p : MvPolynomial (Fin (V.M + 1)) k} (hp : p ∈ V.ideal) :
    constantCoeff p = 0 := by
  by_contra h
  have h0 := V.homogeneous p hp 0
  rw [homogeneousComponent_zero] at h0
  have : IsUnit (C (p.coeff 0) : MvPolynomial (Fin (V.M + 1)) k) :=
    (isUnit_iff_ne_zero.2 h).map C
  exact (Ideal.IsPrime.ne_top inferInstance) (V.ideal.eq_top_of_isUnit_mem h0 this)

theorem abs_eq_zero_lem_208 [Algebra k ℂ] :
    insert 0 {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y} = ⋂ p ∈ V.ideal, {y | aeval y p = 0} := by
  ext y
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iInter, PolynomialRingsNs1224.IsWittSubspacePropPred52]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · intro p hp
      rw [aeval_zero, artin_galois_eq_zero_of_mvpoly_poly_lem_104 V hp, map_zero]
    · exact h
  · intro h
    by_cases hy : y = 0
    · exact Or.inl hy
    · exact Or.inr ⟨hy, h⟩

theorem abs_eq_lem_406 [Algebra k ℂ] : IsClosedNeZeroPred {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y} := by
  refine ⟨fun h => h.1 rfl, ?_, ?_⟩
  · rw [abs_eq_zero_lem_208]
    refine isClosed_biInter fun p _ => isClosed_eq ?_ continuous_const
    have : (fun y : Space2 (V.M + 1) => aeval y p) = fun y => eval y (map (algebraMap k ℂ) p) :=
      funext fun y => by rw [eval_map, aeval_def]
    rw [this]
    exact MvPolynomial.continuous_eval _
  · intro y hy c hc
    refine ⟨smul_ne_zero hc hy.1, fun p hp => artin_galois_eq_zero_of_mvpoly_poly_lem_40 _ _ fun m => ?_⟩
    have h_mem_hyp_4048 : c • y = fun i => c * y i := rfl
    rw [h_mem_hyp_4048, artin_galois_eq_of_mvpoly_poly_lem_112 (homogeneousComponent_isHomogeneous m p),
      hy.2 _ (V.homogeneous p hp m), mul_zero]

end SchemesCurvesPointsNs


theorem artin_galois_prop_lem_846 {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
    (V : PolynomialRingsNs1224 k) {N : ℕ} (x : Fin (N + 1) → K) (hx0 : x 0 = 1) (S : Set (Space2 (N + 1)))
    (hS : IsMvpolyPolyIffPred36 (k := k) x S) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ)
    (hG : G.IsHomogeneous g)
    (t : Fin (V.M + 1) → K) (dA h_le_hyp_2858 : ℕ) (A : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k)
    (CoreArithmeticNs1878 : MvPolynomial (Fin (N + 1)) k) (hA : ∀ i, (A i).IsHomogeneous dA) (h_le_hyp_9270 : aeval x CoreArithmeticNs1878 ≠ 0)
    (h_eq_hyp_7572 : ∀ i, aeval x (A i) = t i * aeval x CoreArithmeticNs1878) (b : Fin (N + 1) → MvPolynomial (Fin (V.M + 1)) k)
    (h_tendsto_hyp_68 : ∀ l, (b l).IsHomogeneous (1 + h_le_hyp_2858)) (hbt : ∀ l, aeval t (b l) = x l * aeval t (b 0))
    (polynomial_rings_eq_lem_496 : aeval t (b 0) ≠ 0) (h_ideal_norm_ideal_le_hyp_10 : ∀ p ∈ V.ideal, ∀ m, p.IsHomogeneous m → aeval t p = 0)
    (h_le_hyp_1668 : aeval t G ≠ 0) :
    ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k)
      (b : Fin (N + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (N + 1)) k),
      0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
        aeval x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
          (fun i => aeval y (a i)) ∈ insert 0 {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y} ∧
            ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l := by
  obtain ⟨a, ha⟩ : ∃ a : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k, ∀ i, a i = X 0 * A i :=
    ⟨_, fun _ => rfl⟩
  have h_mem_hyp_2864 : ∀ i, (a i).IsHomogeneous (1 + dA) := fun i => by
    rw [ha]
    exact (isHomogeneous_X _ _).mul (hA i)
  have h_step_hyp_27764 : ∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval x (aeval A p) = aeval x CoreArithmeticNs1878 ^ m * aeval t p := fun p m hp => by
    rw [schemes_curves_eq_of_mvpoly_poly_lem]
    have : (fun i => aeval x (A i)) = fun i => aeval x CoreArithmeticNs1878 * t i :=
      funext fun i => by rw [h_eq_hyp_7572]; exact mul_comm _ _
    rw [this, artin_galois_eq_of_mvpoly_poly_lem_112 hp]
  have h_step_hyp_27238 : ∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval x (aeval a p) = aeval x CoreArithmeticNs1878 ^ m * aeval t p := fun p m hp => by
    rw [schemes_curves_eq_of_mvpoly_poly_lem]
    have : (fun i => aeval x (a i)) = fun i => aeval x CoreArithmeticNs1878 * t i := funext fun i => by
      rw [ha, map_mul, aeval_X, hx0, one_mul, h_eq_hyp_7572]
      exact mul_comm _ _
    rw [this, artin_galois_eq_of_mvpoly_poly_lem_112 hp]
  have h_mem_hyp_1406 : ∀ y ∈ S, ∀ (H : MvPolynomial (Fin (N + 1)) k) (m : ℕ), H.IsHomogeneous m →
      aeval x H = 0 → aeval y H = 0 := fun y hy H m hH h0 => ((hS y).1 hy).2 H m hH h0
  refine ⟨1 + h_le_hyp_2858, 1 + dA, a, b, X 0 ^ h_le_hyp_2858 * aeval A (b 0), by omega, h_tendsto_hyp_68, h_mem_hyp_2864, ?_, ?_⟩
  · rw [map_mul, map_mul, map_pow, aeval_X, hx0, one_pow, one_mul, h_step_hyp_27764 _ _ (h_tendsto_hyp_68 0),
      h_step_hyp_27238 G g hG]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_le_hyp_9270) polynomial_rings_eq_lem_496) (mul_ne_zero (pow_ne_zero _ h_le_hyp_9270) h_le_hyp_1668)
  · intro y hy
    have core_arithmetic_eq_lem_15176 : (fun i => aeval y (a i)) = fun i => y 0 * aeval y (A i) := funext fun i => by
      rw [ha, map_mul, aeval_X]
    refine ⟨?_, fun l => ?_⟩
    · by_cases abs_sum_le_lem_246 : (fun i => aeval y (a i)) = 0
      · exact Or.inl abs_sum_le_lem_246
      · refine Or.inr ⟨abs_sum_le_lem_246, fun p hp => artin_galois_eq_zero_of_mvpoly_poly_lem_40 _ _ fun m => ?_⟩
        have hq := homogeneousComponent_isHomogeneous m p
        rw [← schemes_curves_eq_of_mvpoly_poly_lem y a]
        refine h_mem_hyp_1406 y hy _ _ (hq.aeval a h_mem_hyp_2864) ?_
        rw [h_step_hyp_27238 _ _ hq, h_ideal_norm_ideal_le_hyp_10 _ (V.homogeneous p hp m) m hq, mul_zero]
    · have hH : (X 0 * aeval A (b l) - X l * aeval A (b 0) :
          MvPolynomial (Fin (N + 1)) k).IsHomogeneous (1 + dA * (1 + h_le_hyp_2858)) :=
        ((isHomogeneous_X _ _).mul ((h_tendsto_hyp_68 l).aeval A hA)).sub
          ((isHomogeneous_X _ _).mul ((h_tendsto_hyp_68 0).aeval A hA))
      have h0 := h_mem_hyp_1406 y hy _ _ hH (by
        rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, h_step_hyp_27764 _ _ (h_tendsto_hyp_68 l), h_step_hyp_27764 _ _ (h_tendsto_hyp_68 0),
          hbt l, hx0]
        ring)
      rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
      rw [core_arithmetic_eq_lem_15176, artin_galois_eq_of_mvpoly_poly_lem_112 (h_tendsto_hyp_68 l), ← schemes_curves_eq_of_mvpoly_poly_lem y A, map_mul, map_pow, aeval_X]
      linear_combination y 0 ^ h_le_hyp_2858 * h0

theorem artin_galois_mem_of_mvpoly_poly_lem_30 {k : Type} [Field k] (V : PolynomialRingsNs1224 k) :
    ∃ (i0 : Fin (V.M + 1)) (t : Fin (V.M + 1) → V.SchemesCurvesStruct8), t i0 = 1 ∧
      (∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
        (aeval t p = 0 ↔ p ∈ V.ideal)) ∧
      ∀ z : V.SchemesCurvesStruct8, (z : V.MvpolyPolyStruct28) ∈
        IntermediateField.adjoin k (Set.range fun i => (t i : V.MvpolyPolyStruct28)) := by
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := V.relevant
  have h_ne_zero_hyp_144 : ∀ j, X j ∉ V.ideal → V.artinGaloisDef_50 j ≠ 0 := fun j hj h0 =>
    hj ((artin_galois_iff_of_mvpoly_poly_lem_34 V (X j)).1 (by rw [aeval_X]; exact h0))
  have hc0 := h_ne_zero_hyp_144 i0 matrix_linear_eq_zero_lem_1390
  have h_ne_zero_hyp_756 : ∀ i, V.artinGaloisDef_50 i / V.artinGaloisDef_50 i0 ∈ V.SchemesCurvesStruct8 := fun i =>
    IntermediateField.subset_adjoin _ _ ⟨i, i0, matrix_linear_eq_zero_lem_1390, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin (V.M + 1) → V.SchemesCurvesStruct8,
      ∀ i, (t i : V.MvpolyPolyStruct28) = V.artinGaloisDef_50 i / V.artinGaloisDef_50 i0 :=
    ⟨fun i => ⟨_, h_ne_zero_hyp_756 i⟩, fun _ => rfl⟩
  have htc : (fun i => (t i : V.MvpolyPolyStruct28)) = fun i => (V.artinGaloisDef_50 i0)⁻¹ * V.artinGaloisDef_50 i :=
    funext fun i => by rw [ht, div_eq_inv_mul]
  refine ⟨i0, t, Subtype.ext (by rw [ht, div_self hc0]; rfl), fun p m hp => ?_, fun z => ?_⟩
  · have hcoe : ((aeval t p : V.SchemesCurvesStruct8) : V.MvpolyPolyStruct28) =
        (V.artinGaloisDef_50 i0)⁻¹ ^ m * aeval V.artinGaloisDef_50 p := by
      exact (comp_aeval_apply t V.SchemesCurvesStruct8.val p).trans
        ((congrArg (aeval · p) htc).trans (artin_galois_eq_of_mvpoly_poly_lem_112 hp _ _))
    rw [← artin_galois_iff_of_mvpoly_poly_lem_34, ← ZeroMemClass.coe_eq_zero, hcoe, mul_eq_zero,
      or_iff_right (pow_ne_zero _ (inv_ne_zero hc0))]
  · refine (IntermediateField.adjoin_le_iff.2 ?_ : V.SchemesCurvesStruct8 ≤ _) z.2
    rintro _ ⟨i, j, hj, rfl⟩
    have hcj := h_ne_zero_hyp_144 j hj
    have : V.artinGaloisDef_50 i / V.artinGaloisDef_50 j = (t i : V.MvpolyPolyStruct28) / t j := by
      rw [ht, ht]
      field_simp
    rw [this]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

theorem mvpoly_poly_exists_lem_198 {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K]
    [Algebra k F]
    (φ : K →ₐ[k] F) {M N : ℕ} (t : Fin (M + 1) → K) (i0 : Fin (M + 1)) (core_arithmetic_eq_lem_1284 : t i0 = 1)
    (x : Fin (N + 1) → K) (hx0 : x 0 = 1)
    (hx : ∀ l, φ (x l) ∈ IntermediateField.adjoin k (Set.range fun i => φ (t i))) :
    ∃ (h_le_hyp_2858 : ℕ) (b : Fin (N + 1) → MvPolynomial (Fin (M + 1)) k),
      (∀ l, (b l).IsHomogeneous (1 + h_le_hyp_2858)) ∧ (∀ l, aeval t (b l) = x l * aeval t (b 0)) ∧
        aeval t (b 0) ≠ 0 := by
  obtain ⟨h_le_hyp_2858, B, IsValProdExistsPred, hB, _, h_le_hyp_12794, h_step_hyp_57196⟩ := card_exists_of_log_height_lem (k := k)
    (fun i => φ (t i)) i0 (by rw [core_arithmetic_eq_lem_1284, map_one]) (fun l => φ (x l)) hx
  have hφ : ∀ p : MvPolynomial (Fin (M + 1)) k, aeval (fun i => φ (t i)) p = φ (aeval t p) :=
    fun p => (comp_aeval_apply t φ p).symm
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hBt : ∀ l, aeval t (B l) = x l * aeval t IsValProdExistsPred := fun l => hinj (by
    rw [map_mul, ← hφ, ← hφ]
    exact h_step_hyp_57196 l)
  have h_ne_zero_hyp_554 : aeval t IsValProdExistsPred ≠ 0 := fun h0 => h_le_hyp_12794 (by rw [hφ, h0, map_zero])
  refine ⟨h_le_hyp_2858, fun l => X i0 * B l, fun l => (isHomogeneous_X _ _).mul (hB l), fun l => ?_, ?_⟩
  · simp only [map_mul, aeval_X, core_arithmetic_eq_lem_1284, one_mul, hBt, hx0]
  · simpa [core_arithmetic_eq_lem_1284, hBt, hx0] using h_ne_zero_hyp_554

theorem mvpoly_poly_exists_lem_122 {k : Type} [Field k] [Algebra k ℂ] (V : PolynomialRingsNs1224 k)
    (Y : ArtinGaloisNs80 k V.SchemesCurvesStruct8)
    (S : Set (Space2 (Y.M + 1))) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ)
    (hS : IsMvpolyPolyIffPred36 (k := k) Y.x S) (hG : G.IsHomogeneous g) (h_mem_hyp_686 : G ∉ V.ideal) :
    ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k),
      0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
        aeval Y.x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
          (fun i => aeval y (a i)) ∈ insert 0 {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y} ∧
            ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l := by
  obtain ⟨i0, t, core_arithmetic_eq_lem_1284, matrix_linear_exists_lem_1318, hgen⟩ := artin_galois_mem_of_mvpoly_poly_lem_30 V
  obtain ⟨dA, A, CoreArithmeticNs1878, hA, _, h_le_hyp_9270, h_eq_hyp_7572⟩ := card_exists_of_log_height_lem (k := k) Y.x 0 Y.x_zero t
    (fun i => by rw [Y.adjoin_x]; exact IntermediateField.mem_top)
  obtain ⟨h_le_hyp_2858, b, h_tendsto_hyp_68, hbt, polynomial_rings_eq_lem_496⟩ := mvpoly_poly_exists_lem_198 V.SchemesCurvesStruct8.val t i0 core_arithmetic_eq_lem_1284 Y.x Y.x_zero
    (fun l => hgen (Y.x l))
  exact artin_galois_prop_lem_846 V Y.x Y.x_zero S hS G g hG t dA h_le_hyp_2858 A CoreArithmeticNs1878 hA h_le_hyp_9270 h_eq_hyp_7572 b h_tendsto_hyp_68 hbt polynomial_rings_eq_lem_496
    (fun p hp m hm => (matrix_linear_exists_lem_1318 p m hm).2 hp) (fun h0 => h_mem_hyp_686 ((matrix_linear_exists_lem_1318 G g hG).1 h0))

end ArtinGaloisNs486

theorem SchemesCurvesNs800 : Birational := by
  intro k _ _ V Y S G g hS hG h_mem_hyp_686
  exact ⟨ArtinGaloisNs486.abs_eq_lem_406 V, ArtinGaloisNs486.mvpoly_poly_exists_lem_122 V Y S G g hS hG h_mem_hyp_686⟩

end Arithmetic2.Hyperbolic

