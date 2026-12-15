import Proofs.PolynomialRings.AbelianSettingMatrixLinearNs134

namespace AbelianSetting

namespace MatrixLinearNs2172

open MvPolynomial

variable {k E : Type} [Field k] [Field E] [Algebra k E] {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) k}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem artin_galois_iff_lem_336 {y : Fin (r + 1) → E} : IsMvpolyPolyPropPred232 ρ ∅ y ↔ MatrixLinearNs134 ρ y := by
  simp [IsMvpolyPolyPropPred232]

private theorem artin_galois_prop_lem_2438 (hρ : Corollaries.LogCotangent.Homogeneous2 ρ) {y : Fin (r + 1) → E} (hy : MatrixLinearNs134 ρ y)
    {u : E} (hu : u ≠ 0) : MatrixLinearNs134 ρ (u • y) := by
  refine ⟨smul_ne_zero hu hy.1, fun i => ?_⟩
  obtain ⟨e, he⟩ := hρ i
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 he, hy.2 i, mul_zero]

private theorem artin_galois_eq_zero_of_mvpoly_poly_lem_36 (hρ : Corollaries.LogCotangent.Homogeneous2 ρ) {p : MvPolynomial (Fin (r + 1)) k} {e : ℕ}
    (hp : p.IsHomogeneous e) (c : Fin (r + 1)) :
    (∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → y c = 1 → aeval y p = 0) ↔
      ∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → aeval y (p * X c) = 0 := by
  constructor
  · intro h y hy
    rw [map_mul, aeval_X]
    by_cases hc : y c = 0
    · rw [hc, mul_zero]
    · have h1 := h _ (artin_galois_prop_lem_2438 hρ hy (inv_ne_zero hc)) (by simp [hc])
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 hp, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc))] at h1
      rw [h1, zero_mul]
  · intro h y hy hc
    simpa [hc] using h y hy

private theorem artin_galois_eq_zero_of_mvpoly_poly_lem_78 (hirr : IsMvpolyPolyPropPred50 ρ ∅ E) {p c : MvPolynomial (Fin (r + 1)) k} {a b : ℕ}
    (hp : p.IsHomogeneous a) (hc : c.IsHomogeneous b)
    (coeff_ne_zero_of_val_lem : ∃ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y ∧ aeval y c ≠ 0) :
    (∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → aeval y (p * c) = 0) ↔
      ∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → aeval y p = 0 := by
  constructor
  · intro h
    rcases hirr.2 p c a b hp hc fun y hy => h y (artin_galois_iff_lem_336.1 hy) with h' | h'
    · exact fun y hy => h' y (artin_galois_iff_lem_336.2 hy)
    · obtain ⟨y, hy, h_mem_hyp_4048⟩ := coeff_ne_zero_of_val_lem
      exact absurd (h' y (artin_galois_iff_lem_336.2 hy)) h_mem_hyp_4048
  · intro h y hy
    rw [map_mul, h y hy, zero_mul]

private def mvpolyPolyIdealDef_6 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (E : Type) [Field E] [Algebra k E]
    (o : Fin (r + 1)) : Ideal (MvPolynomial (Fin (r + 1)) k) where
  carrier := {a | ∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → y o = 1 → aeval y a = 0}
  add_mem' ha hb y hy h1 := by rw [map_add, ha y hy h1, hb y hy h1, add_zero]
  zero_mem' _ _ _ := map_zero _
  smul_mem' c a ha y hy h1 := by rw [smul_eq_mul, map_mul, ha y hy h1, mul_zero]

private theorem artin_galois_eq_zero_of_mvpoly_poly_lem {o : Fin (r + 1)} {a : MvPolynomial (Fin (r + 1)) k} :
    a ∈ mvpolyPolyIdealDef_6 ρ E o ↔ ∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → y o = 1 → aeval y a = 0 :=
  Iff.rfl

theorem mvpoly_poly_eq_zero_lem_108 (hρ : Corollaries.LogCotangent.Homogeneous2 ρ) (hirr : IsMvpolyPolyPropPred50 ρ ∅ E) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ξ o = 1 ∧
      (∀ i, aeval ξ (ρ i) = 0) ∧ IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
      ∀ b, ξ b ≠ 0 → ∀ a : MvPolynomial (Fin (r + 1)) k,
        (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → y b = 1 → aeval y a = 0) := by
  classical
  obtain ⟨sumDef_200, hy0⟩ := hirr.1
  replace hy0 : MatrixLinearNs134 ρ sumDef_200 := artin_galois_iff_lem_336.1 hy0
  obtain ⟨o, ho⟩ : ∃ o, sumDef_200 o ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0.1 (funext h)
  have hy1 : MatrixLinearNs134 ρ ((sumDef_200 o)⁻¹ • sumDef_200) := artin_galois_prop_lem_2438 hρ hy0 (inv_ne_zero ho)
  have h_eq_hyp_4338 : ((sumDef_200 o)⁻¹ • sumDef_200) o = 1 := by simp [ho]
  have h_le_hyp_14208 : ∃ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y ∧ aeval y (X o : MvPolynomial (Fin (r + 1)) k) ≠ 0 :=
    ⟨_, hy1, by simp [h_eq_hyp_4338]⟩
  have h_step_hyp_25520 : ∀ (a a' : MvPolynomial (Fin (r + 1)) k) (e : ℕ), a'.IsHomogeneous e →
      (∀ x : Fin (r + 1) → E, x o = 1 → aeval x a' = aeval x a) →
      (a ∈ mvpolyPolyIdealDef_6 ρ E o ↔ ∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → aeval y a' = 0) := by
    intro a a' e he hx
    rw [artin_galois_eq_zero_of_mvpoly_poly_lem, ← artin_galois_eq_zero_of_mvpoly_poly_lem_78 hirr he (isHomogeneous_X k o) h_le_hyp_14208, ← artin_galois_eq_zero_of_mvpoly_poly_lem_36 hρ he o]
    exact forall_congr' fun y => imp_congr_right fun _ => forall_congr' fun h1 => by rw [hx y h1]
  haveI : (mvpolyPolyIdealDef_6 ρ E o).IsPrime := by
    refine ⟨?_, fun {a b} hab => ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one]
      intro h
      have := artin_galois_eq_zero_of_mvpoly_poly_lem.1 h _ hy1 h_eq_hyp_4338
      rw [map_one] at this
      exact one_ne_zero this
    · obtain ⟨a', ha', hxa⟩ := Corollaries.LogCotangent.mvpoly_poly_eq_lem_2184 a o _ le_rfl
      obtain ⟨b', hb', hxb⟩ := Corollaries.LogCotangent.mvpoly_poly_eq_lem_2184 b o _ le_rfl
      rw [h_step_hyp_25520 a a' _ ha' fun x h => hxa E x h, h_step_hyp_25520 b b' _ hb' fun x h => hxb E x h]
      have hab' := (h_step_hyp_25520 (a * b) (a' * b') _ (ha'.mul hb') fun x h => by
        rw [map_mul, map_mul, hxa E x h, hxb E x h]).1 hab
      rcases hirr.2 a' b' _ _ ha' hb' fun y hy => hab' y (artin_galois_iff_lem_336.1 hy) with h | h
      · exact Or.inl fun y hy => h y (artin_galois_iff_lem_336.2 hy)
      · exact Or.inr fun y hy => h y (artin_galois_iff_lem_336.2 hy)
  let Q := MvPolynomial (Fin (r + 1)) k ⧸ mvpolyPolyIdealDef_6 ρ E o
  let f : MvPolynomial (Fin (r + 1)) k →ₐ[k] FractionRing Q :=
    (IsScalarTower.toAlgHom k Q (FractionRing Q)).comp (Ideal.Quotient.mkₐ k _)
  have hf : ∀ p, aeval (fun l => f (X l)) p = f p := fun p => (DFunLike.congr_fun (aeval_unique f) p).symm
  have core_arithmetic_eq_zero_lem_46 : ∀ p, f p = 0 ↔ p ∈ mvpolyPolyIdealDef_6 ρ E o := by
    intro p
    simp only [f, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [map_eq_zero_iff _ (IsFractionRing.injective Q (FractionRing Q))]
    exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨FractionRing Q, inferInstance, inferInstance, o, fun l => f (X l), ?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← map_one f, ← map_sub, core_arithmetic_eq_zero_lem_46]
    exact fun y _ h1 => by simp [h1]
  · intro i
    rw [hf, core_arithmetic_eq_zero_lem_46]
    exact fun y hy _ => hy.2 i
  · rw [eq_top_iff]
    intro z _
    obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (A := Q) z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective s
    have key : ∀ p, algebraMap Q (FractionRing Q) (Ideal.Quotient.mk _ p) ∈
        IntermediateField.adjoin k (Set.range fun l => f (X l)) := by
      intro p
      have : algebraMap Q (FractionRing Q) (Ideal.Quotient.mk _ p) = f p := rfl
      rw [this, ← hf p]
      apply IntermediateField.algebra_adjoin_le_adjoin
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, rfl⟩
    exact div_mem (key p) (key q)
  · intro b hb a
    obtain ⟨a', ha', hxa⟩ := Corollaries.LogCotangent.mvpoly_poly_eq_lem_2184 a b _ le_rfl
    have h_le_hyp_11880 : ∃ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y ∧ aeval y (X b : MvPolynomial (Fin (r + 1)) k) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hb ((core_arithmetic_eq_zero_lem_46 _).2 fun y hy _ => hcon y hy)
    have h1 : aeval (fun l => f (X l) / f (X b)) a = (f (X b))⁻¹ ^ a.totalDegree * f a' := by
      rw [← hxa (FractionRing Q) _ (div_self hb), ← hf a']
      have : (fun l => f (X l) / f (X b)) = (f (X b))⁻¹ • fun l => f (X l) := by
        funext l
        simp [div_eq_inv_mul]
      rw [this, polynomial_rings_eq_of_mvpoly_poly_lem_662 ha']
    rw [h1, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hb)), core_arithmetic_eq_zero_lem_46, h_step_hyp_25520 a' a' _ ha' fun _ _ => rfl,
      ← artin_galois_eq_zero_of_mvpoly_poly_lem_78 hirr ha' (isHomogeneous_X k b) h_le_hyp_11880, ← artin_galois_eq_zero_of_mvpoly_poly_lem_36 hρ ha' b]
    exact forall_congr' fun y => imp_congr_right fun _ => forall_congr' fun h1 => by rw [hxa E y h1]

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_80 (hρ : Corollaries.LogCotangent.Homogeneous2 ρ) (hirr : IsMvpolyPolyPropPred50 ρ ∅ E)
    {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (h_step_hyp_59752 : ξ o = 1)
    (hξ : ∀ b, ξ b ≠ 0 → ∀ a : MvPolynomial (Fin (r + 1)) k,
      (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → y b = 1 → aeval y a = 0))
    {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ} (hq : q.IsHomogeneous m) :
    aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → aeval y q = 0 := by
  have ho := hξ o (by rw [h_step_hyp_59752]; exact one_ne_zero)
  have h_step_hyp_30254 : (fun l => ξ l / ξ o) = ξ := by
    funext l
    rw [h_step_hyp_59752, div_one]
  have coeff_ne_zero_of_val_lem : ∃ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y ∧ aeval y (X o : MvPolynomial (Fin (r + 1)) k) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 := (ho 1).2 fun y hy h1 => by
      have := hcon y hy
      simp [h1] at this
    simp at h1
  have hq' := ho q
  rw [h_step_hyp_30254] at hq'
  rw [hq', artin_galois_eq_zero_of_mvpoly_poly_lem_36 hρ hq o, artin_galois_eq_zero_of_mvpoly_poly_lem_78 hirr hq (isHomogeneous_X k o) coeff_ne_zero_of_val_lem]

end MatrixLinearNs2172

end AbelianSetting
