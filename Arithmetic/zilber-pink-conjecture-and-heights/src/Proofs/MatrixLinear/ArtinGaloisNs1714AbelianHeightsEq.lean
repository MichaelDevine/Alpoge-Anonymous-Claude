import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714

open MvPolynomial Filter Topology MatrixLinearNs2726

namespace D

theorem abelian_heights_eq_lem_3072 {X : Type} [MetricSpace X] (P : Finset X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * δ < dist p q := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * δ < dist p q := by
    refine (eventually_all_finset P).2 fun p _ => (eventually_all_finset P).2 fun q _ => ?_
    by_cases hpq : p = q
    · exact Eventually.of_forall fun _ h => absurd hpq h
    · have h1 : (0 : ℝ) < dist p q / 2 := half_pos (dist_pos.2 hpq)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1)] with δ hδ _
      have : δ < dist p q / 2 := hδ
      linarith
  obtain ⟨δ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, h1⟩

end D

theorem matrix_linear_eq_lem_10106 (al : MatrixLinearNs2726.ArtinGaloisStruct436) (polynomial_rings_eq_lem_3886 : MatrixLinearNs2726.LinIndepAbsStruct) : IsCardEqZeroPred2 := by
  classical
  intro c K ι _ _ S L g Λ T P hD p' hp' h0
  obtain ⟨ok, hg, -, -, hP⟩ := hD
  obtain ⟨h_step_hyp_48406, -, core_arithmetic_eq_lem_22208, up, -, -⟩ := K.out ok
  let q : MvPolynomial ι ℝ := ∑ l ∈ Λ, (X l - C (p' l)) ^ 2
  have hq : q.totalDegree ≤ S + S := totalDegree_finsetSum_le fun l _ =>
    (totalDegree_pow _ _).trans (by
      have := totalDegree_sub_C_le (X l : MvPolynomial ι ℝ) (p' l)
      rw [totalDegree_X] at this
      omega)
  let G : CoreArithmeticNs2252 ι := g * g + fun x => eval x q
  have hG : G ∈ W L ^ (S + S) :=
    add_mem (by rw [pow_add]; exact Submodule.mul_mem_mul hg hg) ((al.1 ι L S (S + S)).2.2.2.2.1 q hq)
  have h_le_hyp_10430 : ∀ x, G x = g x * g x + ∑ l ∈ Λ, (x l - p' l) ^ 2 := fun x => by simp [G, q]
  have polynomial_rings_not_lem_24 : ∀ x : ι → ℝ, 0 ≤ ∑ l ∈ Λ, (x l - p' l) ^ 2 := fun x =>
    Finset.sum_nonneg fun l _ => sq_nonneg _
  obtain ⟨matrix_linear_le_lem_2338, hpd⟩ := ((al.1 ι L S (S + S)).2.2.2.2.2.2.2 core_arithmetic_eq_lem_22208).1 G hG
  have hinj : Set.InjOn (fun p => Λ.piecewise p' p) (P : Set (ι → ℝ)) := fun p hp r hr h =>
    ((hP p hp).2.2 r hr).2 fun i hi => by
      have := congrFun h i
      simpa [Finset.piecewise_eq_of_notMem _ _ _ hi] using this
  rw [← Finset.card_image_of_injOn hinj]
  obtain ⟨δ, δ0, hδ⟩ := D.abelian_heights_eq_lem_3072 (P.image fun p => Λ.piecewise p' p)
  obtain ⟨cc, pt, matrix_linear_exists_lem_288⟩ := polynomial_rings_eq_lem_3886 ι G ∅ (P.image fun p => Λ.piecewise p' p) δ matrix_linear_le_lem_2338
    (fun x => by rw [h_le_hyp_10430]; exact add_nonneg (mul_self_nonneg _) (polynomial_rings_not_lem_24 x)) δ0 (by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
      refine ⟨?_, ?_⟩
      · rw [h_le_hyp_10430, h0 p hp, mul_zero, zero_add]
        exact Finset.sum_eq_zero fun l hl => by simp [Finset.piecewise_eq_of_mem _ _ _ hl]
      · filter_upwards [((hP p hp).2.2 p' hp').1 (h0 p hp)
          fun l => Polynomial.X - Polynomial.C (Polynomial.C (p' l))] with x hx h1 _
        rw [h_le_hyp_10430] at h1
        have h2 : g x * g x = 0 := by linarith [mul_self_nonneg (g x), polynomial_rings_not_lem_24 x]
        have h3 : ∑ l ∈ Λ, (x l - p' l) ^ 2 = 0 := by linarith
        have h4 : ∀ l ∈ Λ, x l = p' l := fun l hl => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
          ((Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).1 h3 l hl))
        have h5 := hx (mul_self_eq_zero.1 h2) ⟨0, fun l hl =>
          ⟨((Polynomial.monic_X_sub_C _).map _).ne_zero, by simp [h4 l hl]⟩⟩
        funext i
        by_cases hi : i ∈ Λ
        · rw [Finset.piecewise_eq_of_mem _ _ _ hi, h4 i hi]
        · exact h5 i hi)
  generalize (P.image fun p => Λ.piecewise p' p) = PolynomialRingsNs244 at hδ matrix_linear_exists_lem_288
  have h_inj_hyp_214 : Set.InjOn pt (PolynomialRingsNs244 : Set (ι → ℝ)) := fun p hp r hr h => by
    by_contra coeff_ne_zero_of_val_lem
    have h1 := hδ p hp r hr coeff_ne_zero_of_val_lem
    have h2 := (matrix_linear_exists_lem_288 p hp).1
    have h3 := (matrix_linear_exists_lem_288 r hr).1
    rw [← h] at h3
    linarith [dist_triangle_left p r (pt p)]
  rw [← Finset.card_image_of_injOn h_inj_hyp_214]
  have core_arithmetic_eq_lem_23628 := (K.out (up (S + S + S) (by omega))).2.2.2.2.2
    (fun i x => if i ∈ (∅ : Finset ι) then x i else matrix_eq_lem_36 i G x - cc i) (PolynomialRingsNs244.image pt) (fun i => by
      have h7 := sub_mem (hpd i) ((al.1 ι L S (S + S + S)).2.2.2.2.1 (C (cc i)) (by simp))
      convert h7 using 1
      funext x
      simp) (by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
      exact ⟨fun i => by simp [(matrix_linear_exists_lem_288 p hp).2.1 i (Finset.notMem_empty i)], (matrix_linear_exists_lem_288 p hp).2.2⟩)
  refine core_arithmetic_eq_lem_23628.trans ?_
  rw [← (al.2.2 c 1 S S).1]
  refine (al.2.2 c c _ _).2.1 le_rfl (le_trans ?_ ((al.2.2 0 0 S S).2.2 h_step_hyp_48406))
  have h_dvd_hyp_98 : 16 ^ 3 ≤ S ^ 3 := Nat.pow_le_pow_left h_step_hyp_48406 3
  calc S + S + S ≤ 16 ^ 3 * S := by omega
    _ ≤ S ^ 3 * S := Nat.mul_le_mul_right S h_dvd_hyp_98
    _ = S ^ 4 := by ring

end ArtinGaloisNs1714
