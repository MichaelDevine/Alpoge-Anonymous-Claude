module
public import Proofs.PolynomialRings.PolynomialRingsNs74MvpolyPolyStruct164

public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
open MvPolynomial AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Fintype (card)

variable {γ : Type} [Fintype γ] {s : ℕ}

private def mvpolyPolySuppDef_88 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_mem_of_mvpoly_poly_lem_38 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    mvpolyPolySuppDef_88 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem mvpoly_poly_supp_le_lem_52 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_88 (P + Q) ≤ mvpolyPolySuppDef_88 P + mvpolyPolySuppDef_88 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_38 (P + Q) support_add, coeff_sum_mem_of_mvpoly_poly_lem_38 P Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_38 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem sum_le_of_mvpoly_poly_lem_52 {σ ι : Type} (S : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_88 (∑ i ∈ S, P i) ≤ ∑ i ∈ S, mvpolyPolySuppDef_88 (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_88]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mvpoly_poly_supp_le_lem_52 _ _).trans (Nat.add_le_add_left ih _)

private theorem supp_le_lem_38 {σ : Type} (n : σ →₀ ℕ) (a : ℤ) : mvpolyPolySuppDef_88 (monomial n a) ≤ a.natAbs := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_38 _ support_monomial_subset]
  simp

private def polynomialRingsDef_328 (m : γ ⊕ Fin s →₀ ℕ) : γ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => m (.inl k)

private def IsPolynomialRingsLePred38 (m : γ ⊕ Fin s →₀ ℕ) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m (.inr i)

private theorem polynomial_rings_le_lem_576 (m : γ ⊕ Fin s →₀ ℕ) :
    ((polynomialRingsDef_328 m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [polynomialRingsDef_328]

private theorem polynomial_rings_le_lem_1566 (m : γ ⊕ Fin s →₀ ℕ) :
    ((IsPolynomialRingsLePred38 m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [IsPolynomialRingsLePred38]

private def specialise (c : γ → ℚ) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) ℚ :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
private theorem polynomial_rings_eq_of_mvpoly_poly_lem_400 {A : Type} [CommRing A] [Algebra ℚ A] (c : γ → ℚ) (x : Fin s → A)
    (p : MvPolynomial (γ ⊕ Fin s) ℤ) : abelianHeightsDef_36 (algebraMap ℚ A ∘ c) x p = aeval x (specialise c p) := by
  have h : abelianHeightsDef_36 (algebraMap ℚ A ∘ c) x = (aeval x).toRingHom.comp (specialise c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [abelianHeightsDef_36, specialise]
    · rintro (k | i) <;> simp [abelianHeightsDef_36, specialise]
  exact RingHom.congr_fun h p

omit [Fintype γ] in
private theorem polynomial_rings_eq_of_mvpoly_poly_lem_270 (c : γ → ℚ) (t : Fin s → ℚ) (p : MvPolynomial (γ ⊕ Fin s) ℤ) :
    abelianHeightsDef_36 c t p = eval t (specialise c p) := by
  simpa [coe_aeval_eq_eval] using polynomial_rings_eq_of_mvpoly_poly_lem_400 c t p

private theorem polynomial_rings_eq_lem_6626 (c : γ → ℚ) (m : γ ⊕ Fin s →₀ ℕ) (a : ℤ) :
    specialise c (monomial m a) = monomial (IsPolynomialRingsLePred38 m) (aeval c (monomial (polynomialRingsDef_328 m) a)) := by
  rw [specialise, coe_eval₂Hom, eval₂_monomial, aeval_monomial, monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [polynomialRingsDef_328, IsPolynomialRingsLePred38, map_prod, map_pow, mul_assoc]

private theorem supp_coeff_mem_of_mvpoly_poly_lem_148 (c : γ → ℚ) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    specialise c q = ∑ m ∈ q.support, monomial (IsPolynomialRingsLePred38 m) (aeval c (monomial (polynomialRingsDef_328 m) (q.coeff m))) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  simp only [polynomial_rings_eq_lem_6626]

open Classical in
private def mvpolyPolySuppDef_20 (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) : MvPolynomial γ ℤ :=
  ∑ m ∈ q.support, if IsPolynomialRingsLePred38 m = α then monomial (polynomialRingsDef_328 m) (q.coeff m) else 0

private theorem coeff_eq_of_mvpoly_poly_lem_176 (c : γ → ℚ) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) :
    (specialise c q).coeff α = aeval c (mvpolyPolySuppDef_20 q α) := by
  classical
  rw [supp_coeff_mem_of_mvpoly_poly_lem_148, mvpolyPolySuppDef_20, coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial]
  split_ifs <;> simp_all

private theorem tot_deg_le_of_mvpoly_poly_lem_114 (c : γ → ℚ) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (specialise c q).totalDegree ≤ q.totalDegree := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_148]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((polynomial_rings_le_lem_1566 m).trans (le_totalDegree hm))

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_890 {e : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : Bounded2 e q) (α : Fin s →₀ ℕ) :
    Bounded2 e (mvpolyPolySuppDef_20 q α) := by
  classical
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_), ?_⟩
  · split_ifs
    · exact (totalDegree_monomial_le _ _).trans ((polynomial_rings_le_lem_576 m).trans ((le_totalDegree hm).trans hq.1))
    · simp
  · refine (sum_le_of_mvpoly_poly_lem_52 _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans hq.2)
    split_ifs
    · exact supp_le_lem_38 _ _
    · simp [mvpolyPolySuppDef_88]

omit [Fintype γ] in
private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_186 {c : γ → ℚ} {t : Fin s → ℚ} (ϑ : ℚ)
    {p : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : ∀ k, abelianHeightsDef_36 c t (p.coeff k) = 0) : mvpolyPolyDef_1352 c t ϑ p = 0 := by
  simp [mvpolyPolyDef_1352, Polynomial.eval₂_eq_sum_range, h]

omit [Fintype γ] in
private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_46 {K : Type} [Field K] [CharZero K] {c : γ → ℚ} {T : Fin s → K}
    (hT : AlgebraicIndependent ℚ T) (t : Fin s → ℚ) {p : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hp : abelianHeightsDef_36 (algebraMap ℚ K ∘ c) T p = 0) : abelianHeightsDef_36 c t p = 0 := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_400] at hp
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_270, (map_eq_zero_iff _ hT).mp hp, map_zero]

private theorem polynomial_rings_le_lem_54 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : b * (1 + b) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h2 : 2 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
  calc b * (1 + b) ≤ (a + b + 2) * (a + b + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (a + b + 2) ^ 2 := (sq _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h2

theorem polynomial_rings_eq_lem_280 : IsPolynomialRingsEqPred46 := by
  intro a G hG hinv hquot γ _ s g W f c H K _ _ T Θ t ϑ hγ h_step_hyp_59764 hW hf hH hc hT h_step_hyp_62342 artin_galois_exists_of_submodule_matrix_lem h_step_hyp_58298 h_step_hyp_4764
  obtain ⟨q, b', hq, -, polynomial_rings_eq_lem_1442, hqb⟩ := hinv g K γ (Fin s) (algebraMap ℚ K ∘ c) T Θ W f h_step_hyp_59764 hW hf h_step_hyp_62342 artin_galois_exists_of_submodule_matrix_lem h_step_hyp_58298
  by_cases h_step_hyp_54176 : mvpolyPolyDef_1352 c t ϑ f = 0
  swap
  · exact Or.inr h_step_hyp_54176
  left
  set R := Polynomial.C q - b' * f with hR
  have absDef_164 := Polynomial.modByMonic_add_div R W
  have h_step_hyp_12692 : mvpolyPolyDef_1352 (algebraMap ℚ K ∘ c) T Θ R = 0 := by
    simp only [mvpolyPolyDef_1352, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at hqb ⊢
    rw [hqb, sub_self]
  have h_step_hyp_8270 : mvpolyPolyDef_1352 (algebraMap ℚ K ∘ c) T Θ (R %ₘ W) = 0 := by
    rw [← absDef_164] at h_step_hyp_12692
    simp only [mvpolyPolyDef_1352, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h_step_hyp_12692 h_step_hyp_62342 ⊢
    rwa [h_step_hyp_62342, zero_mul, add_zero] at h_step_hyp_12692
  have h_step_hyp_40776 := artin_galois_exists_of_submodule_matrix_lem (R %ₘ W) (Polynomial.degree_modByMonic_lt R h_step_hyp_59764) h_step_hyp_8270
  have h_step_hyp_34962 : mvpolyPolyDef_1352 c t ϑ (R %ₘ W) = 0 :=
    polynomial_rings_eq_zero_of_mvpoly_poly_lem_186 ϑ fun k => polynomial_rings_eq_zero_of_mvpoly_poly_lem_46 hT t (h_step_hyp_40776 k)
  have hqt : abelianHeightsDef_36 c t q = 0 := by
    have h_step_hyp_9730 : mvpolyPolyDef_1352 c t ϑ R = 0 := by
      rw [← absDef_164]
      simp only [mvpolyPolyDef_1352, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h_step_hyp_34962 h_step_hyp_4764 ⊢
      rw [h_step_hyp_34962, h_step_hyp_4764, zero_mul, add_zero]
    simp only [mvpolyPolyDef_1352, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at h_step_hyp_9730 h_step_hyp_54176
    rwa [h_step_hyp_54176, mul_zero, sub_zero] at h_step_hyp_9730
  have ideal_mem_lem_130 : ∀ b, b ≤ G b := fun b => le_trans (Nat.le_mul_of_pos_right b (by omega)) (polynomial_rings_le_lem_54 hG b)
  have hB : G (G g) * (1 + g) ≤ G^[3] g :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((ideal_mem_lem_130 g).trans (ideal_mem_lem_130 (G g))) 1)) (polynomial_rings_le_lem_54 hG _)
  have hsum : ∑ l, ht (c l) ≤ g * H := by
    refine (Finset.sum_le_sum fun l _ => hc l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have h_discr_finrank_eq_hyp_2 : (G (G g) : ℝ) * (1 + g) ≤ (G^[3] g : ℕ) := by exact_mod_cast hB
  refine ⟨specialise c q, fun h0 => polynomial_rings_eq_lem_1442 ?_, ?_, fun α => ?_, ?_⟩
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_400, h0, map_zero]
  · exact (tot_deg_le_of_mvpoly_poly_lem_114 c q).trans (hq.1.trans ((ideal_mem_lem_130 _).trans (ideal_mem_lem_130 _)))
  · have hQ : QuotOfSize (G g) c (aeval c (mvpolyPolySuppDef_20 q α)) :=
      ⟨mvpolyPolySuppDef_20 q α, 1, polynomial_rings_prop_of_mvpoly_poly_lem_890 hq α, by simp [Bounded2, Nat.one_le_two_pow], by simp, by simp⟩
    rw [coeff_eq_of_mvpoly_poly_lem_176]
    refine (hquot (G g) ℚ γ c _ hQ).trans ?_
    calc (G (G g) : ℝ) * (1 + ∑ l, ht (c l)) ≤ G (G g) * ((1 + g) * H) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (G g) * (1 + g)) * H := by ring
      _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right h_discr_finrank_eq_hyp_2 (by linarith)
  · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_270]
    exact hqt

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
