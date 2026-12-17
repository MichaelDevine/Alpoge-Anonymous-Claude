import Proofs.NumberField.NumberFieldMvpolyPoly18

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open Fintype (card)

variable {F : Type} [Field F] {γ : Type} [Fintype γ] {s : ℕ}

private def coeffSumDef_13 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_mvpoly_lem_47 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    coeffSumDef_13 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem le_of_mvpoly_lem_36 {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffSumDef_13 (P + Q) ≤ coeffSumDef_13 P + coeffSumDef_13 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_47 (P + Q) support_add, coeff_sum_eq_of_mvpoly_lem_47 P Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_47 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem sum_le_of_mvpoly_finset_lem_15 {σ ι : Type} (S : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    coeffSumDef_13 (∑ i ∈ S, P i) ≤ ∑ i ∈ S, coeffSumDef_13 (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coeffSumDef_13]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_36 _ _).trans (Nat.add_le_add_left ih _)

private theorem aux_lem_23678 {σ : Type} (n : σ →₀ ℕ) (a : ℤ) : coeffSumDef_13 (monomial n a) ≤ a.natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_47 _ support_monomial_subset]
  simp

private def finsuppDef_15 (m : γ ⊕ Fin s →₀ ℕ) : γ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => m (.inl k)

private def finsuppDef_10 (m : γ ⊕ Fin s →₀ ℕ) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m (.inr i)

private theorem sum_le_lem_127 (m : γ ⊕ Fin s →₀ ℕ) :
    ((finsuppDef_15 m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [finsuppDef_15]

private theorem sum_le_lem_364 (m : γ ⊕ Fin s →₀ ℕ) :
    ((finsuppDef_10 m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [finsuppDef_10]

private def aux_sym_9076 (c : γ → F) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) F :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
private theorem aeval_eq_of_mvpoly_lem_60 {A : Type} [CommRing A] [Algebra F A] (c : γ → F) (x : Fin s → A)
    (p : MvPolynomial (γ ⊕ Fin s) ℤ) : aux_sym_636 (algebraMap F A ∘ c) x p = aeval x (aux_sym_9076 c p) := by
  have h : aux_sym_636 (algebraMap F A ∘ c) x = (aeval x).toRingHom.comp (aux_sym_9076 c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [aux_sym_636, aux_sym_9076]
    · rintro (k | i) <;> simp [aux_sym_636, aux_sym_9076]
  exact RingHom.congr_fun h p

omit [Fintype γ] in
private theorem eval_eq_of_mvpoly_lem_14 (c : γ → F) (t : Fin s → F) (p : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aux_sym_636 c t p = eval t (aux_sym_9076 c p) := by
  simpa [coe_aeval_eq_eval] using aeval_eq_of_mvpoly_lem_60 c t p

private theorem aeval_lem_72 (c : γ → F) (m : γ ⊕ Fin s →₀ ℕ) (a : ℤ) :
    aux_sym_9076 c (monomial m a) = monomial (finsuppDef_10 m) (aeval c (monomial (finsuppDef_15 m) a)) := by
  rw [aux_sym_9076, coe_eval₂Hom, eval₂_monomial, aeval_monomial, monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [finsuppDef_15, finsuppDef_10, map_prod, map_pow, mul_assoc]

private theorem coeff_aeval_eq_of_mvpoly_lem_24 (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aux_sym_9076 c q = ∑ m ∈ q.support, monomial (finsuppDef_10 m) (aeval c (monomial (finsuppDef_15 m) (q.coeff m))) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  simp only [aeval_lem_72]

open Classical in
private def sumDef_50 (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) : MvPolynomial γ ℤ :=
  ∑ m ∈ q.support, if finsuppDef_10 m = α then monomial (finsuppDef_15 m) (q.coeff m) else 0

private theorem coeff_of_mvpoly_lem_12 (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) :
    (aux_sym_9076 c q).coeff α = aeval c (sumDef_50 q α) := by
  classical
  rw [coeff_aeval_eq_of_mvpoly_lem_24, sumDef_50, coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial]
  split_ifs <;> simp_all

private theorem mvpoly_le_lem_112 (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (aux_sym_9076 c q).totalDegree ≤ q.totalDegree := by
  rw [coeff_aeval_eq_of_mvpoly_lem_24]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((sum_le_lem_364 m).trans (le_totalDegree hm))

private theorem aux_lem_26524 {e : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : aux_sym_388 e q) (α : Fin s →₀ ℕ) :
    aux_sym_388 e (sumDef_50 q α) := by
  classical
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_), ?_⟩
  · split_ifs
    · exact (totalDegree_monomial_le _ _).trans ((sum_le_lem_127 m).trans ((le_totalDegree hm).trans hq.1))
    · simp
  · refine (sum_le_of_mvpoly_finset_lem_15 _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans hq.2)
    split_ifs
    · exact aux_lem_23678 _ _
    · simp [coeffSumDef_13]

omit [Fintype γ] in
private theorem eq_zero_of_mvpoly_poly_lem_14 {c : γ → F} {t : Fin s → F} (ϑ : F)
    {p : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : ∀ k, aux_sym_636 c t (p.coeff k) = 0) : mvpolyPolyEvalDef_14 c t ϑ p = 0 := by
  simp [mvpolyPolyEvalDef_14, Polynomial.eval₂_eq_sum_range, h]

omit [Fintype γ] in
private theorem eq_zero_of_mvpoly_alg_hom_lem_3 {K : Type} [Field K] [Algebra F K] {c : γ → F} {T : Fin s → K}
    (hT : AlgebraicIndependent F T) (t : Fin s → F) {p : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hp : aux_sym_636 (algebraMap F K ∘ c) T p = 0) : aux_sym_636 c t p = 0 := by
  rw [aeval_eq_of_mvpoly_lem_60] at hp
  rw [eval_eq_of_mvpoly_lem_14, (map_eq_zero_iff _ hT).mp hp, map_zero]

private theorem aux_le_lem_253 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : b * (1 + b) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h2 : 2 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
  calc b * (1 + b) ≤ (a + b + 2) * (a + b + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (a + b + 2) ^ 2 := (sq _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h2

theorem aux_lem_1418 : auxDef_831 := by
  intro _ a G hG hinv hquot F γ _ _ _ s g W f c H K _ _ T Θ t ϑ hγ h_step_52881 hW hf hH hc hT h_step_55198 aux_sym_2099 h_step_51596 h_step_4185
  obtain ⟨q, b', hq, -, aux_sym_2439, hqb⟩ := hinv g K γ (Fin s) (algebraMap F K ∘ c) T Θ W f h_step_52881 hW hf h_step_55198 aux_sym_2099 h_step_51596
  by_cases h_step_47958 : mvpolyPolyEvalDef_14 c t ϑ f = 0
  swap
  · exact Or.inr h_step_47958
  left
  set R := Polynomial.C q - b' * f with hR
  have aux_sym_3024 := Polynomial.modByMonic_add_div R W
  have h_step_11209 : mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) T Θ R = 0 := by
    simp only [mvpolyPolyEvalDef_14, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at hqb ⊢
    rw [hqb, sub_self]
  have h_step_7260 : mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) T Θ (R %ₘ W) = 0 := by
    rw [← aux_sym_3024] at h_step_11209
    simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h_step_11209 h_step_55198 ⊢
    rwa [h_step_55198, zero_mul, add_zero] at h_step_11209
  have h_step_36023 := aux_sym_2099 (R %ₘ W) (Polynomial.degree_modByMonic_lt R h_step_52881) h_step_7260
  have h_step_30823 : mvpolyPolyEvalDef_14 c t ϑ (R %ₘ W) = 0 :=
    eq_zero_of_mvpoly_poly_lem_14 ϑ fun k => eq_zero_of_mvpoly_alg_hom_lem_3 hT t (h_step_36023 k)
  have hqt : aux_sym_636 c t q = 0 := by
    have h_step_8560 : mvpolyPolyEvalDef_14 c t ϑ R = 0 := by
      rw [← aux_sym_3024]
      simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h_step_30823 h_step_4185 ⊢
      rw [h_step_30823, h_step_4185, zero_mul, add_zero]
    simp only [mvpolyPolyEvalDef_14, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at h_step_8560 h_step_47958
    rwa [h_step_47958, mul_zero, sub_zero] at h_step_8560
  have aux_sym_6294 : ∀ b, b ≤ G b := fun b => le_trans (Nat.le_mul_of_pos_right b (by omega)) (aux_le_lem_253 hG b)
  have hB : G (G g) * (1 + g) ≤ G^[3] g :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((aux_sym_6294 g).trans (aux_sym_6294 (G g))) 1)) (aux_le_lem_253 hG _)
  have hsum : ∑ l, ht (c l) ≤ g * H := by
    refine (Finset.sum_le_sum fun l _ => hc l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have h_step_49886 : (G (G g) : ℝ) * (1 + g) ≤ (G^[3] g : ℕ) := by exact_mod_cast hB
  refine ⟨aux_sym_9076 c q, fun h0 => aux_sym_2439 ?_, ?_, fun α => ?_, ?_⟩
  · rw [aeval_eq_of_mvpoly_lem_60, h0, map_zero]
  · exact (mvpoly_le_lem_112 c q).trans (hq.1.trans ((aux_sym_6294 _).trans (aux_sym_6294 _)))
  · have hQ : AuxNs6360 (G g) c (aeval c (sumDef_50 q α)) :=
      ⟨sumDef_50 q α, 1, aux_lem_26524 hq α, by simp [aux_sym_388, Nat.one_le_two_pow], by simp, by simp⟩
    rw [coeff_of_mvpoly_lem_12]
    refine (hquot (G g) F γ c _ hQ).trans ?_
    calc (G (G g) : ℝ) * (1 + ∑ l, ht (c l)) ≤ G (G g) * ((1 + g) * H) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (G g) * (1 + g)) * H := by ring
      _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right h_step_49886 (by linarith)
  · rw [← eval_eq_of_mvpoly_lem_14]
    exact hqt

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
