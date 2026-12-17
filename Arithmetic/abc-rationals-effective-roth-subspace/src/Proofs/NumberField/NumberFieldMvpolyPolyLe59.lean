import Proofs.WittVector.WittNumberFieldPlace17

noncomputable section
namespace aux_sym_4781.AuxNs508.AuxNs5994

open MvPolynomial NumberField _root_.aux_sym_4157
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

theorem aux_sym_5016 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem aux_le_lem_9836 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem aux_le_lem_5421 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i j : ℕ} (b : ℕ) (h : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (aux_sym_5016 hG b) h

theorem aux_le_lem_6918 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {x y i j m b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i < m) (hj : j < m) : x + y ≤ G^[m] b ∧ x * y ≤ G^[m] b := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hx' := hx.trans (aux_le_lem_5421 hG b (Nat.lt_succ_iff.mp hi))
  have hy' := hy.trans (aux_le_lem_5421 hG b (Nat.lt_succ_iff.mp hj))
  have h2 := aux_le_lem_9836 hG (G^[m] b)
  rw [Function.iterate_succ_apply']
  constructor <;> nlinarith

end Bounds

section AuxNs6858
variable {ι : Type}

theorem coeff_sum_le_of_mvpoly_lem_11 (P Q : MvPolynomial ι ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by simp [notMem_support_iff.mp ha]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem coeff_sum_le_of_mvpoly_lem_26 {κ : Type} (s : Finset κ) (P : κ → MvPolynomial ι ℤ) :
    ∑ a ∈ (∑ i ∈ s, P i).support, ((∑ i ∈ s, P i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (P i).support, ((P i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_sum_le_of_mvpoly_lem_11 _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_sum_le_lem_13 (a : ι →₀ ℕ) (m : ℤ) :
    ∑ b ∈ (monomial a m).support, ((monomial a m).coeff b).natAbs ≤ m.natAbs := by
  classical
  rw [support_monomial]
  split_ifs <;> simp

theorem coeff_sum_le_of_mvpoly_lem_18 (P : MvPolynomial ι ℤ) (k : ℕ) :
    ∑ a ∈ (rename some P * X none ^ k).support, ((rename some P * X none ^ k).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  have h : rename some P * X none ^ k =
      ∑ a ∈ P.support, monomial (Finsupp.mapDomain some a + Finsupp.single none k) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, rename_monomial, Finset.sum_mul, X_pow_eq_monomial, monomial_mul_monomial,
      mul_one]
  rw [h]
  exact (coeff_sum_le_of_mvpoly_lem_26 _ _).trans
    (Finset.sum_le_sum fun a _ => coeff_sum_le_lem_13 _ _)

theorem of_mvpoly_lem_223 {g : ℕ} {P : MvPolynomial ι ℤ} (h : aux_sym_5167.V.aux_sym_7037.aux_sym_388 g P) :
    aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (rename some P) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.1, le_trans ?_ h.2⟩
  simpa using coeff_sum_le_of_mvpoly_lem_18 P 0

def mvpolyPolyFinsetDef_8 (g : ℕ) (q : Polynomial (MvPolynomial ι ℤ)) : MvPolynomial (Option ι) ℤ :=
  ∑ k ∈ Finset.range (g + 1), rename some (q.coeff k) * X none ^ k

theorem of_mvpoly_poly_lem_48 {g : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (h : aux_sym_5167.V.aux_sym_7037.AuxNs4315 g q) :
    aux_sym_5167.V.aux_sym_7037.aux_sym_388 (2 * g) (mvpolyPolyFinsetDef_8 g q) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_), ?_⟩
  · have hk' : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (rename some (q.coeff k) * X none ^ k).totalDegree
        ≤ (rename some (q.coeff k)).totalDegree +
            (X (none : Option ι) ^ k : MvPolynomial _ ℤ).totalDegree :=
          totalDegree_mul _ _
      _ ≤ g + k :=
          Nat.add_le_add ((totalDegree_rename_le _ _).trans (h.2 k).1) (by rw [totalDegree_X_pow])
      _ ≤ 2 * g := by omega
  · calc _ ≤ ∑ k ∈ Finset.range (g + 1),
          ∑ a ∈ (rename some (q.coeff k) * X none ^ k).support,
            ((rename some (q.coeff k) * X none ^ k).coeff a).natAbs := coeff_sum_le_of_mvpoly_lem_26 _ _
      _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g :=
          Finset.sum_le_sum fun k _ => (coeff_sum_le_of_mvpoly_lem_18 _ _).trans (h.2 k).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
      _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

variable {γ F : Type} [Field F]

theorem aeval_of_mvpoly_lem_22 (c : γ → F) (t : ι → F) (ϑ : F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t)) (rename some P) =
      aux_sym_416 c t P := by
  rw [aeval_rename, aeval_eq_eval₂Hom, algebraMap_int_eq]
  rfl

theorem option_aeval_of_mvpoly_lem_4 (c : γ → F) (t : ι → F) (ϑ : F) {g : ℕ}
    {q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h : q.natDegree ≤ g) :
    aeval (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t)) (mvpolyPolyFinsetDef_8 g q) =
      mvpolyPolyEvalDef_8 c t ϑ q := by
  rw [mvpolyPolyEvalDef_8, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le h), mvpolyPolyFinsetDef_8,
      map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_of_mvpoly_lem_22, aeval_X]
  rfl

end AuxNs6858
section Growth
variable {ι : Type}

theorem aux_lem_27466 {g g' : ℕ} {P : MvPolynomial ι ℤ} (hg : g ≤ g') (h : aux_sym_5167.V.aux_sym_7037.aux_sym_388 g P) :
    aux_sym_5167.V.aux_sym_7037.aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem aux_lem_7283 {g g' : ℕ} {q : Polynomial (MvPolynomial ι ℤ)} (hg : g ≤ g')
    (h : aux_sym_5167.V.aux_sym_7037.AuxNs4315 g q) : aux_sym_5167.V.aux_sym_7037.AuxNs4315 g' q :=
  ⟨h.1.trans hg, fun k => aux_lem_27466 hg (h.2 k)⟩

theorem aux_lem_21422 {γ ζ φ : Type} {g g' : ℕ} {𝒜 : AuxNs3197 γ ι ζ φ} (hg : g ≤ g')
    (h : auxDef_1466 g 𝒜) : auxDef_1466 g' 𝒜 :=
  ⟨aux_lem_27466 hg h.1, aux_lem_7283 hg h.2.1, fun f i => aux_lem_7283 hg (h.2.2.1 f i),
    fun f => aux_lem_7283 hg (h.2.2.2 f)⟩

end Growth

theorem card_option_le_of_number_field_lem {G : ℕ → ℕ} (quot : aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_3 G) {γ ι F : Type} [Fintype γ]
    [Fintype ι] [Field F] [NumberField F] {g : ℕ} {J : ℝ} (aux_sym_5952 : 1 ≤ J) {D : MvPolynomial (γ ⊕ ι) ℤ}
    {q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_step_5815 : aux_sym_5167.V.aux_sym_7037.aux_sym_388 g D)
    (hq : aux_sym_5167.V.aux_sym_7037.AuxNs4315 g q)
    {c : γ → F} {t : ι → F} {ϑ : F} (hc : ∀ j, ht (c j) ≤ g * J) (ht' : ∀ l, ht (t l) ≤ g * J)
    (aux_sym_4395 : ht ϑ ≤ g * J) (hD : aux_sym_416 c t D ≠ 0) :
    ht (mvpolyPolyEvalDef_8 c t ϑ q / aux_sym_416 c t D) ≤
      ((G (2 * g) * (1 + card (Option (γ ⊕ ι)) * g) : ℕ) : ℝ) * J := by
  have hx : aux_sym_5167.V.aux_sym_7037.AuxNs6360 (2 * g) (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t))
      (mvpolyPolyEvalDef_8 c t ϑ q / aux_sym_416 c t D) := by
    refine ⟨mvpolyPolyFinsetDef_8 g q, rename some D, of_mvpoly_poly_lem_48 hq,
      aux_lem_27466 (by omega) (of_mvpoly_lem_223 h_step_5815), ?_, ?_⟩
    · rwa [aeval_of_mvpoly_lem_22]
    · rw [aeval_of_mvpoly_lem_22, option_aeval_of_mvpoly_lem_4 c t ϑ hq.1, mul_div_cancel₀ _ hD]
  have hsum : ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t)) ≤
      card (Option (γ ⊕ ι)) * (g * J) := by
    calc ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t)) ≤ ∑ _o : Option (γ ⊕ ι), (g : ℝ) * J :=
          Finset.sum_le_sum fun o _ => by rcases o with _ | j | l; exacts [aux_sym_4395, hc j, ht' l]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_41509 : (0 : ℝ) ≤ G (2 * g) := Nat.cast_nonneg _
  have h_step_24254 : 0 ≤ (card (Option (γ ⊕ ι)) : ℝ) * g * (J - 1) := by
    have : (0 : ℝ) ≤ J - 1 := by linarith
    positivity
  calc ht (mvpolyPolyEvalDef_8 c t ϑ q / aux_sym_416 c t D)
      ≤ G (2 * g) * (1 + ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t))) := quot _ _ _ _ _ hx
    _ ≤ G (2 * g) * (1 + card (Option (γ ⊕ ι)) * (g * J)) := by gcongr
    _ ≤ G (2 * g) * ((1 + card (Option (γ ⊕ ι)) * g) * J) := by gcongr; nlinarith
    _ = _ := by push_cast; ring

end aux_sym_4781.AuxNs508.AuxNs5994
