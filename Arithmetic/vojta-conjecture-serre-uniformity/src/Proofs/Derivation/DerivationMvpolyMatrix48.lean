module
public import Proofs.Derivation.DerivationMatrixFinrankEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs2026
open Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open Fintype (card)

private theorem aux_lem_8868 {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ} (h : 𝒢.AuxNs1374 a X L 2) : 𝒢.AuxNs1374 a X L 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun H hH hS => h4 H hH ?_⟩
  obtain ⟨hd, hn⟩ := hS
  have aux_sym_2965 : size (L + aux_sym_4185 a 0) ≤ size (L + aux_sym_4185 a 2) :=
    DerivationMvpolyNs44.aux_sym_7553 (Nat.add_le_add_left (DerivationMvpolyNs44.aux_le_lem_2441 a (by norm_num)) L)
  exact ⟨hd.trans aux_sym_2965, hn.trans (Nat.pow_le_pow_right (by omega) aux_sym_2965)⟩

open MvPolynomial in
private theorem le_of_mvpoly_lem_32 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (P + Q) ≤ aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 P + aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 Q := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ)), R.support ⊆ S →
      aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 R = ∑ m ∈ S, (R.coeff m).natAbs := fun R S hS =>
    Finset.sum_subset hS fun m _ hm => by rw [mem_support_iff, not_not] at hm; rw [hm, Int.natAbs_zero]
  rw [key _ _ (support_add (p := P) (q := Q)), key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

open MvPolynomial in
private theorem mvpoly_sum_of_card_lem {κ : Type} [Fintype κ] {X L : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ L) (hκ : card κ ≤ 2 ^ L) :
    aux_sym_10678.AuxNs6472.aux_sym_270 X (size L) (∑ i : κ, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.X (Sum.inr (Sum.inr i)) :
      MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) := by
  classical
  have h4 : 4 ≤ size L := DerivationMvpolyNs44.aux_sym_7553 hL
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    simp only [totalDegree_X]
    omega
  · have h_step_12338 : ∀ i : κ, aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.X (Sum.inr (Sum.inr i)) :
        MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) ≤ 1 := by
      intro i
      simp only [MvPolynomial.X, monomial_mul_monomial, mul_one]
      unfold aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18
      rw [support_monomial]
      split_ifs <;> simp [coeff_monomial]
    have hsum : ∀ s : Finset κ, aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (∑ i ∈ s, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) *
        MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
        exact (le_of_mvpoly_lem_32 _ _).trans (by have := h_step_12338 j; omega)
    have h_step_3799 : L ≤ size L := by
      unfold size
      exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)
    calc aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 _ ≤ (Finset.univ : Finset κ).card := hsum _
      _ = card κ := Finset.card_univ
      _ ≤ 2 ^ L := hκ
      _ ≤ X ^ L := Nat.pow_le_pow_left hX L
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) h_step_3799

theorem of_derivation_card_lem_4 (h_step_18731 : derivationMvpolyLogDef) {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} {a X L : ℕ} {κ : Type}
    [Fintype κ] (t g : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hR : 𝒢.AuxNs1374 a X L 2) (hκ : 3 * card κ ≤ 2 ^ a)
    (ht : ∀ i, 𝒢.aux_sym_8954 X L (t i)) (hg : ∀ i, 𝒢.aux_sym_8954 X L (g i)) (hd : ∀ i, 𝒢.aux_sym_8954 X L (d (𝒢.T i))) :
    𝒢.aux_sym_8954 X (L + aux_sym_4185 a 3) (aux_sym_6468 t g d) := by
  classical
  obtain ⟨hsa, h_step_4123, hX, -⟩ := id hR
  have h_step_53332 := h_step_18731 F 𝒢 a X L
  have hc1 : 1 ≤ aux_sym_4185 a 2 := DerivationMvpolyNs44.aux_le_lem_9288 a 2
  set L₁ := L + aux_sym_4185 a 2 with hL₁
  let y : κ ⊕ κ ⊕ κ → 𝒢.K := Sum.elim g (Sum.elim (fun i => d (t i)) fun i => (t i)⁻¹)
  have hy : ∀ l, 𝒢.aux_sym_8954 X L₁ (y l) := by
    rintro (i | i | i)
    · exact DerivationMvpolyNs44.aux_sym_8761 (by omega) le_rfl (by omega) (hg i)
    · exact h_step_53332.2.2.2.2.2.1 (t i) d hR (ht i) hd
    ·
      exact DerivationMvpolyNs44.aux_sym_8761 (by omega) le_rfl (by omega) (h_step_53332.2.2.2.2.1 (t i) (aux_lem_8868 hR) (ht i)).2
  have hcard : card (κ ⊕ κ ⊕ κ) ≤ 2 ^ a := by simp only [Fintype.card_sum]; omega
  have h_step_30231 : card κ ≤ 2 ^ L₁ := (by omega : card κ ≤ 2 ^ a).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hP := (h_step_18731 F 𝒢 a X L₁).2.2.2.1 (κ ⊕ κ ⊕ κ) y _ hsa (by omega) hX hcard hy
    (mvpoly_sum_of_card_lem hX (by omega) h_step_30231)
  have heq : MvPolynomial.aeval y (∑ i : κ, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) *
      MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) = aux_sym_6468 t g d := by
    simp [aux_sym_6468, y, div_eq_mul_inv, mul_assoc]
  rw [heq] at hP
  have h_step_7159 : aux_sym_4185 a 2 + aux_sym_4185 a 1 ≤ aux_sym_4185 a 3 := DerivationMvpolyNs44.aux_le_lem_4532 a 2 1
  exact DerivationMvpolyNs44.aux_sym_8761 (by omega) le_rfl (by omega) hP

theorem matrix_eq_lem_34 {m m' n : Type} [Fintype m] [DecidableEq m] (M : Matrix m n ℚ) (σ : m' → m) :
    M.submatrix σ id = (Matrix.of fun y i => if i = σ y then (1 : ℚ) else 0) * M := by
  ext y l
  simp [Matrix.mul_apply]

theorem of_matrix_lem_154 (h_step_52494 : matrixDetDef_27) {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] (e : ι' ≃ ι)
    {x : ι → ℚ} {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : AuxNs6593 x V U G) :
    AuxNs6593 (x ∘ e) (V.submatrix id e) (U.submatrix id e) G := by
  classical
  have hx : (x ∘ e) ∘ e.symm = x := by funext l; simp
  refine h_step_52494.1 ι ι' κ κ β β (x ∘ e) e.symm V U (V.submatrix id e) (U.submatrix id e) 1 0 1 (Equiv.refl β) G G
    le_rfl ?_ ?_ (by simp) (by rw [hx]; exact h)
  · ext k l; simp
  · ext k l; simp

theorem of_derivation_lem_162 {𝒢 : Germ ℚ} {a X L : ℕ} {J : ℝ} {ι ι' β : Type} [Fintype ι] [Fintype ι'] [Fintype β]
    [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (e : ι' ≃ ι) (h : 𝒢.submoduleLinIndepDef_5 a X L J f v u) : 𝒢.submoduleLinIndepDef_5 a X L J (f ∘ e) v u := by
  obtain ⟨⟨⟨hcard, hreg⟩, hsum⟩, hind, hB, hinv⟩ := h
  refine ⟨⟨⟨(Fintype.card_congr e).le.trans hcard, fun l => hreg (e l)⟩, ?_⟩, ?_, hB, hinv⟩
  · rw [show (∑ l : ι', Height.logHeight₁ (𝒢.z.val ((f ∘ e) l))) = ∑ l : ι, Height.logHeight₁ (𝒢.z.val (f l)) from
      Equiv.sum_comp e fun l => Height.logHeight₁ (𝒢.z.val (f l))]
    exact hsum
  · have aux_sym_5181 : LinearMap.ker (LinearMap.funLeft ℚ ℚ e) = ⊥ :=
      LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective ℚ ℚ e e.surjective)
    exact hind.map' (LinearMap.funLeft ℚ ℚ e) aux_sym_5181

end aux_sym_5167.V.AuxNs1303.AuxNs2026
