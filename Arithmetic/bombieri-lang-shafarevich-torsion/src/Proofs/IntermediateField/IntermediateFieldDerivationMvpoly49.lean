import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly7

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786.C

open aux_sym_1422 aux_sym_2662 AuxNs1566 MvPolynomial
open AuxNs4326 (aux_sym_7125)

noncomputable section

abbrev optionDef_33 (n : ℕ) : Type := (Fin n × Fin 9) ⊕ Option (Fin n)

def complexOptionDef_5 {n : ℕ} (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (g : Fin n → Fin 4 → ℂ) : optionDef_33 n → ℂ :=
  Sum.elim (fun p => ![t p.1, P p.1, Q p.1, R p.1, auxDef_2825 Q R p.1, g p.1 0, g p.1 1, g p.1 2, g p.1 3] p.2) w

def aux_decl_502 {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) : Derivation K ℂ ℂ where
  toFun := D
  map_add' := D.map_add
  map_smul' := fun c z => show D ((c : ℂ) * z) = (c : ℂ) * D z by
    have h0 : D (c : ℂ) = 0 := D.map_algebraMap (⟨c, h c.2⟩ : k)
    rw [Derivation.leibniz, h0]
    simp
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem eq_of_intermediate_field_derivation_lem_5 {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) (z : ℂ) :
    aux_decl_502 h D z = D z := rfl

section AuxNs6552
variable {σ R : Type} [CommRing R]
theorem aux_lem_32235 {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p - q).totalDegree ≤ a := (totalDegree_sub p q).trans (max_le hp hq)
theorem aux_lem_14571 {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p + q).totalDegree ≤ a := (totalDegree_add p q).trans (max_le hp hq)
theorem aux_lem_10103 {p q : MvPolynomial σ R} (a b : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b)
    (h : a + b ≤ c) : (p * q).totalDegree ≤ c := (totalDegree_mul p q).trans ((add_le_add hp hq).trans h)
theorem aux_lem_17953 {p : MvPolynomial σ R} (a m : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (h : m * a ≤ c) :
    (p ^ m).totalDegree ≤ c := (totalDegree_pow p m).trans ((Nat.mul_le_mul_left m hp).trans h)
theorem mvpoly_le_lem_118 [Nontrivial R] (j : σ) {c : ℕ} (h : 1 ≤ c) : (X j : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_X]
  exact h
theorem aux_lem_19713 (r : R) {c : ℕ} : (C r : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_C]
  exact Nat.zero_le _
end AuxNs6552

theorem aux_le_lem_4389 (n δ : ℕ) (hδ : 2 ≤ δ) :
    (δ + 2 * (10 * n + 1) + 4) ^ (4 * (2 * (10 * n + 1)) + 8) ^ 2 ^ (2 * (10 * n + 1)) ≤ δ ^ ex n := by
  have h2 : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  set a := 2 * (10 * n + 1) with ha
  have aux_sym_6035 : 0 < δ := by omega
  have hB : δ + a + 4 ≤ δ ^ (a + 5) := by
    have h3 : a + 4 + 1 ≤ 2 ^ (a + 4) := h2 _
    calc δ + a + 4 ≤ δ * (a + 5) := by nlinarith
      _ ≤ δ * 2 ^ (a + 4) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ δ * δ ^ (a + 4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ _)
      _ = δ ^ (a + 5) := by ring
  have hn := h2 n
  have hc : 4 * a + 8 ≤ 2 ^ (n + 7) := by
    rw [pow_add]
    norm_num
    omega
  have hE : (4 * a + 8) ^ 2 ^ a ≤ 2 ^ ((n + 7) * 2 ^ a) := by
    rw [pow_mul 2 (n + 7) (2 ^ a)]
    exact Nat.pow_le_pow_left hc _
  have hd : (n + 7) * (2 ^ a + 1) ≤ 2 ^ 2 ^ (n + 8) := by
    have h4 : n + 7 ≤ 2 ^ (n + 3) := by rw [pow_add]; norm_num; omega
    have h5 : 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := a)
      omega
    have aux_sym_10106 : n + 3 + (a + 1) ≤ 2 ^ (n + 8) := by rw [pow_add]; norm_num; omega
    calc (n + 7) * (2 ^ a + 1) ≤ 2 ^ (n + 3) * 2 ^ (a + 1) := Nat.mul_le_mul h4 h5
      _ = 2 ^ (n + 3 + (a + 1)) := (pow_add 2 (n + 3) (a + 1)).symm
      _ ≤ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) aux_sym_10106
  have hex : AuxNs3786.ex n = 2 ^ 2 ^ 2 ^ (n + 8) := rfl
  calc (δ + a + 4) ^ (4 * a + 8) ^ 2 ^ a ≤ (δ ^ (a + 5)) ^ (4 * a + 8) ^ 2 ^ a := Nat.pow_le_pow_left hB _
    _ = δ ^ ((a + 5) * (4 * a + 8) ^ 2 ^ a) := by rw [← pow_mul]
    _ ≤ δ ^ AuxNs3786.ex n := Nat.pow_le_pow_right aux_sym_6035 (by
        rw [hex]
        calc (a + 5) * (4 * a + 8) ^ 2 ^ a ≤ 2 ^ (n + 7) * 2 ^ ((n + 7) * 2 ^ a) := Nat.mul_le_mul (by omega) hE
          _ = 2 ^ ((n + 7) * (2 ^ a + 1)) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) hd)

theorem aux_lem_6624 (h_step_12363 : intermediateFieldDerivationComplexDef_3) (aux_sym_5417 : auxDef_13449) : intermediateFieldDerivationComplexDef := by
  intro n δ K k x J T1 I h_step_15953 pos hδ
  classical
  have h_step_48542 := pos.aux_sym_4293
  have hKc : Countable K :=
    Function.Injective.countable (f := fun c : K => (⟨c, h_step_15953 c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨D, t, P, Q, R, w, a, g, hxr, hper⟩ := aux_sym_5417 n k x J T1 I pos
  have hcard : 2 * Fintype.card (optionDef_33 n) ≤ 2 * (10 * n + 1) := by
    simp only [optionDef_33, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    omega
  obtain ⟨h_step_52365, η, D', h_step_34816, hδ1, h_step_26590⟩ := h_step_12363 K (optionDef_33 n) (2 * (10 * n + 1)) (δ + 2 * (10 * n + 1) + 4)
    (complexOptionDef_5 t P Q R w g) (aux_decl_502 h_step_15953 D) hKc hcard (by omega) (by omega)
  obtain ⟨aux_sym_8644, D'', hC, h_step_24322, h_step_13358, h_step_39810⟩ := AuxNs3786.R.aux_decl_907 D'
  set y := complexOptionDef_5 t P Q R w g with h_step_11123
  set aux_sym_6546 : optionDef_33 n ⊕ optionDef_33 n → ℂ := Sum.elim η fun j => D' (η j) with h_step_16517
  set aux_sym_1357 : optionDef_33 n ⊕ optionDef_33 n → ℂ := Sum.elim y fun j => aux_decl_502 h_step_15953 D (y j) with h_step_29256
  have fwd : ∀ G : MvPolynomial (optionDef_33 n ⊕ optionDef_33 n) K, G.totalDegree ≤ 4 → aeval aux_sym_1357 G = 0 → aeval aux_sym_6546 G = 0 :=
    fun G hG hz => h_step_26590.2.1 G (hG.trans (by omega)) hz
  have bwd : ∀ G : MvPolynomial (optionDef_33 n ⊕ optionDef_33 n) K, aeval aux_sym_6546 G = 0 → aeval aux_sym_1357 G = 0 := fun G hz => h_step_26590.1 G hz
  let aux_sym_6265 : optionDef_33 n → MvPolynomial (optionDef_33 n ⊕ optionDef_33 n) K := fun j => X (Sum.inl j)
  let dX : optionDef_33 n → MvPolynomial (optionDef_33 n ⊕ optionDef_33 n) K := fun j => X (Sum.inr j)
  have h_step_27127 : ∀ j, aeval aux_sym_6546 (aux_sym_6265 j) = η j := fun j => by simp [aux_sym_6265, aux_sym_6546]
  have h_step_49554 : ∀ j, aeval aux_sym_6546 (dX j) = D' (η j) := fun j => by simp [dX, aux_sym_6546]
  have h_step_18795 : ∀ j, aeval aux_sym_1357 (aux_sym_6265 j) = y j := fun j => by simp [aux_sym_6265, aux_sym_1357]
  have h_step_29461 : ∀ j, aeval aux_sym_1357 (dX j) = D (y j) := fun j => by simp [dX, aux_sym_1357, eq_of_intermediate_field_derivation_lem_5]
  let aux_sym_9575 : Fin n → Fin 9 → optionDef_33 n := fun i e => Sum.inl (i, e)
  have aux_sym_5721 : ∀ i, y (aux_sym_9575 i 0) = t i ∧ y (aux_sym_9575 i 1) = P i ∧ y (aux_sym_9575 i 2) = Q i ∧ y (aux_sym_9575 i 3) = R i ∧
      y (aux_sym_9575 i 4) = auxDef_2825 Q R i ∧ y (aux_sym_9575 i 5) = g i 0 ∧ y (aux_sym_9575 i 6) = g i 1 ∧ y (aux_sym_9575 i 7) = g i 2 ∧
      y (aux_sym_9575 i 8) = g i 3 := fun i => by simp [h_step_11123, complexOptionDef_5, aux_sym_9575]
  have aux_sym_9856 : ∀ o, y (Sum.inr o) = w o := fun o => rfl
  have h_step_6833 : ∀ i, η (aux_sym_9575 i 2) ^ 3 ≠ η (aux_sym_9575 i 3) ^ 2 := by
    intro i h0
    have h1 := bwd (aux_sym_6265 (aux_sym_9575 i 2) ^ 3 - aux_sym_6265 (aux_sym_9575 i 3) ^ 2) (by
      simp only [map_sub, map_pow, h_step_27127]
      rw [h0, sub_self])
    simp only [map_sub, map_pow, h_step_18795, (aux_sym_5721 i).2.2.1, (aux_sym_5721 i).2.2.2.1] at h1
    exact (hper i).1.1 (sub_eq_zero.mp h1)
  have h_step_47960 : ∀ i, i ∉ J → D' (η (aux_sym_9575 i 0)) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (dX (aux_sym_9575 i 0)) (by rw [h_step_49554]; exact h0)
    rw [h_step_29461, (aux_sym_5721 i).1] at h1
    exact hi (((hper i).2.1).mp h1)
  have h_step_33510 : ∀ i, i ∉ J → η (aux_sym_9575 i 7) * η (Sum.inr (a i)) + η (aux_sym_9575 i 8) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (aux_sym_6265 (aux_sym_9575 i 7) * aux_sym_6265 (Sum.inr (a i)) + aux_sym_6265 (aux_sym_9575 i 8)) (by
      simp only [map_add, map_mul, h_step_27127]
      exact h0)
    simp only [map_add, map_mul, h_step_18795, (aux_sym_5721 i).2.2.2.2.2.2.2.1, (aux_sym_5721 i).2.2.2.2.2.2.2.2, aux_sym_9856] at h1
    exact ((hper i).2.2.2 hi).2.1 h1
  have hx' : ∀ i, η (aux_sym_9575 i 4) * (η (aux_sym_9575 i 2) ^ 3 - η (aux_sym_9575 i 3) ^ 2) - 1728 * η (aux_sym_9575 i 2) ^ 3 = 0 := by
    intro i
    have aux_sym_8921 : (aux_sym_6265 (aux_sym_9575 i 4) * (aux_sym_6265 (aux_sym_9575 i 2) ^ 3 - aux_sym_6265 (aux_sym_9575 i 3) ^ 2) -
        MvPolynomial.C 1728 * aux_sym_6265 (aux_sym_9575 i 2) ^ 3).totalDegree ≤ 4 := by
      apply aux_lem_32235
      · refine aux_lem_10103 1 3 (mvpoly_le_lem_118 _ le_rfl) ?_ le_rfl
        exact aux_lem_32235 (aux_lem_17953 1 3 (mvpoly_le_lem_118 _ le_rfl) le_rfl) (aux_lem_17953 1 2 (mvpoly_le_lem_118 _ le_rfl) (by norm_num))
      · exact aux_lem_10103 0 3 (aux_lem_19713 _) (aux_lem_17953 1 3 (mvpoly_le_lem_118 _ le_rfl) le_rfl) (by norm_num)
    have hz : aeval aux_sym_1357 (aux_sym_6265 (aux_sym_9575 i 4) * (aux_sym_6265 (aux_sym_9575 i 2) ^ 3 - aux_sym_6265 (aux_sym_9575 i 3) ^ 2) -
        MvPolynomial.C 1728 * aux_sym_6265 (aux_sym_9575 i 2) ^ 3) = 0 := by
      simp only [map_sub, map_mul, map_pow, h_step_18795, aeval_C, (aux_sym_5721 i).2.2.1, (aux_sym_5721 i).2.2.2.1, (aux_sym_5721 i).2.2.2.2.1]
      have aux_sym_8036 : Q i ^ 3 - R i ^ 2 ≠ 0 := sub_ne_zero.mpr (hper i).1.1
      rw [auxDef_2825, div_mul_cancel₀ _ aux_sym_8036]
      have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
      simp only [IntermediateField.algebraMap_apply, e]
      ring
    have h1 := fwd _ aux_sym_8921 hz
    simp only [map_sub, map_mul, map_pow, h_step_27127, aeval_C, IntermediateField.algebraMap_apply] at h1
    have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
    rw [e] at h1
    exact h1
  have aux_sym_755 : ((4 : K) : ℂ) = 4 := map_ofNat (algebraMap K ℂ) 4
  have aux_sym_8197 : ((6 : K) : ℂ) = 6 := map_ofNat (algebraMap K ℂ) 6
  have r1 : ∀ i, D' (η (aux_sym_9575 i 1)) = D' (η (aux_sym_9575 i 0)) * (η (aux_sym_9575 i 1) ^ 2 - η (aux_sym_9575 i 2)) := by
    intro i
    have h1 := fwd (dX (aux_sym_9575 i 1) - dX (aux_sym_9575 i 0) * (aux_sym_6265 (aux_sym_9575 i 1) ^ 2 - aux_sym_6265 (aux_sym_9575 i 2)))
      (aux_lem_32235 (mvpoly_le_lem_118 _ (by norm_num)) (aux_lem_10103 1 2 (mvpoly_le_lem_118 _ le_rfl)
        (aux_lem_32235 (aux_lem_17953 1 2 (mvpoly_le_lem_118 _ le_rfl) le_rfl) (mvpoly_le_lem_118 _ (by norm_num))) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, h_step_18795, h_step_29461, (aux_sym_5721 i).1, (aux_sym_5721 i).2.1, (aux_sym_5721 i).2.2.1]
        rw [(hper i).1.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, h_step_27127, h_step_49554] at h1
    exact sub_eq_zero.mp h1
  have r2 : ∀ i, D' (η (aux_sym_9575 i 2)) = D' (η (aux_sym_9575 i 0)) * (4 * (η (aux_sym_9575 i 1) * η (aux_sym_9575 i 2) - η (aux_sym_9575 i 3))) := by
    intro i
    have h1 := fwd (dX (aux_sym_9575 i 2) - dX (aux_sym_9575 i 0) * (MvPolynomial.C 4 * (aux_sym_6265 (aux_sym_9575 i 1) * aux_sym_6265 (aux_sym_9575 i 2) - aux_sym_6265 (aux_sym_9575 i 3))))
      (aux_lem_32235 (mvpoly_le_lem_118 _ (by norm_num)) (aux_lem_10103 1 2 (mvpoly_le_lem_118 _ le_rfl)
        (aux_lem_10103 0 2 (aux_lem_19713 _) (aux_lem_32235 (aux_lem_10103 1 1 (mvpoly_le_lem_118 _ le_rfl) (mvpoly_le_lem_118 _ le_rfl) le_rfl) (mvpoly_le_lem_118 _ (by norm_num)))
          le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, h_step_18795, h_step_29461, aeval_C, IntermediateField.algebraMap_apply, aux_sym_755,
          (aux_sym_5721 i).1, (aux_sym_5721 i).2.1, (aux_sym_5721 i).2.2.1, (aux_sym_5721 i).2.2.2.1]
        rw [(hper i).1.2.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, h_step_27127, h_step_49554, aeval_C, IntermediateField.algebraMap_apply, aux_sym_755] at h1
    exact sub_eq_zero.mp h1
  have aux_sym_1252 : ∀ i, D' (η (aux_sym_9575 i 3)) = D' (η (aux_sym_9575 i 0)) * (6 * (η (aux_sym_9575 i 1) * η (aux_sym_9575 i 3) - η (aux_sym_9575 i 2) ^ 2)) := by
    intro i
    have h1 := fwd (dX (aux_sym_9575 i 3) - dX (aux_sym_9575 i 0) * (MvPolynomial.C 6 * (aux_sym_6265 (aux_sym_9575 i 1) * aux_sym_6265 (aux_sym_9575 i 3) - aux_sym_6265 (aux_sym_9575 i 2) ^ 2)))
      (aux_lem_32235 (mvpoly_le_lem_118 _ (by norm_num)) (aux_lem_10103 1 2 (mvpoly_le_lem_118 _ le_rfl)
        (aux_lem_10103 0 2 (aux_lem_19713 _) (aux_lem_32235 (aux_lem_10103 1 1 (mvpoly_le_lem_118 _ le_rfl) (mvpoly_le_lem_118 _ le_rfl) le_rfl)
          (aux_lem_17953 1 2 (mvpoly_le_lem_118 _ le_rfl) le_rfl)) le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, h_step_18795, h_step_29461, aeval_C, IntermediateField.algebraMap_apply, aux_sym_8197,
          (aux_sym_5721 i).1, (aux_sym_5721 i).2.1, (aux_sym_5721 i).2.2.1, (aux_sym_5721 i).2.2.2.1]
        rw [(hper i).1.2.2.2]
        ring)
    simp only [map_sub, map_mul, map_pow, h_step_27127, h_step_49554, aeval_C, IntermediateField.algebraMap_apply, aux_sym_8197] at h1
    exact sub_eq_zero.mp h1
  have hg' : ∀ i (e : Fin 4), D' (η (aux_sym_9575 i (e.natAdd 5))) = 0 := by
    intro i e
    have h1 := fwd (dX (aux_sym_9575 i (e.natAdd 5))) (mvpoly_le_lem_118 _ (by norm_num)) (by
      rw [h_step_29461]
      fin_cases e
      · show D (y (aux_sym_9575 i 5)) = 0
        rw [(aux_sym_5721 i).2.2.2.2.2.1]; exact (hper i).2.2.1 0
      · show D (y (aux_sym_9575 i 6)) = 0
        rw [(aux_sym_5721 i).2.2.2.2.2.2.1]; exact (hper i).2.2.1 1
      · show D (y (aux_sym_9575 i 7)) = 0
        rw [(aux_sym_5721 i).2.2.2.2.2.2.2.1]; exact (hper i).2.2.1 2
      · show D (y (aux_sym_9575 i 8)) = 0
        rw [(aux_sym_5721 i).2.2.2.2.2.2.2.2]; exact (hper i).2.2.1 3)
    rwa [h_step_49554] at h1
  have h_step_6322 : ∀ i, i ∉ J → η (aux_sym_9575 i 0) * (η (aux_sym_9575 i 7) * η (Sum.inr (a i)) + η (aux_sym_9575 i 8)) =
      η (aux_sym_9575 i 5) * η (Sum.inr (a i)) + η (aux_sym_9575 i 6) := by
    intro i hi
    have h1 := fwd (aux_sym_6265 (aux_sym_9575 i 0) * (aux_sym_6265 (aux_sym_9575 i 7) * aux_sym_6265 (Sum.inr (a i)) + aux_sym_6265 (aux_sym_9575 i 8)) -
        (aux_sym_6265 (aux_sym_9575 i 5) * aux_sym_6265 (Sum.inr (a i)) + aux_sym_6265 (aux_sym_9575 i 6)))
      (aux_lem_32235 (aux_lem_10103 1 2 (mvpoly_le_lem_118 _ le_rfl) (aux_lem_14571 (aux_lem_10103 1 1 (mvpoly_le_lem_118 _ le_rfl) (mvpoly_le_lem_118 _ le_rfl) le_rfl)
        (mvpoly_le_lem_118 _ (by norm_num))) (by norm_num))
        (aux_lem_14571 (aux_lem_10103 1 1 (mvpoly_le_lem_118 _ le_rfl) (mvpoly_le_lem_118 _ le_rfl) (by norm_num)) (mvpoly_le_lem_118 _ (by norm_num))))
      (by
        simp only [map_sub, map_mul, map_add, h_step_18795, aux_sym_9856, (aux_sym_5721 i).1, (aux_sym_5721 i).2.2.2.2.2.1, (aux_sym_5721 i).2.2.2.2.2.2.1,
          (aux_sym_5721 i).2.2.2.2.2.2.2.1, (aux_sym_5721 i).2.2.2.2.2.2.2.2]
        rw [((hper i).2.2.2 hi).2.2]
        ring)
    simp only [map_sub, map_mul, map_add, h_step_27127] at h1
    exact sub_eq_zero.mp h1
  have hx0 : ∀ i, i ∈ J → D' (η (aux_sym_9575 i 4)) = 0 := by
    intro i hi
    obtain ⟨C0, -, aux_sym_9176, -⟩ := AuxNs3786.R.aux_decl_907 D
    have h_step_17201 : D (t i) = 0 := ((hper i).2.1).mpr hi
    have h_step_17208 : Q i ∈ C0 := (aux_sym_9176 _).mpr (by rw [(hper i).1.2.2.1, h_step_17201, zero_mul])
    have h_step_12408 : R i ∈ C0 := (aux_sym_9176 _).mpr (by rw [(hper i).1.2.2.2, h_step_17201, zero_mul])
    have hxm : auxDef_2825 Q R i ∈ C0 := by
      rw [auxDef_2825]
      exact div_mem (mul_mem (ofNat_mem C0 1728) (pow_mem h_step_17208 3)) (sub_mem (pow_mem h_step_17208 3) (pow_mem h_step_12408 2))
    have h1 := fwd (dX (aux_sym_9575 i 4)) (mvpoly_le_lem_118 _ (by norm_num)) (by
      rw [h_step_29461, (aux_sym_5721 i).2.2.2.2.1]
      exact (aux_sym_9176 _).mp hxm)
    rwa [h_step_49554] at h1
  have hc := AuxNs3786.R.aux_lem_1399 (f := fun i : Fin n => (Sum.inl (aux_sym_9575 i 4) : optionDef_33 n ⊕ optionDef_33 n))
    (fun i j h => by simpa [aux_sym_9575] using h) h_step_26590
  have e1 : (aux_sym_6546 ∘ fun i : Fin n => (Sum.inl (aux_sym_9575 i 4) : optionDef_33 n ⊕ optionDef_33 n)) = fun i => η (aux_sym_9575 i 4) := rfl
  have e2 : (aux_sym_1357 ∘ fun i : Fin n => (Sum.inl (aux_sym_9575 i 4) : optionDef_33 n ⊕ optionDef_33 n)) = auxDef_2825 Q R :=
    funext fun i => (aux_sym_5721 i).2.2.2.2.1
  rw [e1, e2] at hc
  refine ⟨h_step_52365, aux_sym_8644, D'', fun i => η (aux_sym_9575 i 0), fun i => η (aux_sym_9575 i 1), fun i => η (aux_sym_9575 i 2), fun i => η (aux_sym_9575 i 3),
    fun o => η (Sum.inr o), a, fun i => η (aux_sym_9575 i 4), hδ1.trans (aux_le_lem_4389 n δ hδ), ?_, h_step_39810, ?_, ?_, ?_, ?_,
    h_step_6833, ?_, ?_, ?_⟩
  · intro z
    rw [hC z, h_step_24322]
  · intro c
    exact (hC _).mpr (D'.map_algebraMap c)
  · refine ⟨fun G hG => ?_, fun G hd hG => ?_, hc.2.2⟩
    · have h1 := hc.1 G hG
      have h2 := (hxr (MvPolynomial.map (IntermediateField.inclusion h_step_15953 : K →+* k) G)).mp
        (by rw [aux_sym_2662.Z.IntermediateFieldMvpolyNs10.intermediate_field_mvpoly_of_complex_lem]; exact h1)
      rwa [aux_sym_2662.Z.IntermediateFieldMvpolyNs10.intermediate_field_mvpoly_of_complex_lem] at h2
    · have h1 := (hxr (MvPolynomial.map (IntermediateField.inclusion h_step_15953 : K →+* k) G)).mpr
        (by rw [aux_sym_2662.Z.IntermediateFieldMvpolyNs10.intermediate_field_mvpoly_of_complex_lem]; exact hG)
      rw [aux_sym_2662.Z.IntermediateFieldMvpolyNs10.intermediate_field_mvpoly_of_complex_lem] at h1
      exact hc.2.1 G (hd.trans (by omega)) h1
  · funext i
    show η (aux_sym_9575 i 4) = 1728 * η (aux_sym_9575 i 2) ^ 3 / (η (aux_sym_9575 i 2) ^ 3 - η (aux_sym_9575 i 3) ^ 2)
    rw [eq_div_iff (sub_ne_zero.mpr (h_step_6833 i))]
    linear_combination hx' i
  · intro i hi
    rw [h_step_24322]
    exact h_step_47960 i hi
  · intro i
    rw [h_step_24322]
    exact ⟨r1 i, r2 i, aux_sym_1252 i⟩
  · intro i hi
    exact (hC _).mpr (hx0 i hi)
  · intro i hi
    refine ⟨((hper i).2.2.2 hi).1, ?_⟩
    have aux_sym_8407 : ∀ e : Fin 4, η (aux_sym_9575 i (e.natAdd 5)) ∈ IntermediateField.adjoin aux_sym_8644 {η (Sum.inr (a i))} := fun e =>
      IntermediateField.algebraMap_mem _ (⟨_, (hC _).mpr (hg' i e)⟩ : aux_sym_8644)
    have aux_sym_6691 := IntermediateField.mem_adjoin_simple_self aux_sym_8644 (η (Sum.inr (a i)))
    have ht : η (aux_sym_9575 i 0) = (η (aux_sym_9575 i 5) * η (Sum.inr (a i)) + η (aux_sym_9575 i 6)) /
        (η (aux_sym_9575 i 7) * η (Sum.inr (a i)) + η (aux_sym_9575 i 8)) := eq_div_of_mul_eq (h_step_33510 i hi) (h_step_6322 i hi)
    show η (aux_sym_9575 i 0) ∈ _
    rw [ht]
    exact div_mem (add_mem (mul_mem (aux_sym_8407 0) aux_sym_6691) (aux_sym_8407 1)) (add_mem (mul_mem (aux_sym_8407 2) aux_sym_6691) (aux_sym_8407 3))

theorem aux_lem_21330 : intermediateFieldDerivationComplexDef_3 → auxDef_4220 → auxDef_13449 → auxDef_5472 → auxDef_2668 := aux_lem_17682 aux_lem_6624

end

end AuxNs3786.C
