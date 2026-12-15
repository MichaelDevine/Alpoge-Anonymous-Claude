import Mathlib
import Proofs.ArtinGalois.CArtinGaloisLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714.C

open PolynomialRingsNs360 TensorLiouvilleNs66 MatrixLinearNs610 MvPolynomial
open PolynomialRingsNs1492 (mvpolyPolyIdealDef_142)

noncomputable section

abbrev ArtinGaloisStruct164 (n : ℕ) : Type := (Fin n × Fin 9) ⊕ Option (Fin n)

def IsArtinGaloisLePred90 {n : ℕ} (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (g : Fin n → Fin 4 → ℂ) : ArtinGaloisStruct164 n → ℂ :=
  Sum.elim (fun p => ![t p.1, P p.1, Q p.1, R p.1, mvpolyPolyDef_302 Q R p.1, g p.1 0, g p.1 1, g p.1 2, g p.1 3] p.2) w

def artinGaloisDef_194 {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) : Derivation K ℂ ℂ where
  toFun := D
  map_add' := D.map_add
  map_smul' := fun c z => show D ((c : ℂ) * z) = (c : ℂ) * D z by
    have h0 : D (c : ℂ) = 0 := D.map_algebraMap (⟨c, h c.2⟩ : k)
    rw [Derivation.leibniz, h0]
    simp
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem artin_galois_eq_lem_5342 {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) (z : ℂ) :
    artinGaloisDef_194 h D z = D z := rfl

section PolynomialRingsLemmasNs
variable {σ R : Type} [CommRing R]
theorem tot_deg_le_of_mvpoly_poly_lem_356 {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p - q).totalDegree ≤ a := (totalDegree_sub p q).trans (max_le hp hq)
theorem integral_lt_lem_6 {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p + q).totalDegree ≤ a := (totalDegree_add p q).trans (max_le hp hq)
theorem zmod_eq_lem_358 {p q : MvPolynomial σ R} (a b : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b)
    (h : a + b ≤ c) : (p * q).totalDegree ≤ c := (totalDegree_mul p q).trans ((add_le_add hp hq).trans h)
theorem tot_deg_le_of_mvpoly_poly_lem_204 {p : MvPolynomial σ R} (a m : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (h : m * a ≤ c) :
    (p ^ m).totalDegree ≤ c := (totalDegree_pow p m).trans ((Nat.mul_le_mul_left m hp).trans h)
theorem mvpoly_poly_tot_deg_le_lem_78 [Nontrivial R] (j : σ) {c : ℕ} (h : 1 ≤ c) : (X j : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_X]
  exact h
theorem mvpoly_poly_tot_deg_le_lem_164 (r : R) {c : ℕ} : (C r : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_C]
  exact Nat.zero_le _
end PolynomialRingsLemmasNs

theorem artin_galois_le_lem_1504 (n δ : ℕ) (hδ : 2 ≤ δ) :
    (δ + 2 * (10 * n + 1) + 4) ^ (4 * (2 * (10 * n + 1)) + 8) ^ 2 ^ (2 * (10 * n + 1)) ≤ δ ^ ex n := by
  have h2 : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  set a := 2 * (10 * n + 1) with ha
  have prop_fld_1244 : 0 < δ := by omega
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
    have core_arithmetic_eq_lem_23628 : n + 3 + (a + 1) ≤ 2 ^ (n + 8) := by rw [pow_add]; norm_num; omega
    calc (n + 7) * (2 ^ a + 1) ≤ 2 ^ (n + 3) * 2 ^ (a + 1) := Nat.mul_le_mul h4 h5
      _ = 2 ^ (n + 3 + (a + 1)) := (pow_add 2 (n + 3) (a + 1)).symm
      _ ≤ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) core_arithmetic_eq_lem_23628
  have hex : ArtinGaloisNs1714.ex n = 2 ^ 2 ^ 2 ^ (n + 8) := rfl
  calc (δ + a + 4) ^ (4 * a + 8) ^ 2 ^ a ≤ (δ ^ (a + 5)) ^ (4 * a + 8) ^ 2 ^ a := Nat.pow_le_pow_left hB _
    _ = δ ^ ((a + 5) * (4 * a + 8) ^ 2 ^ a) := by rw [← pow_mul]
    _ ≤ δ ^ ArtinGaloisNs1714.ex n := Nat.pow_le_pow_right prop_fld_1244 (by
        rw [hex]
        calc (a + 5) * (4 * a + 8) ^ 2 ^ a ≤ 2 ^ (n + 7) * 2 ^ ((n + 7) * 2 ^ a) := Nat.mul_le_mul (by omega) hE
          _ = 2 ^ ((n + 7) * (2 ^ a + 1)) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) hd)

theorem artin_galois_eq_lem_2048 (h_step_hyp_14014 : IsCardExistsPred80) (diff_on_diff_exists_lem_8 : IsPolynomialRingsEqPred1598) : IsArtinGaloisIffPred2 := by
  intro n δ K k x J T1 I h_le_hyp_4358 pos hδ
  classical
  have h_cont_hyp_248 := pos.card_le_of_mvpoly_poly_lem_20
  have hKc : Countable K :=
    Function.Injective.countable (f := fun c : K => (⟨c, h_le_hyp_4358 c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨D, t, P, Q, R, w, a, g, hxr, hper⟩ := diff_on_diff_exists_lem_8 n k x J T1 I pos
  have hcard : 2 * Fintype.card (ArtinGaloisStruct164 n) ≤ 2 * (10 * n + 1) := by
    simp only [ArtinGaloisStruct164, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    omega
  obtain ⟨h_step_hyp_59176, η, D', h_step_hyp_39402, hδ1, h_step_hyp_30112⟩ := h_step_hyp_14014 K (ArtinGaloisStruct164 n) (2 * (10 * n + 1)) (δ + 2 * (10 * n + 1) + 4)
    (IsArtinGaloisLePred90 t P Q R w g) (artinGaloisDef_194 h_le_hyp_4358 D) hKc hcard (by omega) (by omega)
  obtain ⟨mvpolyPolyDef_1138, D'', hC, h_step_hyp_27502, h_step_hyp_15130, h_step_hyp_45086⟩ := ArtinGaloisNs1714.R.artin_galois_iff_lem_692 D'
  set y := IsArtinGaloisLePred90 t P Q R w g with h_step_hyp_12596
  set IsAbsLePred110 : ArtinGaloisStruct164 n ⊕ ArtinGaloisStruct164 n → ℂ := Sum.elim η fun j => D' (η j) with h_step_hyp_18690
  set complexAnalyticDef_22 : ArtinGaloisStruct164 n ⊕ ArtinGaloisStruct164 n → ℂ := Sum.elim y fun j => artinGaloisDef_194 h_le_hyp_4358 D (y j) with h_step_hyp_33202
  have fwd : ∀ G : MvPolynomial (ArtinGaloisStruct164 n ⊕ ArtinGaloisStruct164 n) K, G.totalDegree ≤ 4 → aeval complexAnalyticDef_22 G = 0 → aeval IsAbsLePred110 G = 0 :=
    fun G hG hz => h_step_hyp_30112.2.1 G (hG.trans (by omega)) hz
  have bwd : ∀ G : MvPolynomial (ArtinGaloisStruct164 n ⊕ ArtinGaloisStruct164 n) K, aeval IsAbsLePred110 G = 0 → aeval complexAnalyticDef_22 G = 0 := fun G hz => h_step_hyp_30112.1 G hz
  let wittSubspaceDef_596 : ArtinGaloisStruct164 n → MvPolynomial (ArtinGaloisStruct164 n ⊕ ArtinGaloisStruct164 n) K := fun j => X (Sum.inl j)
  let dX : ArtinGaloisStruct164 n → MvPolynomial (ArtinGaloisStruct164 n ⊕ ArtinGaloisStruct164 n) K := fun j => X (Sum.inr j)
  have h_step_hyp_30728 : ∀ j, aeval IsAbsLePred110 (wittSubspaceDef_596 j) = η j := fun j => by simp [wittSubspaceDef_596, IsAbsLePred110]
  have h_step_hyp_55956 : ∀ j, aeval IsAbsLePred110 (dX j) = D' (η j) := fun j => by simp [dX, IsAbsLePred110]
  have h_mem_hyp_1520 : ∀ j, aeval complexAnalyticDef_22 (wittSubspaceDef_596 j) = y j := fun j => by simp [wittSubspaceDef_596, complexAnalyticDef_22]
  have h_step_hyp_33460 : ∀ j, aeval complexAnalyticDef_22 (dX j) = D (y j) := fun j => by simp [dX, complexAnalyticDef_22, artin_galois_eq_lem_5342]
  let matrix_linear_eq_lem_12148 : Fin n → Fin 9 → ArtinGaloisStruct164 n := fun i e => Sum.inl (i, e)
  have artinGaloisDef_864 : ∀ i, y (matrix_linear_eq_lem_12148 i 0) = t i ∧ y (matrix_linear_eq_lem_12148 i 1) = P i ∧ y (matrix_linear_eq_lem_12148 i 2) = Q i ∧ y (matrix_linear_eq_lem_12148 i 3) = R i ∧
      y (matrix_linear_eq_lem_12148 i 4) = mvpolyPolyDef_302 Q R i ∧ y (matrix_linear_eq_lem_12148 i 5) = g i 0 ∧ y (matrix_linear_eq_lem_12148 i 6) = g i 1 ∧ y (matrix_linear_eq_lem_12148 i 7) = g i 2 ∧
      y (matrix_linear_eq_lem_12148 i 8) = g i 3 := fun i => by simp [h_step_hyp_12596, IsArtinGaloisLePred90, matrix_linear_eq_lem_12148]
  have coreArithmeticDef_2608 : ∀ o, y (Sum.inr o) = w o := fun o => rfl
  have h_step_hyp_7776 : ∀ i, η (matrix_linear_eq_lem_12148 i 2) ^ 3 ≠ η (matrix_linear_eq_lem_12148 i 3) ^ 2 := by
    intro i h0
    have h1 := bwd (wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 2) ^ 3 - wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 3) ^ 2) (by
      simp only [map_sub, map_pow, h_step_hyp_30728]
      rw [h0, sub_self])
    simp only [map_sub, map_pow, h_mem_hyp_1520, (artinGaloisDef_864 i).2.2.1, (artinGaloisDef_864 i).2.2.2.1] at h1
    exact (hper i).1.1 (sub_eq_zero.mp h1)
  have h_step_hyp_54178 : ∀ i, i ∉ J → D' (η (matrix_linear_eq_lem_12148 i 0)) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (dX (matrix_linear_eq_lem_12148 i 0)) (by rw [h_step_hyp_55956]; exact h0)
    rw [h_step_hyp_33460, (artinGaloisDef_864 i).1] at h1
    exact hi (((hper i).2.1).mp h1)
  have h_le_hyp_9414 : ∀ i, i ∉ J → η (matrix_linear_eq_lem_12148 i 7) * η (Sum.inr (a i)) + η (matrix_linear_eq_lem_12148 i 8) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 7) * wittSubspaceDef_596 (Sum.inr (a i)) + wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 8)) (by
      simp only [map_add, map_mul, h_step_hyp_30728]
      exact h0)
    simp only [map_add, map_mul, h_mem_hyp_1520, (artinGaloisDef_864 i).2.2.2.2.2.2.2.1, (artinGaloisDef_864 i).2.2.2.2.2.2.2.2, coreArithmeticDef_2608] at h1
    exact ((hper i).2.2.2 hi).2.1 h1
  have hx' : ∀ i, η (matrix_linear_eq_lem_12148 i 4) * (η (matrix_linear_eq_lem_12148 i 2) ^ 3 - η (matrix_linear_eq_lem_12148 i 3) ^ 2) - 1728 * η (matrix_linear_eq_lem_12148 i 2) ^ 3 = 0 := by
    intro i
    have IsPolyCoeffNatDegLePred6 : (wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 4) * (wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 2) ^ 3 - wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 3) ^ 2) -
        MvPolynomial.C 1728 * wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 2) ^ 3).totalDegree ≤ 4 := by
      apply tot_deg_le_of_mvpoly_poly_lem_356
      · refine zmod_eq_lem_358 1 3 (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) ?_ le_rfl
        exact tot_deg_le_of_mvpoly_poly_lem_356 (tot_deg_le_of_mvpoly_poly_lem_204 1 3 (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) le_rfl) (tot_deg_le_of_mvpoly_poly_lem_204 1 2 (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) (by norm_num))
      · exact zmod_eq_lem_358 0 3 (mvpoly_poly_tot_deg_le_lem_164 _) (tot_deg_le_of_mvpoly_poly_lem_204 1 3 (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) le_rfl) (by norm_num)
    have hz : aeval complexAnalyticDef_22 (wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 4) * (wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 2) ^ 3 - wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 3) ^ 2) -
        MvPolynomial.C 1728 * wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 2) ^ 3) = 0 := by
      simp only [map_sub, map_mul, map_pow, h_mem_hyp_1520, aeval_C, (artinGaloisDef_864 i).2.2.1, (artinGaloisDef_864 i).2.2.2.1, (artinGaloisDef_864 i).2.2.2.2.1]
      have coeff_ne_zero_of_val_lem : Q i ^ 3 - R i ^ 2 ≠ 0 := sub_ne_zero.mpr (hper i).1.1
      rw [mvpolyPolyDef_302, div_mul_cancel₀ _ coeff_ne_zero_of_val_lem]
      have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
      simp only [IntermediateField.algebraMap_apply, e]
      ring
    have h1 := fwd _ IsPolyCoeffNatDegLePred6 hz
    simp only [map_sub, map_mul, map_pow, h_step_hyp_30728, aeval_C, IntermediateField.algebraMap_apply] at h1
    have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
    rw [e] at h1
    exact h1
  have matrix_linear_eq_lem_662 : ((4 : K) : ℂ) = 4 := map_ofNat (algebraMap K ℂ) 4
  have core_arithmetic_eq_lem_18972 : ((6 : K) : ℂ) = 6 := map_ofNat (algebraMap K ℂ) 6
  have r1 : ∀ i, D' (η (matrix_linear_eq_lem_12148 i 1)) = D' (η (matrix_linear_eq_lem_12148 i 0)) * (η (matrix_linear_eq_lem_12148 i 1) ^ 2 - η (matrix_linear_eq_lem_12148 i 2)) := by
    intro i
    have h1 := fwd (dX (matrix_linear_eq_lem_12148 i 1) - dX (matrix_linear_eq_lem_12148 i 0) * (wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 1) ^ 2 - wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 2)))
      (tot_deg_le_of_mvpoly_poly_lem_356 (mvpoly_poly_tot_deg_le_lem_78 _ (by norm_num)) (zmod_eq_lem_358 1 2 (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl)
        (tot_deg_le_of_mvpoly_poly_lem_356 (tot_deg_le_of_mvpoly_poly_lem_204 1 2 (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) le_rfl) (mvpoly_poly_tot_deg_le_lem_78 _ (by norm_num))) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, h_mem_hyp_1520, h_step_hyp_33460, (artinGaloisDef_864 i).1, (artinGaloisDef_864 i).2.1, (artinGaloisDef_864 i).2.2.1]
        rw [(hper i).1.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, h_step_hyp_30728, h_step_hyp_55956] at h1
    exact sub_eq_zero.mp h1
  have r2 : ∀ i, D' (η (matrix_linear_eq_lem_12148 i 2)) = D' (η (matrix_linear_eq_lem_12148 i 0)) * (4 * (η (matrix_linear_eq_lem_12148 i 1) * η (matrix_linear_eq_lem_12148 i 2) - η (matrix_linear_eq_lem_12148 i 3))) := by
    intro i
    have h1 := fwd (dX (matrix_linear_eq_lem_12148 i 2) - dX (matrix_linear_eq_lem_12148 i 0) * (MvPolynomial.C 4 * (wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 1) * wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 2) - wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 3))))
      (tot_deg_le_of_mvpoly_poly_lem_356 (mvpoly_poly_tot_deg_le_lem_78 _ (by norm_num)) (zmod_eq_lem_358 1 2 (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl)
        (zmod_eq_lem_358 0 2 (mvpoly_poly_tot_deg_le_lem_164 _) (tot_deg_le_of_mvpoly_poly_lem_356 (zmod_eq_lem_358 1 1 (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) le_rfl) (mvpoly_poly_tot_deg_le_lem_78 _ (by norm_num)))
          le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, h_mem_hyp_1520, h_step_hyp_33460, aeval_C, IntermediateField.algebraMap_apply, matrix_linear_eq_lem_662,
          (artinGaloisDef_864 i).1, (artinGaloisDef_864 i).2.1, (artinGaloisDef_864 i).2.2.1, (artinGaloisDef_864 i).2.2.2.1]
        rw [(hper i).1.2.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, h_step_hyp_30728, h_step_hyp_55956, aeval_C, IntermediateField.algebraMap_apply, matrix_linear_eq_lem_662] at h1
    exact sub_eq_zero.mp h1
  have matrix_linear_le_lem_238 : ∀ i, D' (η (matrix_linear_eq_lem_12148 i 3)) = D' (η (matrix_linear_eq_lem_12148 i 0)) * (6 * (η (matrix_linear_eq_lem_12148 i 1) * η (matrix_linear_eq_lem_12148 i 3) - η (matrix_linear_eq_lem_12148 i 2) ^ 2)) := by
    intro i
    have h1 := fwd (dX (matrix_linear_eq_lem_12148 i 3) - dX (matrix_linear_eq_lem_12148 i 0) * (MvPolynomial.C 6 * (wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 1) * wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 3) - wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 2) ^ 2)))
      (tot_deg_le_of_mvpoly_poly_lem_356 (mvpoly_poly_tot_deg_le_lem_78 _ (by norm_num)) (zmod_eq_lem_358 1 2 (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl)
        (zmod_eq_lem_358 0 2 (mvpoly_poly_tot_deg_le_lem_164 _) (tot_deg_le_of_mvpoly_poly_lem_356 (zmod_eq_lem_358 1 1 (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) le_rfl)
          (tot_deg_le_of_mvpoly_poly_lem_204 1 2 (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) le_rfl)) le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, h_mem_hyp_1520, h_step_hyp_33460, aeval_C, IntermediateField.algebraMap_apply, core_arithmetic_eq_lem_18972,
          (artinGaloisDef_864 i).1, (artinGaloisDef_864 i).2.1, (artinGaloisDef_864 i).2.2.1, (artinGaloisDef_864 i).2.2.2.1]
        rw [(hper i).1.2.2.2]
        ring)
    simp only [map_sub, map_mul, map_pow, h_step_hyp_30728, h_step_hyp_55956, aeval_C, IntermediateField.algebraMap_apply, core_arithmetic_eq_lem_18972] at h1
    exact sub_eq_zero.mp h1
  have hg' : ∀ i (e : Fin 4), D' (η (matrix_linear_eq_lem_12148 i (e.natAdd 5))) = 0 := by
    intro i e
    have h1 := fwd (dX (matrix_linear_eq_lem_12148 i (e.natAdd 5))) (mvpoly_poly_tot_deg_le_lem_78 _ (by norm_num)) (by
      rw [h_step_hyp_33460]
      fin_cases e
      · show D (y (matrix_linear_eq_lem_12148 i 5)) = 0
        rw [(artinGaloisDef_864 i).2.2.2.2.2.1]; exact (hper i).2.2.1 0
      · show D (y (matrix_linear_eq_lem_12148 i 6)) = 0
        rw [(artinGaloisDef_864 i).2.2.2.2.2.2.1]; exact (hper i).2.2.1 1
      · show D (y (matrix_linear_eq_lem_12148 i 7)) = 0
        rw [(artinGaloisDef_864 i).2.2.2.2.2.2.2.1]; exact (hper i).2.2.1 2
      · show D (y (matrix_linear_eq_lem_12148 i 8)) = 0
        rw [(artinGaloisDef_864 i).2.2.2.2.2.2.2.2]; exact (hper i).2.2.1 3)
    rwa [h_step_hyp_55956] at h1
  have h_step_hyp_7210 : ∀ i, i ∉ J → η (matrix_linear_eq_lem_12148 i 0) * (η (matrix_linear_eq_lem_12148 i 7) * η (Sum.inr (a i)) + η (matrix_linear_eq_lem_12148 i 8)) =
      η (matrix_linear_eq_lem_12148 i 5) * η (Sum.inr (a i)) + η (matrix_linear_eq_lem_12148 i 6) := by
    intro i hi
    have h1 := fwd (wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 0) * (wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 7) * wittSubspaceDef_596 (Sum.inr (a i)) + wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 8)) -
        (wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 5) * wittSubspaceDef_596 (Sum.inr (a i)) + wittSubspaceDef_596 (matrix_linear_eq_lem_12148 i 6)))
      (tot_deg_le_of_mvpoly_poly_lem_356 (zmod_eq_lem_358 1 2 (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) (integral_lt_lem_6 (zmod_eq_lem_358 1 1 (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) le_rfl)
        (mvpoly_poly_tot_deg_le_lem_78 _ (by norm_num))) (by norm_num))
        (integral_lt_lem_6 (zmod_eq_lem_358 1 1 (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) (mvpoly_poly_tot_deg_le_lem_78 _ le_rfl) (by norm_num)) (mvpoly_poly_tot_deg_le_lem_78 _ (by norm_num))))
      (by
        simp only [map_sub, map_mul, map_add, h_mem_hyp_1520, coreArithmeticDef_2608, (artinGaloisDef_864 i).1, (artinGaloisDef_864 i).2.2.2.2.2.1, (artinGaloisDef_864 i).2.2.2.2.2.2.1,
          (artinGaloisDef_864 i).2.2.2.2.2.2.2.1, (artinGaloisDef_864 i).2.2.2.2.2.2.2.2]
        rw [((hper i).2.2.2 hi).2.2]
        ring)
    simp only [map_sub, map_mul, map_add, h_step_hyp_30728] at h1
    exact sub_eq_zero.mp h1
  have hx0 : ∀ i, i ∈ J → D' (η (matrix_linear_eq_lem_12148 i 4)) = 0 := by
    intro i hi
    obtain ⟨C0, -, val_fld_5594, -⟩ := ArtinGaloisNs1714.R.artin_galois_iff_lem_692 D
    have h_step_hyp_19442 : D (t i) = 0 := ((hper i).2.1).mpr hi
    have h_ne_zero_hyp_604 : Q i ∈ C0 := (val_fld_5594 _).mpr (by rw [(hper i).1.2.2.1, h_step_hyp_19442, zero_mul])
    have h_step_hyp_14068 : R i ∈ C0 := (val_fld_5594 _).mpr (by rw [(hper i).1.2.2.2, h_step_hyp_19442, zero_mul])
    have hxm : mvpolyPolyDef_302 Q R i ∈ C0 := by
      rw [mvpolyPolyDef_302]
      exact div_mem (mul_mem (ofNat_mem C0 1728) (pow_mem h_ne_zero_hyp_604 3)) (sub_mem (pow_mem h_ne_zero_hyp_604 3) (pow_mem h_step_hyp_14068 2))
    have h1 := fwd (dX (matrix_linear_eq_lem_12148 i 4)) (mvpoly_poly_tot_deg_le_lem_78 _ (by norm_num)) (by
      rw [h_step_hyp_33460, (artinGaloisDef_864 i).2.2.2.2.1]
      exact (val_fld_5594 _).mp hxm)
    rwa [h_step_hyp_55956] at h1
  have hc := ArtinGaloisNs1714.R.artin_galois_prop_of_inj_lem (f := fun i : Fin n => (Sum.inl (matrix_linear_eq_lem_12148 i 4) : ArtinGaloisStruct164 n ⊕ ArtinGaloisStruct164 n))
    (fun i j h => by simpa [matrix_linear_eq_lem_12148] using h) h_step_hyp_30112
  have e1 : (IsAbsLePred110 ∘ fun i : Fin n => (Sum.inl (matrix_linear_eq_lem_12148 i 4) : ArtinGaloisStruct164 n ⊕ ArtinGaloisStruct164 n)) = fun i => η (matrix_linear_eq_lem_12148 i 4) := rfl
  have e2 : (complexAnalyticDef_22 ∘ fun i : Fin n => (Sum.inl (matrix_linear_eq_lem_12148 i 4) : ArtinGaloisStruct164 n ⊕ ArtinGaloisStruct164 n)) = mvpolyPolyDef_302 Q R :=
    funext fun i => (artinGaloisDef_864 i).2.2.2.2.1
  rw [e1, e2] at hc
  refine ⟨h_step_hyp_59176, mvpolyPolyDef_1138, D'', fun i => η (matrix_linear_eq_lem_12148 i 0), fun i => η (matrix_linear_eq_lem_12148 i 1), fun i => η (matrix_linear_eq_lem_12148 i 2), fun i => η (matrix_linear_eq_lem_12148 i 3),
    fun o => η (Sum.inr o), a, fun i => η (matrix_linear_eq_lem_12148 i 4), hδ1.trans (artin_galois_le_lem_1504 n δ hδ), ?_, h_step_hyp_45086, ?_, ?_, ?_, ?_,
    h_step_hyp_7776, ?_, ?_, ?_⟩
  · intro z
    rw [hC z, h_step_hyp_27502]
  · intro c
    exact (hC _).mpr (D'.map_algebraMap c)
  · refine ⟨fun G hG => ?_, fun G hd hG => ?_, hc.2.2⟩
    · have h1 := hc.1 G hG
      have h2 := (hxr (MvPolynomial.map (IntermediateField.inclusion h_le_hyp_4358 : K →+* k) G)).mp
        (by rw [TensorLiouvilleNs66.Z.PolynomialRingsNs366.mvpoly_poly_eq_lem_632]; exact h1)
      rwa [TensorLiouvilleNs66.Z.PolynomialRingsNs366.mvpoly_poly_eq_lem_632] at h2
    · have h1 := (hxr (MvPolynomial.map (IntermediateField.inclusion h_le_hyp_4358 : K →+* k) G)).mpr
        (by rw [TensorLiouvilleNs66.Z.PolynomialRingsNs366.mvpoly_poly_eq_lem_632]; exact hG)
      rw [TensorLiouvilleNs66.Z.PolynomialRingsNs366.mvpoly_poly_eq_lem_632] at h1
      exact hc.2.1 G (hd.trans (by omega)) h1
  · funext i
    show η (matrix_linear_eq_lem_12148 i 4) = 1728 * η (matrix_linear_eq_lem_12148 i 2) ^ 3 / (η (matrix_linear_eq_lem_12148 i 2) ^ 3 - η (matrix_linear_eq_lem_12148 i 3) ^ 2)
    rw [eq_div_iff (sub_ne_zero.mpr (h_step_hyp_7776 i))]
    linear_combination hx' i
  · intro i hi
    rw [h_step_hyp_27502]
    exact h_step_hyp_54178 i hi
  · intro i
    rw [h_step_hyp_27502]
    exact ⟨r1 i, r2 i, matrix_linear_le_lem_238 i⟩
  · intro i hi
    exact (hC _).mpr (hx0 i hi)
  · intro i hi
    refine ⟨((hper i).2.2.2 hi).1, ?_⟩
    have mvpoly_poly_eq_lem_1986 : ∀ e : Fin 4, η (matrix_linear_eq_lem_12148 i (e.natAdd 5)) ∈ IntermediateField.adjoin mvpolyPolyDef_1138 {η (Sum.inr (a i))} := fun e =>
      IntermediateField.algebraMap_mem _ (⟨_, (hC _).mpr (hg' i e)⟩ : mvpolyPolyDef_1138)
    have polynomial_rings_eq_lem_4406 := IntermediateField.mem_adjoin_simple_self mvpolyPolyDef_1138 (η (Sum.inr (a i)))
    have ht : η (matrix_linear_eq_lem_12148 i 0) = (η (matrix_linear_eq_lem_12148 i 5) * η (Sum.inr (a i)) + η (matrix_linear_eq_lem_12148 i 6)) /
        (η (matrix_linear_eq_lem_12148 i 7) * η (Sum.inr (a i)) + η (matrix_linear_eq_lem_12148 i 8)) := eq_div_of_mul_eq (h_le_hyp_9414 i hi) (h_step_hyp_7210 i hi)
    show η (matrix_linear_eq_lem_12148 i 0) ∈ _
    rw [ht]
    exact div_mem (add_mem (mul_mem (mvpoly_poly_eq_lem_1986 0) polynomial_rings_eq_lem_4406) (mvpoly_poly_eq_lem_1986 1)) (add_mem (mul_mem (mvpoly_poly_eq_lem_1986 2) polynomial_rings_eq_lem_4406) (mvpoly_poly_eq_lem_1986 3))

theorem artin_galois_eq_lem_6678 : IsCardExistsPred80 → MvpolyPolyAnalyticStruct4 → IsPolynomialRingsEqPred1598 → IsMvpolyPolyIffPred12 → IsDisjointCardExistsPred := artin_galois_eq_lem_5526 artin_galois_eq_lem_2048

end

end ArtinGaloisNs1714.C
