module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.PolynomialRings.AbelianHeightsSumMemMvpoly
public import Proofs.PolynomialRings.PolynomialRingsNs1904BoundsPolynomialRingsNe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Arithmetic2.PolynomialRingsNs260 Arithmetic2.AbelianHeights Fintype
open scoped Nat

variable {g M : ℕ}

section Bounds

variable {σ : Type}

private theorem mvpoly_poly_eq_lem_2102 {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (h : Bounded2 a P) : Bounded2 b P :=
  (combinatorics_graph_eq_lem_6106 σ σ a b P P).1 hab h

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1006 {a : ℕ} (m : ℕ) {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) :
    Bounded2 (m + a) (C (m : ℤ) * P) :=
  (combinatorics_graph_eq_lem_6106 σ σ m a (C (m : ℤ)) P).2.2.2.2.2.2.1
    ((combinatorics_graph_eq_lem_6106 σ σ m m 0 0).2.2.2.1 m (by simpa using (Nat.lt_two_pow_self).le)) hP

private theorem card_sum_prop_of_mvpoly_poly_lem {ι : Type} [Fintype ι] {a : ℕ} (p : ι → Prop) [DecidablePred p]
    (f : ι → MvPolynomial σ ℤ) (h : ∀ i, Bounded2 a (f i)) :
    Bounded2 (a + Fintype.card ι) (∑ i, if p i then f i else 0) := by
  refine ((combinatorics_graph_eq_lem_6106 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ fun i _ => ?_).1
  split_ifs
  · exact h i
  · exact (combinatorics_graph_eq_lem_6106 σ σ a a 0 0).2.1

end Bounds

private theorem sum_eq_lem_2082 {X L A B R : Type} [Fintype X] [Fintype L] [DecidableEq L] [CommRing A]
    [CommRing B] [CommRing R] (h_eventually_hyp_180 : A →+* B) (h_sum_eventually_hyp : B →+* R) (pr : X → L) (f : X → A) (w : L → R) :
    ∑ p, h_sum_eventually_hyp (h_eventually_hyp_180 (∑ x, if pr x = p then f x else 0)) * w p = ∑ x, h_sum_eventually_hyp (h_eventually_hyp_180 (f x)) * w (pr x) := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [apply_ite h_eventually_hyp_180, apply_ite h_sum_eventually_hyp, map_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem abs_sum_eq_lem_6 {B K ι : Type} [CommRing B] [Field K] [Algebra B K] (D : Derivation B K K)
    (y : ι → K) {c : ι} (hc : y c ≠ 0) : ∀ (n : ℕ) (β : Fin n → ι),
    y c ^ (n + 2) * D (prodDef_62 y β / y c ^ n) =
      ∑ i, prodDef_62 y (Function.update β i c) * (y c * D (y (β i)) - y (β i) * D (y c))
  | 0, β => by simp [prodDef_62]
  | n + 1, β => by
    have ih := abs_sum_eq_lem_6 D y hc n (Fin.tail β)
    have hm : prodDef_62 y β = y (β 0) * prodDef_62 y (Fin.tail β) := by
      rw [prodDef_62, Fin.prod_univ_succ]
      rfl
    have e : prodDef_62 y β / y c ^ (n + 1) = y (β 0) / y c * (prodDef_62 y (Fin.tail β) / y c ^ n) := by
      rw [hm]
      field_simp
      ring
    have key : y c ^ (n + 1 + 2) * (y (β 0) / y c * D (prodDef_62 y (Fin.tail β) / y c ^ n) +
        prodDef_62 y (Fin.tail β) / y c ^ n * D (y (β 0) / y c)) =
        y (β 0) * (y c ^ (n + 2) * D (prodDef_62 y (Fin.tail β) / y c ^ n)) +
        prodDef_62 y (Fin.tail β) * y c * (y c ^ 2 * D (y (β 0) / y c)) := by
      field_simp
      ring
    have h0 : prodDef_62 y (Function.update β 0 c) = y c * prodDef_62 y (Fin.tail β) := by
      rw [prodDef_62, Fin.prod_univ_succ, Function.update_self, ← Fin.tail_update_zero β c]
      rfl
    have hs : ∀ i : Fin n, prodDef_62 y (Function.update β i.succ c) =
        y (β 0) * prodDef_62 y (Function.update (Fin.tail β) i c) := by
      intro i
      rw [prodDef_62, Fin.prod_univ_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm, ← Fin.tail_update_succ]
      rfl
    have hsum : ∑ i, y (β 0) * (prodDef_62 y (Function.update (Fin.tail β) i c) *
        (y c * D (y (Fin.tail β i)) - y (Fin.tail β i) * D (y c))) =
        ∑ i : Fin n, prodDef_62 y (Function.update β i.succ c) * (y c * D (y (β i.succ)) - y (β i.succ) * D (y c)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [hs]
        simp only [Fin.tail]
        ring
    rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul, key, ih, matrix_linear_eq_lem_8678 D (y (β 0)) hc, Fin.sum_univ_succ,
      h0, Finset.mul_sum, hsum]
    ring

theorem polynomial_rings_prop_lem_1344 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hA : IsWittSubspaceEqPred448 G) {s : ℕ} {T : PolynomialRingsNs1592 g M}
    (hL : IsWittSubspaceExistsPred62 g M) (hs : PolynomialRingsBoundsNs2 T s) {N : ℕ} (val_fld_4070 : 0 < N) (hN : (G^[10] s)! ∣ N) (k : Fin T.r)
    (P : SchemesCurvesNs168 (T.WittSubspaceStruct212 N k) (CoreArithmeticNs3768 g M) g (coreArithmeticDef_2682 (g := g) M))
    (h_eq_hyp_4996 : ∀ j f, P.deriv j f = coreArithmeticDef_2636 j f) (hPc : P.val_fld_3646 = coreArithmeticDef_194 M)
    (h_step_hyp_25710 : P.volume = coreArithmeticDef_1162 g T.c) (c₀ : CoreArithmeticNs3768 g M) (n : ℕ) (hn : n ≤ G^[21] s)
    (E : Fin g → CoreArithmeticNs3768 g M) (j : Fin g) (β : Fin n → CoreArithmeticNs3768 g M) :
    ∃ (C : (Fin (n + 2) → CoreArithmeticNs3768 g M) → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (e m : ℕ),
      (∀ γ, Bounded2 (G^[30] s) (C γ)) ∧ e ≤ G^[30] s ∧ 0 < m ∧ m ∣ (G^[10] s)! ∧
      algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 m k) ^ e *
        (coreArithmeticDef_2682 M c₀ ^ (n + 2) * P.field E j (prodDef_62 (coreArithmeticDef_2682 (g := g) M) β / coreArithmeticDef_2682 M c₀ ^ n)) =
        ∑ γ, algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (C γ)) * prodDef_62 (coreArithmeticDef_2682 (g := g) M) γ := by
  classical
  choose Q hQb hQ using fun a => polynomial_rings_prop_lem_1590 hG hA hL hs k P h_eq_hyp_4996 hPc h_step_hyp_25710 E j a c₀
  set m : ℕ := 2 ^ g * ((G^[2] s)!) ^ 2 with hm
  set word : Fin n × (CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M) → Fin (n + 2) → CoreArithmeticNs3768 g M :=
    fun x => Fin.append (Function.update β x.1 c₀) ![x.2.1, x.2.2] with h_step_hyp_38392
  have hgs : g ≤ s := by have := hs.level; omega
  have val_fld_6084 : (G^[2] s)! ≤ G^[3] s := CoreArithmeticNs3170.core_arithmetic_le_lem_62 hG le_rfl
  have h_dvd_hyp_100 : m ≤ G^[5] s := by
    have h2g : 2 ^ g ≤ G^[4] s := (pow_le_pow_right₀ (by norm_num) hgs).trans
      ((CoreArithmeticNs3170.core_arithmetic_le_lem_770 hG (i := 0) le_rfl).trans (CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl))
    have val_fld_4034 : ((G^[2] s)!) ^ 2 ≤ G^[4] s := by rw [sq]; exact CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG val_fld_6084 val_fld_6084
    exact CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG h2g val_fld_4034
  have h_lt_hyp_344 : 0 < m := by positivity
  refine ⟨fun γ => ∑ x, if word x = γ then C (m : ℤ) * Q (β x.1) x.2 else 0, 2, m, fun γ => ?_, ?_, h_lt_hyp_344,
    Nat.dvd_factorial h_lt_hyp_344 (h_dvd_hyp_100.trans (CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl)), ?_⟩
  · have hcard : Fintype.card (Fin n × (CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M)) ≤ G^[22] s := by
      rw [Fintype.card_prod (Fin n), Fintype.card_prod (CoreArithmeticNs3768 g M) (CoreArithmeticNs3768 g M), Fintype.card_fin]
      have hcc := hs.polynomial_rings_le_lem_1322
      have h1 : card (CoreArithmeticNs3768 g M) * card (CoreArithmeticNs3768 g M) ≤ G^[21] s :=
        (Nat.mul_le_mul hcc hcc).trans ((CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG (i := 0) le_rfl le_rfl).trans
          (CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl))
      exact CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG hn h1
    have h_abs_hyp_36 : ∀ x : Fin n × (CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M),
        Bounded2 (G^[8] s) (C (m : ℤ) * Q (β x.1) x.2) := fun x =>
      mvpoly_poly_eq_lem_2102 (CoreArithmeticNs3170.log_le_lem_14 hG (h_dvd_hyp_100.trans (CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl)) le_rfl)
        (polynomial_rings_prop_of_mvpoly_poly_lem_1006 m (hQb (β x.1) x.2))
    exact mvpoly_poly_eq_lem_2102 ((CoreArithmeticNs3170.log_le_lem_14 hG (CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG (show 8 ≤ 22 by norm_num) le_rfl) hcard).trans
      (CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl)) (card_sum_prop_of_mvpoly_poly_lem _ _ h_abs_hyp_36)
  · exact (show 2 ≤ 1000 by norm_num).trans ((CoreArithmeticNs3170.core_arithmetic_le_lem_2840 hG s).trans (CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl))
  · have h_step_hyp_7950 : ∀ x, prodDef_62 (coreArithmeticDef_2682 (g := g) M) (word x) =
        prodDef_62 (coreArithmeticDef_2682 (g := g) M) (Function.update β x.1 c₀) *
          (coreArithmeticDef_2682 M x.2.1 * coreArithmeticDef_2682 M x.2.2) := by
      intro x
      rw [h_step_hyp_38392]
      simp [prodDef_62, Fin.prod_univ_add, Fin.prod_univ_two]
    rw [PolynomialRingsNs1592.witt_subspace_eq_lem_2588, abs_sum_eq_lem_6 (P.field E j) (coreArithmeticDef_2682 M)
      (core_arithmetic_ne_zero_lem_476 M c₀) n β, sum_eq_lem_2082 (Ideal.Quotient.mk T.cone.I)
      (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g)) word, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc _ = (m : CoreArithmeticStruct348 g) * prodDef_62 (coreArithmeticDef_2682 (g := g) M) (Function.update β i c₀) *
          ((m : CoreArithmeticStruct348 g) * algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k)) ^ 2 *
            (coreArithmeticDef_2682 M c₀ * P.field E j (coreArithmeticDef_2682 M (β i)) -
              coreArithmeticDef_2682 M (β i) * P.field E j (coreArithmeticDef_2682 M c₀))) := by ring
      _ = _ := by
        rw [hQ (β i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [h_step_hyp_7950]
        simp only [map_mul, map_natCast]
        ring

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
