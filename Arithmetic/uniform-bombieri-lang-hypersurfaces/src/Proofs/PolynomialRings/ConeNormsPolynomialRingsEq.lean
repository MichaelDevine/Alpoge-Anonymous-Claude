import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial NumberField Height Module Real Arithmetic2.V.EffectiveForm PolynomialRingsNs966 MatrixLinearNs110

section Norms
variable {E : Type} [Field E] [NumberField E]

private theorem polynomial_rings_eq_lem_2112 (hP : WittSubspaceNs188) (w : Place E) : w.norm 1 = 1 := by
  have h := ((hP E).1 w 1 1).1
  rw [one_mul] at h
  have coeff_ne_zero_of_val_lem : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (((hP E).1 w 1 1).2.2.2.1.mp h0)
  have h2 : w.norm 1 * w.norm 1 = w.norm 1 * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel₀ coeff_ne_zero_of_val_lem h2

private def polynomialRingsDef_6 (hP : WittSubspaceNs188) (w : Place E) : E →*₀ ℝ where
  toFun := w.norm
  map_zero' := ((hP E).1 w 0 0).2.2.2.1.mpr rfl
  map_one' := polynomial_rings_eq_lem_2112 hP w
  map_mul' x y := ((hP E).1 w x y).1

private theorem polynomial_rings_eq_lem_2566 (hP : WittSubspaceNs188) (w : Place E) (x : E) (k : ℕ) : w.norm (x ^ k) = w.norm x ^ k :=
  map_pow (polynomialRingsDef_6 hP w) x k

private theorem polynomial_rings_eq_lem_1804 (hP : WittSubspaceNs188) (w : Place E) (x : E) : w.norm (-x) = w.norm x := by
  have h1 : w.norm (-1) * w.norm (-1) = 1 := by
    rw [← ((hP E).1 w (-1) (-1)).1, neg_one_mul, neg_neg, polynomial_rings_eq_lem_2112 hP w]
  have h0 : 0 ≤ w.norm (-1) := ((hP E).1 w (-1) 1).2.2.1
  have hm : w.norm (-1) = 1 := by
    rcases mul_self_eq_one_iff.mp h1 with h | h
    · exact h
    · linarith
  rw [neg_eq_neg_one_mul, ((hP E).1 w (-1) x).1, hm, one_mul]

private theorem polynomial_rings_le_lem_336 (hP : WittSubspaceNs188) (w : Place E) (k : ℕ) :
    w.norm (k : E) ≤ w.bound 2 ^ k := by
  have hb : 1 ≤ w.bound 2 := ((hP E).2.1 w 2 2).1
  induction k with
  | zero =>
    rw [Nat.cast_zero, pow_zero, ((hP E).1 w 0 0).2.2.2.1.mpr rfl]
    exact zero_le_one
  | succ k ih =>
    push_cast
    calc w.norm ((k : E) + 1) ≤ w.bound 2 * max (w.norm (k : E)) (w.norm 1) := ((hP E).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * w.bound 2 ^ k :=
        mul_le_mul_of_nonneg_left (max_le ih (by rw [polynomial_rings_eq_lem_2112 hP w]; exact one_le_pow₀ hb))
          (by linarith)
      _ = w.bound 2 ^ (k + 1) := by ring

private theorem polynomial_rings_le_lem_552 (hP : WittSubspaceNs188) (w : Place E) (m : ℤ) :
    w.norm (m : E) ≤ w.bound 2 ^ m.natAbs := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [Int.cast_natCast, Int.natAbs_natCast]
    exact polynomial_rings_le_lem_336 hP w k
  · rw [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast, polynomial_rings_eq_lem_1804 hP w]
    exact polynomial_rings_le_lem_336 hP w k

private theorem sum_le_lem_388 (hP : WittSubspaceNs188) (w : Place E) {ι : Type} (S : Finset ι) (f : ι → E)
    (k : ι → ℕ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ S, w.norm (f i) ≤ w.bound 2 ^ k i * M) :
    w.norm (∑ i ∈ S, f i) ≤ w.bound 2 ^ (∑ i ∈ S, (k i + 1)) * M := by
  classical
  have hb : 1 ≤ w.bound 2 := ((hP E).2.1 w 2 2).1
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ((hP E).1 w 0 0).2.2.2.1.mpr rfl]
    exact mul_nonneg (pow_nonneg (by linarith) _) hM
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    calc w.norm (f a + ∑ i ∈ S, f i) ≤ w.bound 2 * max (w.norm (f a)) (w.norm (∑ i ∈ S, f i)) :=
          ((hP E).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ (k a + ∑ i ∈ S, (k i + 1)) * M) := by
          refine mul_le_mul_of_nonneg_left (max_le (h1.trans ?_) (h2.trans ?_)) (by linarith)
          · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (Nat.le_add_right _ _)) hM
          · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (Nat.le_add_left _ _)) hM
      _ = w.bound 2 ^ (k a + 1 + ∑ i ∈ S, (k i + 1)) * M := by ring

private theorem polynomial_rings_le_of_mvpoly_poly_lem_178 (hP : WittSubspaceNs188) (w : Place E) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (h_tot_deg_le_hyp_60 : Bounded2 g P) (t : σ → E) {M : ℝ} (hM : 1 ≤ M) (ht : ∀ l, w.norm (t l) ≤ M) :
    w.norm (aeval t P) ≤ w.bound 2 ^ 2 ^ (g + 1) * M ^ g := by
  have hb : 1 ≤ w.bound 2 := ((hP E).2.1 w 2 2).1
  have prop_fld_1538 : 0 ≤ M := by linarith
  have core_arithmetic_le_lem_1142 : ∀ x : E, 0 ≤ w.norm x := fun x => ((hP E).1 w x 0).2.2.1
  rw [aeval_def, eval₂_eq]
  have h_abs_hyp_36 : ∀ a ∈ P.support, w.norm (algebraMap ℤ E (P.coeff a) * ∏ i ∈ a.support, t i ^ a i) ≤
      w.bound 2 ^ (P.coeff a).natAbs * M ^ g := by
    intro a ha
    have hmul : w.norm (algebraMap ℤ E (P.coeff a) * ∏ i ∈ a.support, t i ^ a i) =
        w.norm (algebraMap ℤ E (P.coeff a)) * ∏ i ∈ a.support, w.norm (t i) ^ a i := by
      change polynomialRingsDef_6 hP w _ = polynomialRingsDef_6 hP w _ * ∏ i ∈ a.support, polynomialRingsDef_6 hP w (t i) ^ a i
      rw [map_mul, map_prod]
      simp only [map_pow]
    rw [hmul]
    have hc : w.norm (algebraMap ℤ E (P.coeff a)) ≤ w.bound 2 ^ (P.coeff a).natAbs := by
      rw [eq_intCast]
      exact polynomial_rings_le_lem_552 hP w _
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ i ∈ a.support, w.norm (t i) ^ a i ≤ M ^ g := by
      calc ∏ i ∈ a.support, w.norm (t i) ^ a i ≤ ∏ i ∈ a.support, M ^ a i :=
            Finset.prod_le_prod₀ (fun i _ => pow_nonneg (core_arithmetic_le_lem_1142 _) _) (fun i _ => pow_le_pow_left₀ (core_arithmetic_le_lem_1142 _) (ht i) _)
        _ = M ^ (∑ i ∈ a.support, a i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ M ^ g := pow_le_pow_right₀ hM ((le_totalDegree ha).trans h_tot_deg_le_hyp_60.1)
    exact mul_le_mul hc mvpoly_poly_tot_deg_le_lem_206 (Finset.prod_nonneg fun i _ => pow_nonneg (core_arithmetic_le_lem_1142 _) _)
      (pow_nonneg (by linarith) _)
  refine (sum_le_lem_388 hP w _ _ _ (pow_nonneg prop_fld_1538 g) h_abs_hyp_36).trans ?_
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb ?_) (pow_nonneg prop_fld_1538 g)
  calc ∑ a ∈ P.support, ((P.coeff a).natAbs + 1) ≤ ∑ a ∈ P.support, 2 * (P.coeff a).natAbs :=
        Finset.sum_le_sum fun a ha => by
          have := Int.natAbs_pos.mpr (mem_support_iff.mp ha)
          omega
    _ = 2 * ∑ a ∈ P.support, (P.coeff a).natAbs := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * 2 ^ g := Nat.mul_le_mul_left 2 h_tot_deg_le_hyp_60.2
    _ = 2 ^ (g + 1) := by ring

private theorem polynomial_rings_le_of_mvpoly_poly_lem_80 (hP : WittSubspaceNs188) (w : Place E) {σ : Type} {s : ℕ}
    (Q : Polynomial (MvPolynomial σ ℤ)) (hQ : PolynomialRingsNs1488 s Q) (t : σ → E) (ξ : E) {M : ℝ} (hM : 1 ≤ M)
    (ht : ∀ l, w.norm (t l) ≤ M) (hξ : 1 ≤ w.norm ξ) (h0 : Q.eval₂ (aeval t).toRingHom ξ = 0) :
    w.norm (aeval t Q.leadingCoeff) * w.norm ξ ≤ w.bound 2 ^ (s + 2 ^ (s + 1)) * M ^ s := by
  have hb : 1 ≤ w.bound 2 := ((hP E).2.1 w 2 2).1
  have polynomial_rings_eq_lem_496 : 0 ≤ w.bound 2 := by linarith
  have prop_fld_1538 : 0 ≤ M := by linarith
  have core_arithmetic_le_lem_1142 : ∀ x : E, 0 ≤ w.norm x := fun x => ((hP E).1 w x 0).2.2.1
  have hmul : ∀ x y : E, w.norm (x * y) = w.norm x * w.norm y := fun x y => ((hP E).1 w x y).1
  set A : ℝ := w.bound 2 ^ 2 ^ (s + 1) * M ^ s with h_step_hyp_60346
  have h_ne_zero_hyp_1368 : 0 ≤ A := mul_nonneg (pow_nonneg polynomial_rings_eq_lem_496 _) (pow_nonneg prop_fld_1538 _)
  have hA : ∀ i, w.norm (aeval t (Q.coeff i)) ≤ A := fun i => polynomial_rings_le_of_mvpoly_poly_lem_178 hP w (hQ.2 i) t hM ht
  have hR : w.bound 2 ^ (s + 2 ^ (s + 1)) * M ^ s = w.bound 2 ^ s * A := by rw [h_step_hyp_60346, pow_add]; ring
  rw [hR]
  by_cases hd : Q.natDegree = 0
  · have hlc : Q.leadingCoeff = Q.coeff 0 := by rw [Polynomial.leadingCoeff, hd]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at h0
    have h_deriv_hyp_28 : aeval t (Q.coeff 0) = 0 := h0
    rw [hlc, h_deriv_hyp_28, ((hP E).1 w 0 0).2.2.2.1.mpr rfl, zero_mul]
    exact mul_nonneg (pow_nonneg polynomial_rings_eq_lem_496 _) h_ne_zero_hyp_1368
  obtain ⟨D, hD⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [Polynomial.eval₂_eq_sum_range, hD, Finset.sum_range_succ] at h0
  have hlc : Q.leadingCoeff = Q.coeff (D + 1) := by rw [Polynomial.leadingCoeff, hD]
  have h_deriv_hyp_28 : ∑ i ∈ Finset.range (D + 1), aeval t (Q.coeff i) * ξ ^ i + aeval t (Q.coeff (D + 1)) * ξ ^ (D + 1) = 0 :=
    h0
  have heq : aeval t (Q.coeff (D + 1)) * ξ ^ (D + 1) = -∑ i ∈ Finset.range (D + 1), aeval t (Q.coeff i) * ξ ^ i := by
    linear_combination h_deriv_hyp_28
  have hsum := sum_le_lem_388 hP w (Finset.range (D + 1)) (fun i => aeval t (Q.coeff i) * ξ ^ i) (fun _ => 0)
    (M := A * w.norm ξ ^ D) (mul_nonneg h_ne_zero_hyp_1368 (pow_nonneg (core_arithmetic_le_lem_1142 _) _)) (fun i hi => by
      rw [pow_zero, one_mul, hmul, polynomial_rings_eq_lem_2566 hP w]
      exact mul_le_mul (hA i) (pow_le_pow_right₀ hξ (by have := Finset.mem_range.mp hi; omega))
        (pow_nonneg (core_arithmetic_le_lem_1142 _) _) h_ne_zero_hyp_1368)
  simp only [zero_add, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
  have hDs : D + 1 ≤ s := by have := hQ.1; omega
  have key : w.norm (aeval t (Q.coeff (D + 1))) * w.norm ξ * w.norm ξ ^ D ≤ w.bound 2 ^ s * A * w.norm ξ ^ D := by
    calc w.norm (aeval t (Q.coeff (D + 1))) * w.norm ξ * w.norm ξ ^ D
        = w.norm (aeval t (Q.coeff (D + 1)) * ξ ^ (D + 1)) := by rw [hmul, polynomial_rings_eq_lem_2566 hP w, pow_succ]; ring
      _ = w.norm (∑ i ∈ Finset.range (D + 1), aeval t (Q.coeff i) * ξ ^ i) := by rw [heq, polynomial_rings_eq_lem_1804 hP w]
      _ ≤ w.bound 2 ^ (D + 1) * (A * w.norm ξ ^ D) := hsum
      _ ≤ w.bound 2 ^ s * (A * w.norm ξ ^ D) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hDs) (mul_nonneg h_ne_zero_hyp_1368 (pow_nonneg (core_arithmetic_le_lem_1142 _) _))
      _ = w.bound 2 ^ s * A * w.norm ξ ^ D := by ring
  have hpos : 0 < w.norm ξ ^ D := pow_pos (by linarith) D
  rw [hlc]
  exact le_of_mul_le_mul_right key hpos

end Norms

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 {E σ : Type} [Field E] (P : MvPolynomial (Option σ) ℤ) (t : σ → E) (ξ : E) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval t).toRingHom ξ = aeval (fun o => o.elim ξ t) P := by
  have h : ((Polynomial.eval₂RingHom (aeval t).toRingHom ξ).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) =
      (aeval (fun o : Option σ => o.elim ξ t)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (_ | i) <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h P

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_574 {σ : Type} {s : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (h : Bounded2 s P) : PolynomialRingsNs1488 s (optionEquivLeft ℤ σ P) :=
  (combinatorics_graph_eq_lem_6106 σ Empty s s 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P h

private theorem artin_galois_prop_lem_278 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hx
  exact ⟨H, hH, (combinatorics_graph_eq_lem_6106 _ Empty g g' H H).1 h hb, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

private theorem polynomial_rings_prop_lem_586 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) (l : τ) :
    AlgOfSize 2 y (y l) := by
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), ?_, ?_, ?_⟩
  · rw [sub_ne_zero]
    intro h
    exact absurd (MvPolynomial.X_injective h) (by simp)
  · have hX : ∀ i : Option τ, Bounded2 1 (MvPolynomial.X i : MvPolynomial (Option τ) ℤ) :=
      (combinatorics_graph_eq_lem_6106 (Option τ) Empty 1 1 0 0).2.2.1
    have hneg := (combinatorics_graph_eq_lem_6106 (Option τ) Empty 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (hX _)
    rw [sub_eq_add_neg]
    exact (combinatorics_graph_eq_lem_6106 (Option τ) Empty 1 1 (MvPolynomial.X none) _).2.2.2.2.2.1 (hX _) hneg
  · simp

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_96 {n : ℕ} (Y : CoreArithmeticNs2252 n) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) :
    aeval Y.τ H ≠ 0 := by
  intro h
  apply hH
  have h1 : aeval Y.τ (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 := Y.basis.1.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem abs_le_lem_1874 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) : ∀ k b, b + 2 * k ≤ G^[k] b
  | 0, b => by simp
  | k + 1, b => by
    rw [Function.iterate_succ_apply]
    have h1 := abs_le_lem_1874 hG k (G b)
    have h2 : b + 2 ≤ G b := (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
    omega

private theorem polynomial_rings_le_lem_1448 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) ((Nat.le_add_right _ _).trans (abs_le_lem_1874 hG k b))

private theorem polynomial_rings_eq_zero_lem_312 {K F : Type} [Field K] [Field F] (z : ArtinGaloisDefsNs6 K F) : z.val 0 = 0 := by
  simp only [ArtinGaloisDefsNs6.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ

theorem polynomial_rings_eq_lem_5054 : IsArtinGaloisEqPred1312 := by
  intro hP G G' hL hC hV s n Y E _ _ z hns hgen
  have hG := hL.1
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_27634, -⟩ := hC s n hns
  set g := G s with hg
  have hG' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi => (polynomial_rings_le_lem_1448 hG hi s).trans (hL.2 s)
  have hsg : s + 2 ≤ g := abs_le_lem_1874 hG 1 s
  have h_le_hyp_724 : G g ≤ G' s := hG' 2 (by norm_num)
  have h_step_hyp_46490 : Y.ArtinGaloisNs1996 z (G g) := fun f hf => hgen f (artin_galois_prop_lem_278 h_le_hyp_724 hf)
  obtain ⟨-, -, sumDef_588⟩ := hV g n Y E z (by omega) h_step_hyp_46490
  set t : Fin n → E := z.val ∘ Y.τ with ht
  have hτ : ∀ l, AlgOfSize g Y.τ (Y.τ l) := fun l => artin_galois_prop_lem_278 (by omega) (polynomial_rings_prop_lem_586 Y.τ l)
  have h_eq_hyp_7448 : aeval t H ≠ 0 := by
    intro h
    exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_96 Y h_ne_zero_hyp_280 (((sumDef_588 (Fin n) Y.τ hτ).1 H).2 h_step_hyp_60686 h)
  set b : Place E → ℝ := fun w : Place E => w.bound 2 with hb
  set M : Place E → ℝ := fun w : Place E => ⨆ i, w.norm ((Fin.cons 1 t : Fin (n + 1) → E) i) with h_step_hyp_22732
  have hb1 : ∀ w : Place E, 1 ≤ b w := fun w => ((hP E).2.1 w 2 2).1
  have hM1 : ∀ w : Place E, 1 ≤ M w := by
    intro w
    have := le_ciSup (Set.finite_range fun i => w.norm ((Fin.cons 1 t : Fin (n + 1) → E) i)).bddAbove 0
    simpa [polynomial_rings_eq_lem_2112 hP w] using this
  have h_le_hyp_4090 : ∀ (w : Place E) l, w.norm (t l) ≤ M w := by
    intro w l
    have := le_ciSup (Set.finite_range fun i => w.norm ((Fin.cons 1 t : Fin (n + 1) → E) i)).bddAbove l.succ
    simpa using this
  have h_le_hyp_196 : ∀ w : Place E, w.norm (aeval t H) ≤ b w ^ 2 ^ (g + 1) * M w ^ g :=
    fun w => polynomial_rings_le_of_mvpoly_poly_lem_178 hP w h_step_hyp_60686 t (hM1 w) (h_le_hyp_4090 w)
  have h_norm_lt_hyp_74 : ∀ w : Place E, 0 < w.norm (aeval t H) := fun w =>
    lt_of_le_of_ne ((hP E).1 w _ 0).2.2.1 (fun h => h_eq_hyp_7448 (((hP E).1 w _ 0).2.2.2.1.mp h.symm))
  set k₁ : ℕ := s + 2 ^ (s + 1) + 2 ^ (g + 1) with hk₁
  set k₂ : ℕ := s + g with hk₂
  let c : Place E → ℝ := fun w : Place E => k₁ * log (b w) + k₂ * log (M w) - log (w.norm (aeval t H))
  have h_log_hyp_354 : ∀ w : Place E, 0 ≤ log (b w) := fun w => log_nonneg (hb1 w)
  have h_le_hyp_3986 : ∀ w : Place E, 0 ≤ log (M w) := fun w => log_nonneg (hM1 w)
  have h_step_hyp_49306 : ∀ w : Place E, log (b w ^ k₁ * M w ^ k₂) = k₁ * log (b w) + k₂ * log (M w) := fun w => by
    rw [log_mul (by have := hb1 w; positivity) (by have := hM1 w; positivity), log_pow, log_pow]
  have h_step_hyp_7586 : ∀ w : Place E, w.norm (aeval t H) ≤ b w ^ k₁ * M w ^ k₂ := by
    intro w
    refine (h_le_hyp_196 w).trans (mul_le_mul (pow_le_pow_right₀ (hb1 w) le_add_self)
      (pow_le_pow_right₀ (hM1 w) le_add_self) (by have := hM1 w; positivity) (by have := hb1 w; positivity))
  have hc0 : ∀ w : Place E, 0 ≤ c w := by
    intro w
    have := log_le_log (h_norm_lt_hyp_74 w) (h_step_hyp_7586 w)
    rw [h_step_hyp_49306] at this
    simp only [c]
    linarith
  have h_step_hyp_59630 : ∀ (w : Place E) x, AlgOfSize s Y.τ x → log (w.norm (z.val x)) ≤ c w := by
    intro w x hx
    obtain ⟨P, hP0, hPb, hPx⟩ := hx
    have hw' : ∀ i, AlgOfSize g Y.τ ((fun o : Option (Fin n) => o.elim x Y.τ) i) := by
      rintro (_ | l)
      · exact artin_galois_prop_lem_278 (by omega) ⟨P, hP0, hPb, hPx⟩
      · exact hτ l
    have zmodDef_48 := ((sumDef_588 (Option (Fin n)) _ hw').1 P).1
    rw [hPx, polynomial_rings_eq_zero_lem_312] at zmodDef_48
    have h_eq_hyp_6164 : (fun o : Option (Fin n) => o.elim (z.val x) t) =
        z.val ∘ (fun o : Option (Fin n) => o.elim x Y.τ) := by
      funext o
      cases o <;> rfl
    have h0 : (optionEquivLeft ℤ (Fin n) P).eval₂ (aeval t).toRingHom (z.val x) = 0 := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_666, h_eq_hyp_6164, ← zmodDef_48]
    have hQb := polynomial_rings_prop_of_mvpoly_poly_lem_574 hPb
    have h_ne_zero_hyp_604 : optionEquivLeft ℤ (Fin n) P ≠ 0 := fun h =>
      hP0 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
    obtain ⟨c', h_norm_hyp_38, h_mem_hyp_4022⟩ := h_step_hyp_27634 _ (Polynomial.leadingCoeff_ne_zero.mpr h_ne_zero_hyp_604) (hQb.2 _)
    by_cases hξ : w.norm (z.val x) ≤ 1
    · exact (log_nonpos ((hP E).1 w _ 0).2.2.1 hξ).trans (hc0 w)
    · replace hξ := not_le.mp hξ
      have witt_subspace_prop_of_mvpoly_poly_lem_138 := polynomial_rings_le_of_mvpoly_poly_lem_80 hP w _ hQb t (z.val x) (hM1 w) (h_le_hyp_4090 w) hξ.le h0
      have hc' := polynomial_rings_le_of_mvpoly_poly_lem_178 hP w h_norm_hyp_38 t (hM1 w) (h_le_hyp_4090 w)
      have polynomial_rings_eq_lem_496 : 0 ≤ b w := zero_le_one.trans (hb1 w)
      have prop_fld_1538 : 0 ≤ M w := zero_le_one.trans (hM1 w)
      have h_step_hyp_182 : w.norm (aeval t H) * w.norm (z.val x) ≤ b w ^ k₁ * M w ^ k₂ := by
        rw [h_mem_hyp_4022, map_mul, ((hP E).1 w _ _).1]
        calc _ = (w.norm (aeval t (optionEquivLeft ℤ (Fin n) P).leadingCoeff) * w.norm (z.val x)) *
              w.norm (aeval t c') := by ring
          _ ≤ (b w ^ (s + 2 ^ (s + 1)) * M w ^ s) * (b w ^ 2 ^ (g + 1) * M w ^ g) :=
            mul_le_mul witt_subspace_prop_of_mvpoly_poly_lem_138 hc' ((hP E).1 w _ 0).2.2.1 (by positivity)
          _ = b w ^ k₁ * M w ^ k₂ := by rw [hk₁, hk₂]; ring
      have diff_on_diff_exists_lem_8 := log_le_log (mul_pos (h_norm_lt_hyp_74 w) (by linarith)) h_step_hyp_182
      rw [log_mul (h_norm_lt_hyp_74 w).ne' (by linarith), h_step_hyp_49306] at diff_on_diff_exists_lem_8
      simp only [c]
      linarith
  have h_supp_eq_hyp_20 : (Function.support fun w : Place E => log (b w)).Finite := by
    by_contra hinf
    have h1 : ∑ᶠ w : Place E, log (w.bound 2) = 0 := finsum_of_infinite_support hinf
    have h2 := (hP E).2.2.2.1 2
    rw [h1] at h2
    have hd : 0 < finrank ℚ E := Module.finrank_pos
    have hl : 0 < log (((2 : ℕ+) : ℕ) : ℝ) := by simpa using Real.log_pos one_lt_two
    have : (0 : ℝ) < 2 * finrank ℚ E * log (((2 : ℕ+) : ℕ) : ℝ) := by positivity
    linarith
  have h_supp_eq_hyp : (Function.support fun w : Place E => log (M w)).Finite := by
    have hsub : (Function.support fun w : Place E => log (M w)) ⊆
        ⋃ l : Fin n, {w : Place E | t l ≠ 0 ∧ w.norm (t l) ≠ 1} := by
      intro w hw
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      apply hw
      have hle : M w ≤ 1 := by
        simp only [h_step_hyp_22732]
        apply ciSup_le
        intro i
        refine Fin.cases ?_ (fun l => ?_) i
        · simp [polynomial_rings_eq_lem_2112 hP w]
        · simp only [Fin.cons_succ]
          by_cases h0 : t l = 0
          · rw [h0, ((hP E).1 w 0 0).2.2.2.1.mpr rfl]
            exact zero_le_one
          · exact (by by_contra h1; exact hnot l ⟨h0, h1⟩ : w.norm (t l) = 1).le
      simp [le_antisymm hle (hM1 w)]
    refine (Set.finite_iUnion fun l => ?_).subset hsub
    by_cases h0 : t l = 0
    · simp [h0]
    · exact ((hP E).2.2.1 (t l) h0).1.subset (fun w hw => hw.2)
  have h_supp_eq_hyp_6 : (Function.support fun w : Place E => log (w.norm (aeval t H))).Finite :=
    ((hP E).2.2.1 _ h_eq_hyp_7448).1.subset (fun w hw h => hw (by simp [h]))
  refine ⟨c, ?_, ?_, fun w => ⟨hc0 w, fun x hx => h_step_hyp_59630 w x hx⟩⟩
  · refine ((h_supp_eq_hyp_20.union h_supp_eq_hyp).union h_supp_eq_hyp_6).subset ?_
    intro w hw
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
    apply hw
    simp only [c, hnot.1.1, hnot.1.2, hnot.2, mul_zero, add_zero, sub_zero]
  · have h_sum_hyp_4 : ∑ᶠ w : Place E, log (b w) = 2 * finrank ℚ E * log 2 := by
      simpa using (hP E).2.2.2.1 2
    have h_le_hyp_3772 : Y.height_2 z = ∑ᶠ w : Place E, log (M w) := by
      have hx : (Fin.cons 1 t : Fin (n + 1) → E) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
      exact (hP E).2.2.2.2 (Fin (n + 1)) _ hx
    have infPlaceFinPlaceDiscrDef : 0 ≤ Y.height_2 z := h_le_hyp_3772 ▸ finsum_nonneg h_le_hyp_3986
    have hsum : ∑ᶠ w, c w = k₁ * (2 * finrank ℚ E * log 2) + k₂ * Y.height_2 z := by
      simp only [c]
      rw [finsum_sub_distrib ((h_supp_eq_hyp_20.subset (Function.support_mul_subset_right _ _)).union
          (h_supp_eq_hyp.subset (Function.support_mul_subset_right _ _)) |>.subset (Function.support_add _ _)) h_supp_eq_hyp_6,
        finsum_add_distrib (h_supp_eq_hyp_20.subset (Function.support_mul_subset_right _ _))
          (h_supp_eq_hyp.subset (Function.support_mul_subset_right _ _)),
        ← mul_finsum, ← mul_finsum, h_sum_hyp_4, ← h_le_hyp_3772, ((hP E).2.2.1 _ h_eq_hyp_7448).2, sub_zero]
    have h_le_hyp_12940 : 2 * k₁ ≤ G' s := by
      have hA : s < 2 ^ s := Nat.lt_two_pow_self
      have hB : 2 ^ s ≤ 2 ^ g := Nat.pow_le_pow_right two_pos (by omega)
      have h_norm_lt_hyp_22 : 2 ^ (g + 4) = 16 * 2 ^ g := by ring
      have h1 : 2 * k₁ ≤ 2 ^ (g + 4) := by rw [hk₁, h_norm_lt_hyp_22]; omega
      have h3 : g + 4 ≤ G^[2] g := abs_le_lem_1874 hG 2 g
      have h4 : 2 ^ (g + 4) ≤ G (g + 4) :=
        ((Nat.pow_le_pow_left (by omega) (g + 4)).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 _)
      have h5 : G (g + 4) ≤ G^[4] s := by
        rw [Function.iterate_succ_apply']
        exact hG.1 h3
      exact h1.trans (h4.trans (h5.trans (hG' 4 (by norm_num))))
    have h_le_hyp_8514 : k₂ ≤ G' s := by
      have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : s + g ≤ (g + 2) ^ 2 := by nlinarith
      exact h2.trans (h1.trans ((hG.2 g).trans h_le_hyp_724))
    have h_log_eq_hyp_6 : log 2 ≤ 1 := (log_le_sub_one_of_pos two_pos).trans (by norm_num)
    have hd : (0 : ℝ) ≤ finrank ℚ E := by positivity
    have e1 : (k₁ : ℝ) * (2 * finrank ℚ E * log 2) ≤ G' s * finrank ℚ E := by
      calc (k₁ : ℝ) * (2 * finrank ℚ E * log 2) ≤ k₁ * (2 * finrank ℚ E * 1) := by gcongr
        _ = ((2 * k₁ : ℕ) : ℝ) * finrank ℚ E := by push_cast; ring
        _ ≤ G' s * finrank ℚ E := by gcongr
    have e2 : (k₂ : ℝ) * Y.height_2 z ≤ G' s * Y.height_2 z :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_8514) infPlaceFinPlaceDiscrDef
    rw [hsum]
    linarith

end Arithmetic2.MilnorWood.Cone
