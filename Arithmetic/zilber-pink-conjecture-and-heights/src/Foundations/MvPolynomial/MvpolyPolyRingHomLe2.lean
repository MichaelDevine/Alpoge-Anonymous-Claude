module
public import Foundations.MvPolynomial.MvpolyPolyAlgHomEq2
public import Foundations.MvPolynomial.MvpolyPolyRingHomNe2
public import Foundations.MvPolynomial.MvpolyPolyMatrixEq2
public import Foundations.Finset.FinsetSumLe2

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

namespace AuxNs5078

theorem poly_le_of_mvpoly_lem_18 {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (aux_sym_5344 y P).natDegree := by
  refine Polynomial.le_natDegree_of_ne_zero fun h => mem_support_iff.mp ha ?_
  have h1 := coeff_finsupp_eq_zero_of_mvpoly_lem_2 y P (a y) (a.erase y)
  rw [h] at h1
  simpa [Finsupp.erase_add_single] using h1.symm
theorem mvpoly_poly_eq_of_alg_hom_lem {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : AuxNs2322 rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    aux_sym_5344 y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((aux_sym_5344 y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  have hr : τ (X y) - X y ∈ supported k {v | rk v < l} := hy ▸ hτ y
  have aux_sym_4173 : y ∉ {v | rk v < l} := by simp [hy]
  rw [supported_eq_adjoin_X] at hP
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, aux_sym_6589, rfl⟩ := hx
    by_cases hvy : v = y
    · subst hvy
      rw [mvpoly_poly_eq_lem_49, Polynomial.map_X, Polynomial.taylor_X]
      conv_lhs => rw [← add_sub_cancel (X v) (τ (X v))]
      rw [map_add, mvpoly_poly_eq_lem_49, poly_eq_of_mvpoly_lem_21 aux_sym_4173 hr]
    · have h_step_756 : rk v < l :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp aux_sym_6589) fun h => hvy (hrk (h.trans hy.symm))
      have h_step_28715 : τ (X v) ∈ supported k {u | rk u < l} := by
        have h1 : X v ∈ supported k {u | rk u < l} := X_mem_supported.mpr h_step_756
        have h2 : τ (X v) - X v ∈ supported k {u | rk u < l} :=
          supported_mono (fun u (hu : rk u < rk v) => hu.trans h_step_756) (hτ v)
        simpa only [add_sub_cancel] using add_mem h1 h2
      rw [poly_eq_of_mvpoly_lem_21 aux_sym_4173 h_step_28715, mvpoly_poly_eq_lem_40 hvy, Polynomial.map_C, Polynomial.taylor_C]
      rfl
  | algebraMap a => simp [algebraMap_eq, aux_sym_5429]
  | add x z _ _ hx hz => simp only [map_add, Polynomial.map_add, hx, hz]
  | mul x z _ _ hx hz => simp only [map_mul, Polynomial.map_mul, hx, hz, Polynomial.taylor_mul]
end AuxNs5078

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem elim (hw : ∀ v, 0 < w v) (hrk : Function.Injective rk) {P Q : MvPolynomial σ k}
    {N s M l : ℕ} (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hPl : P ∈ supported k {v | rk v < l + 1}) (hQl : Q ∈ supported k {v | rk v < l + 1})
    (hPN : AuxNs5760 w N P) (h_step_17581 : AuxNs5760 w N Q) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ AuxNs5760 w N' R ∧
      0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
      ∀ τ, AuxNs2322 rk τ → AuxNs3256 w s (τ P) → AuxNs3256 w s (τ Q) → AuxNs3256 w s' (τ R) := by
  classical
  have hM' : M ≤ 8 * (M + 1) ^ 2 := by nlinarith
  by_cases hl : P ∈ supported k {v | rk v < l}
  · exact ⟨P, N, s, hP, hl, hPN, hs, hM.trans (Nat.mul_le_mul_right s hM'), fun _ _ h _ => h⟩
  obtain ⟨y, hy⟩ : ∃ y, rk y = l := by
    by_contra h
    push_neg at h
    exact hl (supported_mono (fun v (aux_sym_6589 : rk v < l + 1) =>
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp aux_sym_6589) (h v) : rk v < l)) hPl)
  have hm : 0 < (AuxNs5078.aux_sym_5344 y P).natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => hl ?_
    rw [mem_supported] at hPl ⊢
    intro v aux_sym_6589
    obtain ⟨a, ha, hav⟩ := (mem_vars v).1 aux_sym_6589
    refine lt_of_le_of_ne (Nat.lt_succ_iff.mp (hPl aux_sym_6589)) fun h_step_756 => ?_
    have h1 := AuxNs5078.poly_le_of_mvpoly_lem_18 y ha
    rw [h0, ← hrk (h_step_756.trans hy.symm)] at h1
    exact Finsupp.mem_support_iff.mp hav (Nat.le_zero.mp h1)
  have hR : Polynomial.resultant (AuxNs5078.aux_sym_5344 y P) (AuxNs5078.aux_sym_5344 y Q) ≠ 0 := by
    have e : Polynomial.resultant (AuxNs5078.aux_sym_5344 y P) (AuxNs5078.aux_sym_5344 y Q) =
        rename Subtype.val (Polynomial.resultant (AuxNs5078.aux_sym_7699 (k := k) y P) (AuxNs5078.aux_sym_7699 y Q)) := by
      simp only [AuxNs5078.poly_eq_of_mvpoly_lem_3]
      rw [AuxNs5078.ne_of_mvpoly_lem y P, AuxNs5078.ne_of_mvpoly_lem y Q, Polynomial.resultant_map_map]
      rfl
    have hfg : IsRelPrime (AuxNs5078.aux_sym_7699 (k := k) y P) (AuxNs5078.aux_sym_7699 y Q) := fun d hdP h_step_2756 => by
      have h1 := map_dvd (AuxNs5078.aux_sym_7699 (k := k) y).symm hdP
      have h2 := map_dvd (AuxNs5078.aux_sym_7699 (k := k) y).symm h_step_2756
      simp only [AlgEquiv.symm_apply_apply] at h1 h2
      simpa using (hPQ h1 h2).map (AuxNs5078.aux_sym_7699 (k := k) y)
    have hf : AuxNs5078.aux_sym_7699 (k := k) y P ≠ 0 := fun h => hP ((AuxNs5078.aux_sym_7699 y).injective (by simp [h]))
    rw [e]
    exact fun h => AuxNs5078.aux_lem_15880 hf hfg
      (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have h_step_35685 : ((AuxNs5078.aux_sym_5344 y P).natDegree + (AuxNs5078.aux_sym_5344 y Q).natDegree) * w y ≤ 2 * N := by
    have h1 := AuxNs5078.poly_le_of_mvpoly_lem_19 (y := y) hPN
    have h2 := AuxNs5078.poly_le_of_mvpoly_lem_19 (y := y) h_step_17581
    rw [add_mul]
    linarith
  obtain ⟨hs', hN'⟩ := AuxNs5078.finset_sum_le_lem_107 (by omega) (hw y) hs hM h_step_35685
  refine ⟨_, _, _, hR, AuxNs5078.aux_lem_20832 (supported k {v | rk v < l}).toSubring
    (AuxNs5078.coeff_lt_of_mvpoly_lem_2 hrk hy hPl) (AuxNs5078.coeff_lt_of_mvpoly_lem_2 hrk hy hQl) _ _,
    AuxNs5078.poly_of_mvpoly_coeff_lem_3 (fun i => (AuxNs5078.coeff_of_mvpoly_lem_16 hPN i).mono (Nat.sub_le _ _))
      (fun i => (AuxNs5078.coeff_of_mvpoly_lem_16 h_step_17581 i).mono (Nat.sub_le _ _)) _ _, hs', hN', ?_⟩
  intro τ hτ h_step_27790 h_step_55097
  have e : τ (Polynomial.resultant (AuxNs5078.aux_sym_5344 y P) (AuxNs5078.aux_sym_5344 y Q)) = Polynomial.resultant
      (AuxNs5078.aux_sym_5344 y (τ P)) (AuxNs5078.aux_sym_5344 y (τ Q)) (AuxNs5078.aux_sym_5344 y P).natDegree (AuxNs5078.aux_sym_5344 y Q).natDegree := by
    rw [AuxNs5078.mvpoly_poly_eq_of_alg_hom_lem hrk hy hτ hPl, AuxNs5078.mvpoly_poly_eq_of_alg_hom_lem hrk hy hτ hQl,
      AuxNs5078.poly_eq_lem_131 _ _ _ Polynomial.natDegree_map_le Polynomial.natDegree_map_le,
      Polynomial.resultant_map_map]
    rfl
  rw [e]
  exact AuxNs5078.poly_finset_mem_of_mvpoly_lem_4 (fun i => AuxNs5078.coeff_of_mvpoly_lem_11 h_step_27790 i) (fun i => AuxNs5078.coeff_of_mvpoly_lem_11 h_step_55097 i) _ _
end aux_sym_6310
