import Proofs.WittSubspace.PointBoundsMatrixLinearQuotients
import Proofs.WittSubspace.SchemeSettingMvpolyPolyInf

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs184.SchemeSetting
open NumberField Height MvPolynomial Module Filter Arithmetic2.V Arithmetic2.PointBounds
open Arithmetic2.V.EffectiveForm (Bounded2 Exceptional matrixDetDef_4)

theorem mvpoly_poly_supp_eventually_lem_6 {σ : Type} (H : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, Bounded2 g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem mvpoly_poly_abs_eq_lem_76 (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | Bounded2 e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_step_hyp_18768 : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩, Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e := fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' h_lt_hyp_1960 h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_step_hyp_18768 H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_step_hyp_18768 H' h_lt_hyp_1960 a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

theorem mvpoly_poly_ne_zero_lem_202 (σ : Type) [Finite σ] (e : ℕ) : ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧
    ∀ (F : Type) [Field F] (x : σ → F), Exceptional e x → aeval x H = 0 := by
  classical
  refine ⟨∏ H ∈ (mvpoly_poly_abs_eq_lem_76 σ e).toFinset.erase 0, H, Finset.prod_ne_zero_iff.2 fun H hH => Finset.ne_of_mem_erase hH,
    ?_⟩
  rintro F _ x ⟨H, h0, hb, hx⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩) hx

variable {m : ℕ}

def core_arithmetic_nonempty_lem (m : ℕ) : Fin (m + 3) → MvPolynomial (Fin m ⊕ Empty) ℤ :=
  Fin.cons 0 (Fin.cons 0 (Fin.cons 1 fun k => X (.inl k)))

theorem abelian_heights_eq_zero_lem_126 : core_arithmetic_nonempty_lem m 0 = 0 := rfl
theorem abelian_heights_eq_zero_lem_72 : core_arithmetic_nonempty_lem m 1 = 0 := rfl
theorem abelian_heights_eq_lem_1334 : core_arithmetic_nonempty_lem m 2 = 1 := rfl
theorem abelian_heights_eq_lem_1850 (k : Fin m) : core_arithmetic_nonempty_lem m (ncard_supp_eq_zero_of_lin_indep_lem k) = X (.inl k) := rfl

theorem abelian_heights_prop_lem_280 {P : Fin (m + 3) → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h : ∀ k, P (ncard_supp_eq_zero_of_lin_indep_lem k)) (j : Fin (m + 3)) :
    P j := Fin.cases h0 (Fin.cases h1 (Fin.cases h2 h)) j

theorem deriv_eq_lem_112 : StrictMono (ncard_supp_eq_zero_of_lin_indep_lem (m := m)) := fun _ _ h => by simpa [ncard_supp_eq_zero_of_lin_indep_lem] using h

theorem deriv_eq_lem_594 (s : Fin m) (j : Fin (m + 3)) :
    pderiv (.inl s) (core_arithmetic_nonempty_lem m j) = if j = ncard_supp_eq_zero_of_lin_indep_lem s then 1 else 0 := by
  have h2 : (2 : Fin (m + 3)) ≠ ncard_supp_eq_zero_of_lin_indep_lem s := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_two] at this
    simp [ncard_supp_eq_zero_of_lin_indep_lem] at this
  have h0 : (0 : Fin (m + 3)) ≠ ncard_supp_eq_zero_of_lin_indep_lem s := (Fin.succ_ne_zero s.succ.succ).symm
  induction j using abelian_heights_prop_lem_280 with
  | h0 => rw [if_neg h0, abelian_heights_eq_zero_lem_126, map_zero]
  | h1 => rw [if_neg (inj_ne_zero_lem_12 s).ne, abelian_heights_eq_zero_lem_72, map_zero]
  | h2 => rw [if_neg h2, abelian_heights_eq_lem_1334, pderiv_one]
  | h k =>
    rw [abelian_heights_eq_lem_1850]
    by_cases hk : k = s
    · rw [hk, pderiv_X_self, if_pos rfl]
    · rw [pderiv_X_of_ne (Sum.inl_injective.ne hk), if_neg (deriv_eq_lem_112.injective.ne hk)]

def MatrixLinearNs108 (F : Type) [Field F] (s : Fin m) (q : Fin m × Fin (m + 3)) : F :=
  (if ncard_supp_eq_zero_of_lin_indep_lem q.1 = ncard_supp_eq_zero_of_lin_indep_lem s then 1 else 0) - if q.2 = ncard_supp_eq_zero_of_lin_indep_lem s then 1 else 0

theorem prod_eq_lem_484 {F : Type} [Field F] (u : Fin m × Fin (m + 3) → F) (p : Fin m → Fin (m + 3))
    (hp : ∀ k, p k < ncard_supp_eq_zero_of_lin_indep_lem k) : matrixDetDef_4 u (MatrixLinearNs108 F) (fun k => (k, p k)) = (∏ k, u (k, p k))⁻¹ := by
  rw [matrixDetDef_4, Matrix.det_of_upperTriangular, ← Finset.prod_inv_distrib]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Matrix.of_apply, MatrixLinearNs108, if_pos rfl, if_neg (hp k).ne, sub_zero, one_div]
  · intro s t h
    have h' : ncard_supp_eq_zero_of_lin_indep_lem t < ncard_supp_eq_zero_of_lin_indep_lem s := deriv_eq_lem_112 h
    rw [Matrix.of_apply, MatrixLinearNs108, if_neg h'.ne, if_neg ((hp t).trans h').ne, sub_zero, zero_div]

theorem abelian_heights_eq_lem_2218 {E : ℕ → ℕ} (hQ : MatrixLinearQuotientsNs E) (m : ℕ) : IsMvpolyPolyInfPlaceExistsPred8 m := by
  obtain ⟨g, ⟨hcard, hg⟩, hb, hb1⟩ := (((eventually_ge_atTop
    (Fintype.card (Fin m ⊕ Empty) + Fintype.card (Fin m × Fin (m + 3)))).and (eventually_ge_atTop (2 * m))).and
    ((eventually_all.2 fun q : Fin m × Fin (m + 3) => mvpoly_poly_supp_eventually_lem_6 (core_arithmetic_nonempty_lem m (ncard_supp_eq_zero_of_lin_indep_lem q.1) - core_arithmetic_nonempty_lem m q.2)).and
      (mvpoly_poly_supp_eventually_lem_6 (1 : MvPolynomial (Fin m ⊕ Empty) ℤ)))).exists
  obtain ⟨H, h_ne_zero_hyp_280, hH⟩ := mvpoly_poly_ne_zero_lem_202 (Fin m) (E g)
  refine ⟨H, E g, h_ne_zero_hyp_280, fun F _ _ z z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 hz a b ha hb' => ?_⟩
  have matrix_linear_exists_lem_288 : ∀ j, aeval (Sum.elim (fun k => z (ncard_supp_eq_zero_of_lin_indep_lem k)) fun e : Empty => e.elim) (core_arithmetic_nonempty_lem m j) = z j := fun j => by
    induction j using abelian_heights_prop_lem_280 with
    | h0 => rw [z0, abelian_heights_eq_zero_lem_126, map_zero]
    | h1 => rw [matrix_linear_mem_lem_1776, abelian_heights_eq_zero_lem_72, map_zero]
    | h2 => rw [matrix_linear_ne_zero_lem_38, abelian_heights_eq_lem_1334, map_one]
    | h k => rw [abelian_heights_eq_lem_1850, aeval_X, Sum.elim_inl]
  have hQ' := hQ g (Fin m) Empty (Fin m × Fin (m + 3)) (fun e => e.elim)
    (fun q => core_arithmetic_nonempty_lem m (ncard_supp_eq_zero_of_lin_indep_lem q.1) - core_arithmetic_nonempty_lem m q.2) (fun _ => 1) hcard (fun e => e.elim) (fun q => ⟨hb q, hb1⟩)
    F (Sum.elim (fun k => z (ncard_supp_eq_zero_of_lin_indep_lem k)) fun e => e.elim)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim) (fun q => z (ncard_supp_eq_zero_of_lin_indep_lem q.1) - z q.2) (MatrixLinearNs108 F)
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun q => by simp [matrix_linear_exists_lem_288])
    (fun s q => by simp [MatrixLinearNs108, Fintype.sum_sum_type, deriv_eq_lem_594, apply_ite (aeval _)])
  have h_eq_hyp_1068 := fun v => prod_eq_lem_484 (fun q => z (ncard_supp_eq_zero_of_lin_indep_lem q.1) - z q.2) (a v) fun k => (ha v k).1
  have h_eq_hyp_5164 := fun w => prod_eq_lem_484 (fun q => z (ncard_supp_eq_zero_of_lin_indep_lem q.1) - z q.2) (b w) fun k => (hb' w k).1
  have h := hQ'.resolve_left (fun h => hz (hH F _ h)) (fun v k => (k, a v k)) (fun w k => (k, b w k))
    (fun v => by rw [h_eq_hyp_1068]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (ha v k).2))
    (fun w => by rw [h_eq_hyp_5164]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hb' w k).2))
  simp only [infPlaceFinPlaceDef_4, h_eq_hyp_1068, h_eq_hyp_5164, Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] at h
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 / (2 * m + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hg)
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add
    (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _)) le_rfl))
  rw [infPlaceFinPlaceDef_8]
  congr!

end MatrixLinearNs184.SchemeSetting
