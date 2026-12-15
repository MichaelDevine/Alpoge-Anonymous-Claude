import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.AbelianHeights.SchemeSettingMvpolyPolySupp
import Proofs.WittSubspace.AbelianHeightsNs372MvpolyPolyInf

set_option autoImplicit false

noncomputable section
namespace AbelianHeightsNs372
open MatrixLinearNs184 MatrixLinearNs184.SchemeSetting NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.PointBounds
open Arithmetic2.V.EffectiveForm (Bounded2 Exceptional matrixDetDef_4 combinatorics_graph_eq_lem_6106)

theorem card_le_lem_96 (m e : ℕ) : (mvpoly_poly_abs_eq_lem_76 (Fin m) e).toFinset.card ≤ (2 ^ (e + 2)) ^ (e + 1) ^ m := by
  classical
  let mon : (Fin m → Fin (e + 1)) → Fin m →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_step_hyp_18768 : ∀ H : MvPolynomial (Fin m) ℤ, Bounded2 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩, Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial (Fin m) ℤ, Bounded2 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e := fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin m → Fin (e + 1) =>
    Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H v => H.coeff (mon v)) (fun H hH => ?_) (fun H hH H' h_lt_hyp_1960 h => ?_)).trans ?_
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun v => Finset.mem_Icc.2 ?_)
    have := hcoeff H (by simpa using hH) (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_step_hyp_18768 H (by simpa using hH) a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_step_hyp_18768 H' (by simpa using h_lt_hyp_1960) a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']
  · rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    refine Nat.pow_le_pow_left (Int.toNat_le.2 ?_) _
    have : (0 : ℤ) < 2 ^ e := by positivity
    push_cast
    rw [pow_add]
    linarith

theorem mvpoly_poly_tot_deg_ne_zero_lem_28 (m e : ℕ) : ∃ H : MvPolynomial (Fin m) ℤ, H ≠ 0 ∧
    H.totalDegree ≤ (2 ^ (e + 2)) ^ (e + 1) ^ m * e ∧
    ∀ (F : Type) [Field F] (x : Fin m → F), Exceptional e x → aeval x H = 0 := by
  classical
  refine ⟨∏ H ∈ (mvpoly_poly_abs_eq_lem_76 (Fin m) e).toFinset.erase 0, H,
    Finset.prod_ne_zero_iff.2 fun H hH => Finset.ne_of_mem_erase hH, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ e fun H hH =>
      ((Set.Finite.mem_toFinset _).1 (Finset.mem_of_mem_erase hH)).1).trans ?_)
    exact Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (card_le_lem_96 m e))
  · rintro F _ x ⟨H, h0, hb, hx⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩) hx

theorem abelian_heights_eq_lem_1918 (m : ℕ) (j : Fin (m + 3)) : Bounded2 1 (core_arithmetic_nonempty_lem m j) := by
  obtain ⟨-, h0, hX, hC, -⟩ := combinatorics_graph_eq_lem_6106 (Fin m ⊕ Empty) Empty 1 1 0 0
  induction j using abelian_heights_prop_lem_280 with
  | h0 => exact h0
  | h1 => exact h0
  | h2 => exact hC 1 (by norm_num)
  | h k => exact hX _

theorem abelian_heights_prop_lem_368 {E : ℕ → ℕ} (hQ : MatrixLinearQuotientsNs E) {m g : ℕ} (hm : 1 ≤ m) (hg₀ : g = m * (m + 4)) :
    IsMvpolyPolyInfPlaceExistsPred m ((2 ^ (E g + 2)) ^ (E g + 1) ^ m * E g) (E g) := by
  have hcard : Fintype.card (Fin m ⊕ Empty) + Fintype.card (Fin m × Fin (m + 3)) ≤ g := by
    rw [hg₀, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_empty]
    exact le_of_eq (by ring)
  have hg : 2 * m ≤ g := by nlinarith
  have hb : ∀ q : Fin m × Fin (m + 3), Bounded2 g (core_arithmetic_nonempty_lem m (ncard_supp_eq_zero_of_lin_indep_lem q.1) - core_arithmetic_nonempty_lem m q.2) := fun q => by
    rw [sub_eq_add_neg]
    exact (combinatorics_graph_eq_lem_6106 _ Empty 2 g _ 0).1 (by omega) ((combinatorics_graph_eq_lem_6106 _ Empty 1 1 _ _).2.2.2.2.2.1 (abelian_heights_eq_lem_1918 m _)
      ((combinatorics_graph_eq_lem_6106 _ Empty 1 1 _ 0).2.2.2.2.1 (abelian_heights_eq_lem_1918 m _)))
  have hb1 : Bounded2 g (1 : MvPolynomial (Fin m ⊕ Empty) ℤ) :=
    (combinatorics_graph_eq_lem_6106 _ Empty 1 g _ 0).1 (by omega) (abelian_heights_eq_lem_1918 m 2)
  obtain ⟨H, h_ne_zero_hyp_280, hd, hH⟩ := mvpoly_poly_tot_deg_ne_zero_lem_28 m (E g)
  refine ⟨H, h_ne_zero_hyp_280, hd, fun F _ _ z z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 hz a b ha hb' => ?_⟩
  have matrix_linear_exists_lem_288 : ∀ j, aeval (Sum.elim (fun k => z (ncard_supp_eq_zero_of_lin_indep_lem k)) fun e : Empty => e.elim) (core_arithmetic_nonempty_lem m j) = z j := fun j => by
    induction j using abelian_heights_prop_lem_280 with
    | h0 => rw [z0, abelian_heights_eq_zero_lem_126, map_zero]
    | h1 => rw [matrix_linear_mem_lem_1776, abelian_heights_eq_zero_lem_72, map_zero]
    | h2 => rw [matrix_linear_ne_zero_lem_38, abelian_heights_eq_lem_1334, map_one]
    | h k => rw [abelian_heights_eq_lem_1850, aeval_X, Sum.elim_inl]
  have hQ' := hQ g (Fin m) Empty (Fin m × Fin (m + 3)) (fun e => e.elim)
    (fun q => core_arithmetic_nonempty_lem m (ncard_supp_eq_zero_of_lin_indep_lem q.1) - core_arithmetic_nonempty_lem m q.2) (fun _ => 1) hcard (fun e => e.elim) (fun q => ⟨hb q, hb1⟩)
    F (Sum.elim (fun k => z (ncard_supp_eq_zero_of_lin_indep_lem k)) fun e => e.elim)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim) (fun q => z (ncard_supp_eq_zero_of_lin_indep_lem q.1) - z q.2) (MatrixLinearNs184.SchemeSetting.MatrixLinearNs108 F)
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun q => by simp [matrix_linear_exists_lem_288])
    (fun s q => by simp [MatrixLinearNs184.SchemeSetting.MatrixLinearNs108, Fintype.sum_sum_type, deriv_eq_lem_594, apply_ite (aeval _)])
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

end AbelianHeightsNs372
