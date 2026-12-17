import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.NumberField.NumberFieldMvpolyMatrix16
import Proofs.NumberField.NumberFieldPlaceMvpoly31

set_option autoImplicit false

noncomputable section
namespace AuxNs4446
open AuxNs604 AuxNs604.aux_sym_956 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.AuxNs395
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 aux_sym_6190 matrixDetDef_2 aux_lem_31905)

theorem card_le_lem_44 (m e : ℕ) : (aux_lem_33502 (Fin m) e).toFinset.card ≤ (2 ^ (e + 2)) ^ (e + 1) ^ m := by
  classical
  let mon : (Fin m → Fin (e + 1)) → Fin m →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_step_16576 : ∀ H : MvPolynomial (Fin m) ℤ, aux_sym_388 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩, Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial (Fin m) ℤ, aux_sym_388 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e := fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin m → Fin (e + 1) =>
    Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H v => H.coeff (mon v)) (fun H hH => ?_) (fun H hH H' h_step_47210 h => ?_)).trans ?_
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun v => Finset.mem_Icc.2 ?_)
    have := hcoeff H (by simpa using hH) (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_step_16576 H (by simpa using hH) a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_step_16576 H' (by simpa using h_step_47210) a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']
  · rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    refine Nat.pow_le_pow_left (Int.toNat_le.2 ?_) _
    have : (0 : ℤ) < 2 ^ e := by positivity
    push_cast
    rw [pow_add]
    linarith

theorem aux_decl_737 (m e : ℕ) : ∃ H : MvPolynomial (Fin m) ℤ, H ≠ 0 ∧
    H.totalDegree ≤ (2 ^ (e + 2)) ^ (e + 1) ^ m * e ∧
    ∀ (F : Type) [Field F] (x : Fin m → F), aux_sym_6190 e x → aeval x H = 0 := by
  classical
  refine ⟨∏ H ∈ (aux_lem_33502 (Fin m) e).toFinset.erase 0, H,
    Finset.prod_ne_zero_iff.2 fun H hH => Finset.ne_of_mem_erase hH, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ e fun H hH =>
      ((Set.Finite.mem_toFinset _).1 (Finset.mem_of_mem_erase hH)).1).trans ?_)
    exact Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (card_le_lem_44 m e))
  · rintro F _ x ⟨H, h0, hb, hx⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩) hx

theorem aux_lem_19697 (m : ℕ) (j : Fin (m + 3)) : aux_sym_388 1 (aux_sym_296 m j) := by
  obtain ⟨-, h0, hX, hC, -⟩ := aux_lem_31905 (Fin m ⊕ Empty) Empty 1 1 0 0
  induction j using aux_lem_12401 with
  | h0 => exact h0
  | h1 => exact h0
  | h2 => exact hC 1 (by norm_num)
  | h k => exact hX _

theorem aux_lem_16222 {E : ℕ → ℕ} (hQ : AuxNs5905 E) {m g : ℕ} (hm : 1 ≤ m) (hg₀ : g = m * (m + 4)) :
    numberFieldPlaceMvpolyDef_5 m ((2 ^ (E g + 2)) ^ (E g + 1) ^ m * E g) (E g) := by
  have hcard : Fintype.card (Fin m ⊕ Empty) + Fintype.card (Fin m × Fin (m + 3)) ≤ g := by
    rw [hg₀, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_empty]
    exact le_of_eq (by ring)
  have hg : 2 * m ≤ g := by nlinarith
  have hb : ∀ q : Fin m × Fin (m + 3), aux_sym_388 g (aux_sym_296 m (aux_decl_202 q.1) - aux_sym_296 m q.2) := fun q => by
    rw [sub_eq_add_neg]
    exact (aux_lem_31905 _ Empty 2 g _ 0).1 (by omega) ((aux_lem_31905 _ Empty 1 1 _ _).2.2.2.2.2.1 (aux_lem_19697 m _)
      ((aux_lem_31905 _ Empty 1 1 _ 0).2.2.2.2.1 (aux_lem_19697 m _)))
  have hb1 : aux_sym_388 g (1 : MvPolynomial (Fin m ⊕ Empty) ℤ) :=
    (aux_lem_31905 _ Empty 1 g _ 0).1 (by omega) (aux_lem_19697 m 2)
  obtain ⟨H, h_step_8519, hd, hH⟩ := aux_decl_737 m (E g)
  refine ⟨H, h_step_8519, hd, fun F _ _ z z0 aux_sym_7014 aux_sym_619 hz a b ha hb' => ?_⟩
  have aux_sym_2202 : ∀ j, aeval (Sum.elim (fun k => z (aux_decl_202 k)) fun e : Empty => e.elim) (aux_sym_296 m j) = z j := fun j => by
    induction j using aux_lem_12401 with
    | h0 => rw [z0, aux_lem_16921, map_zero]
    | h1 => rw [aux_sym_7014, aux_eq_zero_lem_643, map_zero]
    | h2 => rw [aux_sym_619, aux_eq_lem_6743, map_one]
    | h k => rw [aux_eq_lem_9517, aeval_X, Sum.elim_inl]
  have hQ' := hQ g (Fin m) Empty (Fin m × Fin (m + 3)) (fun e => e.elim)
    (fun q => aux_sym_296 m (aux_decl_202 q.1) - aux_sym_296 m q.2) (fun _ => 1) hcard (fun e => e.elim) (fun q => ⟨hb q, hb1⟩)
    F (Sum.elim (fun k => z (aux_decl_202 k)) fun e => e.elim)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim) (fun q => z (aux_decl_202 q.1) - z q.2) (AuxNs604.aux_sym_956.AuxNs336 F)
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun q => by simp [aux_sym_2202])
    (fun s q => by simp [AuxNs604.aux_sym_956.AuxNs336, Fintype.sum_sum_type, mvpoly_eq_lem_163, apply_ite (aeval _)])
  have h_step_6214 := fun v => prod_eq_lem_139 (fun q => z (aux_decl_202 q.1) - z q.2) (a v) fun k => (ha v k).1
  have h_step_29992 := fun w => prod_eq_lem_139 (fun q => z (aux_decl_202 q.1) - z q.2) (b w) fun k => (hb' w k).1
  have h := hQ'.resolve_left (fun h => hz (hH F _ h)) (fun v k => (k, a v k)) (fun w k => (k, b w k))
    (fun v => by rw [h_step_6214]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (ha v k).2))
    (fun w => by rw [h_step_29992]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hb' w k).2))
  simp only [aux_sym_5267, h_step_6214, h_step_29992, Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] at h
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 / (2 * m + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hg)
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add
    (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _)) le_rfl))
  rw [placeIdealLogDef_4]
  congr!

end AuxNs4446
