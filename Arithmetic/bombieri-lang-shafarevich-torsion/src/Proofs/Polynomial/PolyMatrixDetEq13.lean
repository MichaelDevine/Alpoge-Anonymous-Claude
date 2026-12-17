import Mathlib
import Proofs.Polynomial.Poly
import Proofs.Polynomial.PolyFinrankSubmoduleEq
import Proofs.NumberField.NumberFieldPlacePoly13

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open Polynomial

variable {L : Type} [Field L]

namespace C

theorem poly_eval_eq_lem (G : L[X][X]) (y : L) :
    G.eval (Polynomial.C y) = (Bivariate.swap G).map (evalRingHom y) := by
  have hc : (evalRingHom y).comp (Polynomial.C : L →+* L[X]) = RingHom.id L :=
    RingHom.ext fun a => by simp
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add, map_add, Polynomial.map_add, hp, hq]
  | monomial n f =>
    rw [Bivariate.swap_monomial, Polynomial.map_mul, Polynomial.map_map, hc, Polynomial.map_id,
      eval_monomial, Polynomial.map_C]
    simp

theorem poly_eval_le_lem_6 (G : L[X][X]) (y : L) :
    (G.eval (Polynomial.C y)).natDegree ≤ aux_decl_550 G := by
  rw [poly_eval_eq_lem]
  exact natDegree_map_le

theorem eval_ne_zero_of_poly_lem_9 {m : ℕ} {aux_sym_1797 : L[X][X]} (h : AuxNs699 m aux_sym_1797) (y : L) :
    aux_sym_1797.eval (Polynomial.C y) ≠ 0 := by
  rw [poly_eval_eq_lem]
  exact ne_zero_of_poly_lem_3 (iff_of_poly_lem_18.mpr h) y

theorem poly_card_eq_of_finset_lem_7 {p : L[X]} (hp : p ≠ 0) {S : Finset L} (hS : ∀ a, a ∈ S ↔ p.eval a = 0)
    (aux_sym_8921 : p.natDegree ≤ S.card) :
    p.natDegree = S.card ∧ p = Polynomial.C p.leadingCoeff * ∏ a ∈ S, (X - Polynomial.C a) := by
  have hle : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro a ha
    exact (mem_roots hp).2 ((hS a).1 ha)
  have h1 : S.card ≤ Multiset.card p.roots := by
    simpa using Multiset.card_le_card hle
  have h2 : Multiset.card p.roots ≤ p.natDegree := card_roots' p
  have heq : S.val = p.roots := Multiset.eq_of_le_of_card_le hle (by simp only [Finset.card_val]; omega)
  have hr : Multiset.card p.roots = p.natDegree := by omega
  refine ⟨by omega, ?_⟩
  symm
  rw [Finset.prod_eq_multiset_prod, heq]
  exact C_leadingCoeff_mul_prod_multiset_X_sub_C hr

theorem det_le_of_poly_matrix_lem {k d : ℕ} (M : Matrix (Fin k) (Fin k) L[X][X])
    (hM : ∀ i j, aux_decl_550 (M i j) ≤ d) : aux_decl_550 M.det ≤ k * d := by
  unfold aux_decl_550
  rw [Matrix.det_apply, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  rw [Units.smul_def, map_zsmul, map_prod, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (Bivariate.swap (M (σ i) i)).natDegree ≤ ∑ _i : Fin k, d :=
        Finset.sum_le_sum (fun i _ => hM _ _)
    _ = k * d := by simp

theorem le_of_poly_coeff_lem_10 {m1 aux_sym_1112 : ℕ} (F G : L[X][X][X]) (d : ℕ)
    (hF : ∀ k, aux_decl_550 (F.coeff k) ≤ d) (hG : ∀ k, aux_decl_550 (G.coeff k) ≤ d) (i j : Fin (m1 + aux_sym_1112)) :
    aux_decl_550 (sylvester F G m1 aux_sym_1112 i j) ≤ d := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG _
    · simp [aux_decl_550]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hF _
    · simp [aux_decl_550]

end C

theorem eval_aux {m : ℕ} {h_step_4296 h_step_33704 : L[X][X]} (h1 : AuxNs699 m h_step_4296) (h2 : AuxNs699 m h_step_33704) :
    ∃ P Q : L[X], P.natDegree ≤ 3 * m ^ 2 ∧ Q.natDegree ≤ 3 * m ^ 2 ∧
      ∀ x : L, aux_sym_142 h_step_4296 h_step_33704 x → Q.eval x ≠ 0 ∧ P.eval x = Q.eval x * aux_sym_4184 h_step_4296 h_step_33704 x := by
  classical
  obtain ⟨F, h_step_29193⟩ : ∃ F : L[X][X][X], F = h_step_4296.map (Polynomial.C : L[X] →+* L[X][X]) := ⟨_, rfl⟩
  obtain ⟨G, h_step_15761⟩ : ∃ G : L[X][X][X],
      G = h_step_33704.map (Polynomial.mapRingHom (Polynomial.C : L →+* L[X])) := ⟨_, rfl⟩
  obtain ⟨R, h_step_40938⟩ : ∃ R : L[X][X], R = resultant F G (polyDef_208 h_step_4296) (polyDef_208 h_step_33704) := ⟨_, rfl⟩
  obtain ⟨n, h_step_53776⟩ : ∃ n : ℕ, n = polyDef_208 h_step_4296 * aux_decl_550 h_step_33704 := ⟨_, rfl⟩
  have hm : 1 ≤ m := le_trans h1.2.1 h1.2.2.1
  have aux_sym_3668 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hnpos : 0 < n := h_step_53776 ▸ Nat.mul_pos h1.2.2.2.1 h2.2.1
  have hF : ∀ k, aux_decl_550 (F.coeff k) ≤ aux_decl_550 h_step_4296 := by
    intro k
    rw [h_step_29193, coeff_map]
    unfold aux_decl_550
    rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
    exact (C.poly_coeff_iff_lem_6.mp le_rfl) k
  have hG : ∀ k, aux_decl_550 (G.coeff k) ≤ aux_decl_550 h_step_4296 := by
    intro k
    rw [h_step_15761, coeff_map, coe_mapRingHom]
    unfold aux_decl_550
    rw [Bivariate.swap_map_C, natDegree_C]
    exact Nat.zero_le _
  have hR : aux_decl_550 R ≤ (polyDef_208 h_step_4296 + polyDef_208 h_step_33704) * aux_decl_550 h_step_4296 := by
    rw [h_step_40938]
    exact C.det_le_of_poly_matrix_lem _ (C.le_of_poly_coeff_lem_10 F G _ hF hG)
  have hbound : (polyDef_208 h_step_4296 + polyDef_208 h_step_33704) * aux_decl_550 h_step_4296 ≤ 2 * m ^ 2 := by
    calc (polyDef_208 h_step_4296 + polyDef_208 h_step_33704) * aux_decl_550 h_step_4296 ≤ (m + m) * m :=
          Nat.mul_le_mul (Nat.add_le_add h1.2.2.2.2 h2.2.2.2.2) h1.2.2.1
      _ = 2 * m ^ 2 := by ring
  have hQ : ∀ k, (R.coeff k).natDegree ≤ 2 * m ^ 2 := fun k =>
    (C.poly_coeff_iff_lem_6.mp (hR.trans hbound)) k
  refine ⟨Polynomial.C (n : L) * X * R.coeff n + R.coeff (n - 1), R.coeff n, ?_, ?_, ?_⟩
  · have e1 : (Polynomial.C (n : L) * X * R.coeff n).natDegree ≤ 1 + 2 * m ^ 2 :=
      natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le _ _).trans natDegree_X_le) (hQ n))
    have e2 := hQ (n - 1)
    refine (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  · have := hQ n
    omega
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨aux_sym_1305, aux_sym_706⟩ : ∃ aux_sym_1305 : L[X], aux_sym_1305 = aux_sym_347 h_step_4296 x := ⟨_, rfl⟩
  have h_step_45458 : aux_sym_1305 ≠ 0 := aux_sym_706 ▸ C.ne_zero_of_poly_lem_3 h1 x
  obtain ⟨S1, h_step_45583⟩ : ∃ S1 : Finset L, S1 = aux_sym_8060 h_step_4296 x := ⟨_, rfl⟩
  have hS1 : ∀ y, y ∈ S1 ↔ aux_sym_1305.eval y = 0 := fun y => by
    rw [h_step_45583, aux_sym_706]
    unfold aux_sym_8060
    rw [Multiset.mem_toFinset, mem_roots (aux_sym_706 ▸ h_step_45458), IsRoot.def]
  have h_step_32069 : S1.card = polyDef_208 h_step_4296 := h_step_45583 ▸ hx1
  obtain ⟨-, h_step_37172⟩ := C.poly_card_eq_of_finset_lem_7 h_step_45458 hS1
    (by rw [h_step_32069, aux_sym_706]; unfold aux_sym_347; exact natDegree_map_le)
  obtain ⟨g, hg⟩ : ∃ g : L → L[X], ∀ y, g y = aux_sym_347 (Bivariate.swap h_step_33704) y := ⟨_, fun _ => rfl⟩
  have hgne : ∀ y, g y ≠ 0 := fun y => (hg y) ▸ C.ne_zero_of_poly_lem_3 (C.iff_of_poly_lem_18.mpr h2) y
  obtain ⟨aux_sym_7370, h_step_48650⟩ : ∃ aux_sym_7370 : L → Finset L, ∀ y, aux_sym_7370 y = aux_sym_8060 (Bivariate.swap h_step_33704) y :=
    ⟨_, fun _ => rfl⟩
  have hS2 : ∀ y x', x' ∈ aux_sym_7370 y ↔ (g y).eval x' = 0 := fun y x' => by
    rw [h_step_48650, hg]
    unfold aux_sym_8060
    rw [Multiset.mem_toFinset, mem_roots (hg y ▸ hgne y), IsRoot.def]
  have h_step_7409 : ∀ y ∈ S1, (aux_sym_7370 y).card = aux_decl_550 h_step_33704 := by
    intro y hy
    rw [h_step_48650]
    exact hx2 y (h_step_45583 ▸ hy)
  have h_step_11026 : ∀ y ∈ S1,
      g y = Polynomial.C (g y).leadingCoeff * ∏ a ∈ aux_sym_7370 y, (X - Polynomial.C a) := fun y hy =>
    (C.poly_card_eq_of_finset_lem_7 (hgne y) (hS2 y)
      (by rw [h_step_7409 y hy, hg]; unfold aux_sym_347; exact natDegree_map_le)).2
  have hc : (evalRingHom x).comp (Polynomial.C : L →+* L[X]) = RingHom.id L :=
    RingHom.ext fun a => by simp
  have hF' : F.map (Polynomial.mapRingHom (evalRingHom x)) = aux_sym_1305.map Polynomial.C := by
    rw [h_step_29193, aux_sym_706]
    unfold aux_sym_347
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a => by simp
  have hG' : G.map (Polynomial.mapRingHom (evalRingHom x)) = h_step_33704 := by
    rw [h_step_15761, Polynomial.map_map]
    have : (Polynomial.mapRingHom (evalRingHom x)).comp
        (Polynomial.mapRingHom (Polynomial.C : L →+* L[X])) = RingHom.id L[X] :=
      RingHom.ext fun c => by simp [hc]
    rw [this, Polynomial.map_id]
  have h_step_22666 : R.map (evalRingHom x) = resultant (aux_sym_1305.map Polynomial.C) h_step_33704 (polyDef_208 h_step_4296) (polyDef_208 h_step_33704) := by
    have h := resultant_map_map F G (polyDef_208 h_step_4296) (polyDef_208 h_step_33704) (Polynomial.mapRingHom (evalRingHom x))
    rw [hF', hG', coe_mapRingHom] at h
    rw [h, h_step_40938]
  have h_step_16848 : aux_sym_1305.map Polynomial.C = Polynomial.C (Polynomial.C aux_sym_1305.leadingCoeff) *
      ∏ a ∈ S1, (X - Polynomial.C (Polynomial.C a)) := by
    conv_lhs => rw [h_step_37172]
    simp [Polynomial.map_prod]
  have h_step_12368 : (∏ a ∈ S1, (X - Polynomial.C (Polynomial.C a) : L[X][X])).natDegree = polyDef_208 h_step_4296 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, h_step_32069]
  have h_step_48273 : R.map (evalRingHom x) =
      Polynomial.C (aux_sym_1305.leadingCoeff ^ polyDef_208 h_step_33704) * ∏ a ∈ S1, g a := by
    rw [h_step_22666, h_step_16848, resultant_C_mul_left]
    conv_lhs => rw [← h_step_12368]
    rw [resultant_prod_left S1 (fun a => (X - Polynomial.C (Polynomial.C a) : L[X][X])) h_step_33704 (polyDef_208 h_step_33704)
      (by simp) le_rfl, map_pow]
    congr 1
    refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [natDegree_X_sub_C, resultant_X_sub_C_left (g := h_step_33704) (n := polyDef_208 h_step_33704) (r := Polynomial.C a) le_rfl, hg,
      C.poly_eval_eq_lem]
    rfl
  obtain ⟨T, h_step_53689⟩ : ∃ T : Finset (L × L),
      T = (S1 ×ˢ S1.biUnion aux_sym_7370).filter (fun p => p.2 ∈ aux_sym_7370 p.1) := ⟨_, rfl⟩
  have hT : ∀ p, p ∈ T ↔ p.1 ∈ S1 ∧ p.2 ∈ aux_sym_7370 p.1 := by
    intro p
    rw [h_step_53689, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨h_step_48525, _⟩, h2'⟩
      exact ⟨h_step_48525, h2'⟩
    · rintro ⟨h_step_48525, h2'⟩
      exact ⟨⟨h_step_48525, Finset.mem_biUnion.2 ⟨_, h_step_48525, h2'⟩⟩, h2'⟩
  obtain ⟨c, h_step_47321⟩ : ∃ c : L, c = aux_sym_1305.leadingCoeff ^ polyDef_208 h_step_33704 * ∏ a ∈ S1, (g a).leadingCoeff :=
    ⟨_, rfl⟩
  have h_step_4310 : c ≠ 0 := by
    rw [h_step_47321]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.2 h_step_45458))
      (Finset.prod_ne_zero_iff.2 fun a _ => leadingCoeff_ne_zero.2 (hgne a))
  have hres : R.map (evalRingHom x) = Polynomial.C c * ∏ p ∈ T, (X - Polynomial.C p.2) := by
    rw [h_step_48273, Finset.prod_congr rfl h_step_11026, Finset.prod_mul_distrib,
      Finset.prod_finset_product T S1 aux_sym_7370 hT (f := fun p => X - Polynomial.C p.2), h_step_47321,
      map_mul, map_prod, mul_assoc]
  have hTcard : T.card = n := by
    rw [Finset.card_eq_sum_ones, Finset.sum_finset_product T S1 aux_sym_7370 hT]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h_step_7409, Finset.sum_const, smul_eq_mul, h_step_32069, h_step_53776]
  have h_step_16576 : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).Monic :=
    monic_prod_of_monic _ _ (fun p _ => monic_X_sub_C _)
  have aux_sym_8921 : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).natDegree = n := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hTcard]
  have hnext : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).nextCoeff = -∑ p ∈ T, p.2 :=
    prod_X_sub_C_nextCoeff (s := T) (fun p => p.2)
  have h_step_36023 : ∀ k, (R.coeff k).eval x = (R.map (evalRingHom x)).coeff k := fun k => by
    rw [coeff_map, coe_evalRingHom]
  have hQx : (R.coeff n).eval x = c := by
    rw [h_step_36023, hres, coeff_C_mul, ← aux_sym_8921, h_step_16576.coeff_natDegree, mul_one]
  have hPx : (R.coeff (n - 1)).eval x = c * (-∑ p ∈ T, p.2) := by
    rw [h_step_36023, hres, coeff_C_mul, ← hnext, nextCoeff_of_natDegree_pos (by omega), aux_sym_8921]
  have hsum : ∑ p ∈ T, p.2 = ∑ y ∈ aux_sym_8060 h_step_4296 x, ∑ x' ∈ aux_sym_8060 (Bivariate.swap h_step_33704) y, x' := by
    rw [Finset.sum_finset_product T S1 aux_sym_7370 hT, h_step_45583]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [h_step_48650]
  refine ⟨by rw [hQx]; exact h_step_4310, ?_⟩
  rw [aux_sym_4184, ← hsum, ← h_step_53776]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [hQx, hPx]
  ring

end AuxNs604
