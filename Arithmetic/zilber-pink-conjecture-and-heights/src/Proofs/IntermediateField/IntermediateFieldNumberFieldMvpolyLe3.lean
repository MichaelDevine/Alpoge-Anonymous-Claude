import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq14
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly49
import Proofs.Matrix.MatrixDetSubmodule5
import Proofs.IntermediateField.IntermediateFieldPolyFinrank2
import Proofs.General.AuxLemmas35
import Proofs.General.AuxLemmas61
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq9
import Proofs.MvPolynomial.MvpolyPolySubmoduleLe2
import Proofs.Polynomial.PolyMatrixDet18
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

open IntermediateField Polynomial Height

noncomputable section

theorem sum_le_lem_419 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}
    [Fintype ι] (r : ι → K) : logHeight r ≤ ∑ i, logHeight₁ (r i) := by
  classical
  let e := Fintype.equivFin ι
  have h1 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.sum_le_lem_437 (r ∘ e.symm)
  rw [logHeight_comp_equiv] at h1
  have h2 : ∑ i : Fin (Fintype.card ι), logHeight₁ ((r ∘ e.symm) i) = ∑ i, logHeight₁ (r i) :=
    Equiv.sum_comp e.symm (fun i => logHeight₁ (r i))
  linarith

theorem aux_le_lem_2534 {K : Type*} [Field K] [AdmissibleAbsValues K] (δ : ℕ) (φ : K) :
    logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) ≤ δ * logHeight₁ φ := by
  classical
  let x : Fin δ → Fin 2 → K := fun _ => ![φ, 1]
  have hx : ∀ a, x a ≠ 0 := fun a h0 =>
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [x] using congrFun h0 1)
  let f : Fin (δ + 1) → (Fin δ → Fin 2) := fun j a => if (a : ℕ) < j then 0 else 1
  have hT : (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a)) ∘ f =
      fun j : Fin (δ + 1) => φ ^ (j : ℕ) := by
    ext j
    have hj := j.isLt
    have e1 : ∀ a : Fin δ, x a (f j a) = if (a : ℕ) < j then φ else 1 := by
      intro a
      simp only [x, f]
      split_ifs <;> rfl
    simp only [Function.comp_apply, e1]
    rw [Fin.prod_univ_eq_prod_range (fun a => if a < (j : ℕ) then φ else 1) δ, Finset.prod_ite,
      Finset.prod_const, Finset.prod_const_one, mul_one]
    have hf : (Finset.range δ).filter (fun a => a < (j : ℕ)) = Finset.range j := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range]
  have h1 := logHeight_comp_le f (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a))
  rw [hT, logHeight_fun_prod_eq hx] at h1
  simpa [x, logHeight₁_eq_logHeight] using h1

theorem log_sum_le_lem_33 {K : Type*} [Field K] [AdmissibleAbsValues K] (d δ : ℕ)
    (hd : 1 ≤ d) (A : Fin (d + 1) × Fin (δ + 1) → K) (φ y : K)
    (hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ ^ (j : ℕ) ≠ 0)
    (h : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)) * y ^ (i : ℕ) = 0) :
    logHeight₁ y ≤ (totalWeight K : ℝ) * Real.log d + (totalWeight K : ℝ) * Real.log (δ + 1) +
      ∑ aux_sym_9412, logHeight₁ (A aux_sym_9412) + δ * logHeight₁ φ := by
  let r : Fin (d + 1) → K := fun i => ∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)
  have h_step_20972 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_9361 d hd r hr y h
  have h_step_21006 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : logHeight₁ y ≤ Real.log ((d : ℝ) ^ totalWeight K * mulHeight r) :=
    Real.log_le_log (mulHeight₁_pos _) h_step_20972
  rw [Real.log_mul (pow_ne_zero _ h_step_21006) (mulHeight_ne_zero r), Real.log_pow,
    ← logHeight_eq_log_mulHeight] at h1
  have h2 : logHeight r ≤ totalWeight K * Real.log (Nat.card (Fin (δ + 1))) + logHeight A +
      logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) :=
    logHeight_linearMap_apply_le A (fun j : Fin (δ + 1) => φ ^ (j : ℕ))
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h2
  have h3 := sum_le_lem_419 A
  have h4 := aux_le_lem_2534 δ φ
  linarith

end

end aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

namespace aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

open IntermediateField Polynomial Height

noncomputable section

theorem eval_eq_lem_121 (φ y : ℂ) (G : Polynomial (Polynomial ℂ)) :
    Polynomial.evalEval φ y G = (G.map (Polynomial.evalRingHom φ)).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.evalEval_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n a => simp [Polynomial.evalEval]

theorem aux_lem_30697 : aux_sym_2662.AuxNs5951.aux_sym_7683 := by
  intro G δ halg aux_sym_8921
  classical
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + Real.log ((δ : ℝ) + 1) +
    ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      aux_sym_8266.aux_decl_372 ((G.coeff i).coeff j), ?_⟩
  intro φ y hφ aux_sym_5102 aux_sym_8036
  set f := G.map (Polynomial.evalRingHom φ) with hf
  have h_step_36023 : ∀ i, f.coeff i = ∑ j ∈ Finset.range (δ + 1), (G.coeff i).coeff j * φ ^ j := by
    intro i
    rw [hf, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (aux_sym_8921 i))]
  have hfy : f.eval y = 0 := by rw [← eval_eq_lem_121]; exact aux_sym_5102
  have h_step_30869 : f.natDegree ≤ G.natDegree := Polynomial.natDegree_map_le
  have hd : 1 ≤ f.natDegree := by
    by_contra h0
    have h_step_44196 : f.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h_step_44196
    rw [hC, Polynomial.eval_C] at hfy
    apply aux_sym_8036
    rw [hC, hfy, map_zero]
  have h_step_735 : ∀ L : IntermediateField ℚ ℂ, φ ∈ L →
      (∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L) → ∀ n, f.coeff n ∈ L := by
    intro L h_step_18507 h_step_54951 n
    by_cases hn : n ≤ G.natDegree
    · rw [h_step_36023]
      exact sum_mem fun j hj => mul_mem (h_step_54951 n hn j (by
        have := Finset.mem_range.mp hj; omega)) (pow_mem h_step_18507 _)
    · rw [hf, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_mem _
  let T : Finset ℂ := insert φ ((Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1)).image
    (fun aux_sym_9412 : ℕ × ℕ => (G.coeff aux_sym_9412.1).coeff aux_sym_9412.2))
  have h_step_41633 : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hφ
    · obtain ⟨aux_sym_9412, _, rfl⟩ := Finset.mem_image.mp hz
      exact halg _ _
  have h_step_26337 : ∀ L : IntermediateField ℚ ℂ, (∀ z ∈ T, z ∈ L) →
      ∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L := by
    intro L hL i hi j hj
    have hij : ((i, j) : ℕ × ℕ) ∈ Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    exact hL _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun aux_sym_9412 : ℕ × ℕ => (G.coeff aux_sym_9412.1).coeff aux_sym_9412.2) hij))
  obtain ⟨aux_sym_849, hF0, hm0⟩ := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.intermediate_field_complex_mem_lem_2 T h_step_41633
  have h_step_42039 : IsAlgebraic ℚ y := by
    have : Algebra.IsAlgebraic ℚ aux_sym_849 := Algebra.IsAlgebraic.of_finite ℚ aux_sym_849
    have hlift : f ∈ Polynomial.lifts (algebraMap aux_sym_849 ℂ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨f.coeff n, h_step_735 aux_sym_849 (hm0 φ (Finset.mem_insert_self _ _)) (h_step_26337 aux_sym_849 hm0) n⟩, rfl⟩
    obtain ⟨g, hg⟩ := (Polynomial.mem_lifts f).mp hlift
    have hg0 : g ≠ 0 := by
      rintro rfl
      apply aux_sym_8036
      rw [← hg, Polynomial.map_zero]
    have h_step_3772 : IsAlgebraic aux_sym_849 y :=
      ⟨g, hg0, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hg, hfy]⟩
    exact IsAlgebraic.restrictScalars ℚ h_step_3772
  obtain ⟨F, hF, hm⟩ := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.intermediate_field_complex_mem_lem_2 (insert y T) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h_step_42039
    · exact h_step_41633 z hz)
  have : NumberField F := {}
  have h_step_25893 : ∀ z ∈ T, z ∈ F := fun z hz => hm z (Finset.mem_insert_of_mem hz)
  have aux_sym_3576 := h_step_26337 F h_step_25893
  set d := f.natDegree with h_step_12493
  have hA1 : ∀ i : Fin (d + 1), (i : ℕ) ≤ G.natDegree := fun i => by
    have := i.isLt
    omega
  have hA2 : ∀ j : Fin (δ + 1), (j : ℕ) ≤ δ := fun j => Nat.lt_succ_iff.mp j.isLt
  let A : Fin (d + 1) × Fin (δ + 1) → F := fun aux_sym_9412 =>
    ⟨(G.coeff aux_sym_9412.1).coeff aux_sym_9412.2, aux_sym_3576 _ (hA1 aux_sym_9412.1) _ (hA2 aux_sym_9412.2)⟩
  let φ' : F := ⟨φ, h_step_25893 φ (Finset.mem_insert_self _ _)⟩
  let y' : F := ⟨y, hm y (Finset.mem_insert_self _ _)⟩
  have aux_sym_10077 : ∀ i : Fin (d + 1),
      algebraMap F ℂ (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) = f.coeff i := by
    intro i
    rw [map_sum, h_step_36023, ← Fin.sum_univ_eq_sum_range (fun j => (G.coeff i).coeff j * φ ^ j)]
    simp only [map_mul, map_pow]
    rfl
  have hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ' ^ (j : ℕ) ≠ 0 := by
    intro h0
    have h1 := aux_sym_10077 (Fin.last d)
    rw [h0, map_zero, Fin.val_last] at h1
    exact aux_sym_8036 (Polynomial.leadingCoeff_eq_zero.mp h1.symm)
  have hsum : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) * y' ^ (i : ℕ) = 0 := by
    apply (algebraMap F ℂ).injective
    rw [map_sum, map_zero]
    simp only [map_mul, map_pow, aux_sym_10077]
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hfy
    exact hfy
  have hL := log_sum_le_lem_33 d δ hd A φ' y' hr hsum
  rw [aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.finrank_eq_of_intermediate_field_number_field_lem_2 F] at hL
  have hn := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.finrank_lt_lem_8 F
  set n : ℝ := (Module.finrank ℚ F : ℝ) with h_step_53776
  have hy : aux_sym_8266.aux_decl_372 y = logHeight₁ y' / n := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_lem_32687 F y'
  have h_step_20418 : aux_sym_8266.aux_decl_372 φ = logHeight₁ φ' / n := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_lem_32687 F φ'
  have h_step_17840 : ∀ aux_sym_9412, aux_sym_8266.aux_decl_372 ((G.coeff aux_sym_9412.1).coeff aux_sym_9412.2) = logHeight₁ (A aux_sym_9412) / n :=
    fun aux_sym_9412 => aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_lem_32687 F (A aux_sym_9412)
  have key : aux_sym_8266.aux_decl_372 y ≤ Real.log d + Real.log (δ + 1) +
      ∑ aux_sym_9412 : Fin (d + 1) × Fin (δ + 1), aux_sym_8266.aux_decl_372 ((G.coeff aux_sym_9412.1).coeff aux_sym_9412.2) + δ * aux_sym_8266.aux_decl_372 φ := by
    rw [hy, h_step_20418, Finset.sum_congr rfl (fun aux_sym_9412 _ => h_step_17840 aux_sym_9412), ← Finset.sum_div]
    have e1 := div_le_div_of_nonneg_right hL hn.le
    have e2 : (n * Real.log d + n * Real.log (δ + 1) + ∑ aux_sym_9412, logHeight₁ (A aux_sym_9412) +
        δ * logHeight₁ φ') / n = Real.log d + Real.log (δ + 1) + (∑ aux_sym_9412, logHeight₁ (A aux_sym_9412)) / n +
        δ * (logHeight₁ φ' / n) := by
      rw [add_div, add_div, add_div, mul_div_cancel_left₀ _ hn.ne',
        mul_div_cancel_left₀ _ hn.ne', mul_div_assoc]
    linarith
  have h_step_40286 : Real.log d ≤ Real.log ((G.natDegree : ℝ) + 1) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < d))
    have : (d : ℝ) ≤ G.natDegree := by exact_mod_cast h_step_30869
    linarith
  have h_step_18220 : ∑ aux_sym_9412 : Fin (d + 1) × Fin (δ + 1), aux_sym_8266.aux_decl_372 ((G.coeff aux_sym_9412.1).coeff aux_sym_9412.2) ≤
      ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        aux_sym_8266.aux_decl_372 ((G.coeff i).coeff j) := by
    have inner : ∀ i : ℕ, ∑ j : Fin (δ + 1), aux_sym_8266.aux_decl_372 ((G.coeff i).coeff j) =
        ∑ j ∈ Finset.range (δ + 1), aux_sym_8266.aux_decl_372 ((G.coeff i).coeff j) :=
      fun i => Fin.sum_univ_eq_sum_range (fun j => aux_sym_8266.aux_decl_372 ((G.coeff i).coeff j)) (δ + 1)
    rw [Fintype.sum_prod_type]
    dsimp only
    simp only [inner]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => ∑ j ∈ Finset.range (δ + 1), aux_sym_8266.aux_decl_372 ((G.coeff i).coeff j)) (d + 1)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i _ _
      exact Finset.sum_nonneg fun j _ => aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_7207 _ (halg _ _)
  linarith

end

end aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

namespace aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

open aux_sym_2662

noncomputable section

theorem aux_sym_1647 (z : aux_sym_1422.aux_sym_4014) : IsAlgebraic ℚ (algebraMap aux_sym_1422.aux_sym_4014 ℂ z) :=
  mem_algebraicClosure_iff.1 z.2

theorem mem_of_ideal_complex_lem_2 {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ mvpolyIdealAlgHomDef_4 p) :
    P ∈ AuxNs2107 p := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  intro F hF
  have h1 : MvPolynomial.aeval (fun v => algebraMap aux_sym_1422.aux_sym_4014 ℂ (Q v)) F =
      algebraMap aux_sym_1422.aux_sym_4014 ℂ (MvPolynomial.eval Q F) := by
    rw [MvPolynomial.aeval_def]
    show _ = algebraMap aux_sym_1422.aux_sym_4014 ℂ (MvPolynomial.eval₂ (RingHom.id _) Q F)
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  rw [h1, hQ F hF, map_zero]

theorem of_ideal_complex_lem_3 {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ mvpolyIdealAlgHomDef_4 p)
    (w : Fin n ⊕ Fin k) : IsAlgebraic ℚ (P w) := by
  obtain ⟨Q, -, -, rfl⟩ := hP
  exact aux_sym_1647 (Q w)

theorem mvpoly_poly_of_ideal_lem {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) (hp : p.IsPrime) (v : Fin n ⊕ Fin k)
    (aux_sym_6589 : v ∈ aux_sym_1629 p) (w : Polynomial aux_sym_1422.aux_sym_4014) (hw : w ≠ 0) :
    Polynomial.aeval (MvPolynomial.X v : mvpolyDef_295 n k) w ∉ p := by
  have hv' : ∀ a : aux_sym_1422.aux_sym_4014, (MvPolynomial.X v - MvPolynomial.C a : mvpolyDef_295 n k) ∉ p := aux_sym_6589
  intro h_step_46369
  rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at h_step_46369
  rcases hp.mem_or_mem h_step_46369 with h | h
  · apply hp.ne_top
    refine p.eq_top_of_isUnit_mem h ?_
    rw [Polynomial.aeval_C]
    exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
  · obtain ⟨q, hq, h_step_3981⟩ := (hp.multiset_prod_mem_iff_exists_mem _).1 h
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
    exact hv' r (by simpa using h_step_3981)

def auxDef_3921 (aux_sym_6643 : Polynomial aux_sym_1422.aux_sym_4014) (aux_sym_4746 : Polynomial (Polynomial aux_sym_1422.aux_sym_4014)) :
    Polynomial (Polynomial aux_sym_1422.aux_sym_4014) :=
  Polynomial.C aux_sym_6643 - Polynomial.X * aux_sym_4746

theorem complex_le_of_ideal_lem (h_step_20556 : aux_sym_9258) (h_step_39879 : aux_sym_9505) (h5 : aux_sym_7683) {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) (hp : mvpolyIdealDef_13 p)
    (v : Fin n ⊕ Fin k) (aux_sym_6589 : v ∈ aux_sym_1629 p) (w : Fin n ⊕ Fin k) :
    ∃ (δ : ℕ) (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), E.Finite ∧
      ∀ P ∈ mvpolyIdealAlgHomDef_4 p, P ∉ E → aux_sym_8266.aux_decl_372 (P w) ≤ δ * aux_sym_8266.aux_decl_372 (P v) + C := by
  classical
  by_cases hw : (MvPolynomial.X w : mvpolyDef_295 n k) ∈ p
  · refine ⟨0, aux_sym_8266.aux_decl_372 (0 : ℂ), ∅, Set.finite_empty, fun P hP _ => ?_⟩
    have h0 : P w = 0 := by
      have := mem_of_ideal_complex_lem_2 p P hP _ hw
      simpa using this
    rw [h0]
    simp
  · obtain ⟨aux_sym_6643, aux_sym_4746, hw0, hG⟩ := h_step_20556 n k p hp v aux_sym_6589 (MvPolynomial.X w) hw
    let H : Polynomial (Polynomial ℂ) :=
      (auxDef_3921 aux_sym_6643 aux_sym_4746).map (Polynomial.mapRingHom (algebraMap aux_sym_1422.aux_sym_4014 ℂ))
    let δ := H.support.sup fun i => (H.coeff i).natDegree
    have halg : ∀ i j : ℕ, IsAlgebraic ℚ ((H.coeff i).coeff j) := by
      intro i j
      simp only [H, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      exact aux_sym_1647 _
    have aux_sym_8921 : ∀ i : ℕ, (H.coeff i).natDegree ≤ δ := by
      intro i
      by_cases hi : i ∈ H.support
      · exact Finset.le_sup (f := fun i => (H.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp
    obtain ⟨C, hC⟩ := h5 H δ halg aux_sym_8921
    have hF := mvpoly_poly_of_ideal_lem p hp.1 v aux_sym_6589 aux_sym_6643 hw0
    refine ⟨δ, C, {P | P ∈ AuxNs2107 p ∧ MvPolynomial.aeval P
      (Polynomial.aeval (MvPolynomial.X v : mvpolyDef_295 n k) aux_sym_6643) = 0}, (h_step_39879 n k p hp _ hF).1, ?_⟩
    intro P hP h_step_36498
    have hPG := mem_of_ideal_complex_lem_2 p P hP
    have hwv : Polynomial.aeval (P v) aux_sym_6643 ≠ 0 := by
      intro h0
      apply h_step_36498
      refine ⟨hPG, ?_⟩
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      exact h0
    have hrel := hPG _ hG
    rw [aux_sym_2662.AuxNs5951.MvpolyPolyNs16.mvpoly_poly_lem_66, MvPolynomial.aeval_X] at hrel
    have aux_sym_5102 : Polynomial.evalEval (P v) (P w) H = 0 := by
      simp only [H]
      rw [aux_sym_2662.AuxNs5951.MvpolyPolyNs16.poly_ring_hom_lem_2]
      simp only [auxDef_3921, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact hrel
    have aux_sym_8036 : H.map (Polynomial.evalRingHom (P v)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff 0) h0
      simp only [H, auxDef_3921, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.eval_map] at h1
      apply hwv
      rw [Polynomial.aeval_def]
      exact h1
    exact hC (P v) (P w) (of_ideal_complex_lem_3 p P hP v) aux_sym_5102 aux_sym_8036

theorem aux_lem_24423 (h_step_20556 : aux_sym_9258) (h_step_39879 : aux_sym_9505) (h5 : aux_sym_7683) : aux_sym_2662.AuxNs5951.aux_sym_9345 := by
  intro n k p hp v aux_sym_6589
  classical
  choose δ C E hE hb using fun w => complex_le_of_ideal_lem h_step_20556 h_step_39879 h5 p hp v aux_sym_6589 w
  have hS : 0 ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.sum_nonneg fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  refine ⟨∑ w, ((δ w : ℝ) + |C w|) + 1, ⋃ w, E w, by linarith, Set.finite_iUnion hE, ?_⟩
  intro P hP h_step_36498 w
  have h_step_5868 : P ∉ E w := fun h => h_step_36498 (Set.mem_iUnion.mpr ⟨w, h⟩)
  have h1 := hb w P hP h_step_5868
  have h0 : 0 ≤ aux_sym_8266.aux_decl_372 (P v) := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_7207 _ (of_ideal_complex_lem_3 p P hP v)
  have hle : (δ w : ℝ) + |C w| ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.single_le_sum (f := fun w => (δ w : ℝ) + |C w|)
      (fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (Finset.mem_univ w)
  have h_step_29593 := le_abs_self (C w)
  have e1 := mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ aux_sym_8266.aux_decl_372 (P v) + 1)
  have e2 := mul_nonneg (abs_nonneg (C w)) h0
  have aux_sym_7858 : (0 : ℝ) ≤ δ w := Nat.cast_nonneg _
  nlinarith

end

end aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

namespace aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

theorem aux_lem_15654 : aux_sym_2662.AuxNs5951.aux_sym_9345 := aux_lem_24423 aux_sym_2662.AuxNs5951.MvpolyPolyNs16.aux_lem_32293 aux_sym_2662.AuxNs5951.MvpolyPolyNs16.aux_lem_10429 aux_lem_30697

end aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

namespace aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

open Polynomial

noncomputable section

theorem aux_lem_29707 (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.symm

theorem complex_eq_zero_lem_56 : aux_sym_8266.aux_decl_372 (1 : ℂ) = 0 := by
  have h := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.eq_of_complex_lem_222 (1 : ℂ) 0 isAlgebraic_one
  simpa using h

theorem le_of_complex_lem_88 (u : ℂ) (j : ℕ) (hu : IsAlgebraic ℚ u) : aux_sym_8266.aux_decl_372 (u ^ j) ≤ j * aux_sym_8266.aux_decl_372 u := by
  have h := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.eq_of_complex_lem_222 u (j : ℤ) hu
  rw [zpow_natCast] at h
  rw [h]
  simp

theorem sum_prod_le_of_complex_lem (s : Multiset ℂ) (hs : ∀ z ∈ s, IsAlgebraic ℚ z) :
    aux_sym_8266.aux_decl_372 s.prod ≤ (s.map aux_sym_8266.aux_decl_372).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [complex_eq_zero_lem_56]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ z ∈ s, IsAlgebraic ℚ z := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have hp : IsAlgebraic ℚ s.prod := by
      rw [aux_lem_29707]
      exact multiset_prod_mem s fun z hz => (aux_lem_29707 z).1 (hs' z hz)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_3903 a s.prod ha hp
    linarith [ih hs']

theorem complex_le_lem_44 (a : ℕ) : aux_sym_8266.aux_decl_372 (a : ℂ) ≤ (a : ℝ) + 1 := by
  have h1 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.complex_eq_lem_684 (a : ℚ)
  have h2 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_1833 (a : ℤ) (a + 1) (by simp) (by omega)
  have e1 : (((a : ℚ)) : ℂ) = (a : ℂ) := Rat.cast_natCast a
  have e2 : ((a : ℤ) : ℚ) = (a : ℚ) := Int.cast_natCast a
  rw [e1] at h1
  rw [e2] at h2
  rw [h1]
  have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ))
  push_cast at h2 h3
  linarith

theorem poly_det_le_lem {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (D : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ m * D := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin m, D := Finset.sum_le_sum fun i _ => h _ _
    _ = m * D := by simp

theorem poly_le_lem_177 (f g : Polynomial (Polynomial ℂ)) (D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (Polynomial.resultant f g).natDegree ≤ (f.natDegree + g.natDegree) * D := by
  unfold Polynomial.resultant
  apply poly_det_le_lem
  intro i j
  simp only [Polynomial.sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j₁ =>
    simp only [Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

theorem poly_eval_of_complex_lem_2 (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a : ℂ) :
    (Polynomial.resultant Φ G).eval a =
      ((Φ.map (evalRingHom a)).roots.map fun y => evalEval a y G).prod := by
  have hm : (Φ.map (evalRingHom a)).natDegree = Φ.natDegree := hΦ.natDegree_map _
  have h1 : (evalRingHom a) (Polynomial.resultant Φ G Φ.natDegree G.natDegree) =
      Polynomial.resultant (Φ.map (evalRingHom a)) (G.map (evalRingHom a)) Φ.natDegree
        G.natDegree := (Polynomial.resultant_map_map Φ G Φ.natDegree G.natDegree _).symm
  rw [← coe_evalRingHom, h1]
  conv_lhs => rw [← hm]
  rw [Polynomial.resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hΦ.map _).leadingCoeff, one_pow, one_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro y _
  exact (eval_eq_lem_121 a y G).symm

theorem iff_of_poly_complex_lem (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a y : ℂ) :
    y ∈ (Φ.map (evalRingHom a)).roots ↔ evalEval a y Φ = 0 := by
  rw [Polynomial.mem_roots (hΦ.map _).ne_zero, Polynomial.IsRoot.def, eval_eq_lem_121]

theorem poly_eval_eq_zero_of_complex_lem (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (x y : ℂ)
    (h1 : evalEval x y Φ = 0) (h2 : evalEval x y G = 0) :
    (Polynomial.resultant Φ G).eval x = 0 := by
  rw [poly_eval_of_complex_lem_2 Φ G hΦ]
  apply Multiset.prod_eq_zero
  exact Multiset.mem_map.mpr ⟨y, (iff_of_poly_complex_lem Φ hΦ x y).mpr h1, h2⟩

theorem complex_eq_zero_of_poly_lem (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (h0 : Polynomial.resultant Φ G = 0) (a : ℂ) :
    ∃ y : ℂ, evalEval a y Φ = 0 ∧ evalEval a y G = 0 := by
  have h := poly_eval_of_complex_lem_2 Φ G hΦ a
  rw [h0, eval_zero] at h
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h.symm)
  exact ⟨y, (iff_of_poly_complex_lem Φ hΦ a y).mp hy, hy0⟩

theorem poly_ne_zero_of_complex_lem (N : ℕ) (hN : 2 ≤ N) (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ aux_sym_1422.complexDef_349 N x y) :
    Polynomial.resultant Φ (Polynomial.X - Polynomial.C Polynomial.X) ≠ 0 := by
  intro h0
  have aux_sym_3246 : ∀ a : ℂ, aux_sym_1422.complexDef_349 N a a := by
    intro a
    obtain ⟨y, h1, h2⟩ := complex_eq_zero_of_poly_lem Φ _ hΦ h0 a
    have hy : y = a := by
      simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X] at h2
      exact sub_eq_zero.mp h2
    rw [hy] at h1
    exact (hiff a a).mp h1
  have hfin := aux_sym_1422.C.aux_lem_17292 N hN
  have : {x : ℂ | aux_sym_1422.complexDef_349 N x x} = Set.univ := Set.eq_univ_of_forall aux_sym_3246
  rw [this] at hfin
  exact Set.infinite_univ hfin

end

end aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

namespace aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

open Polynomial

noncomputable section

theorem poly_log_le_of_complex_lem_2 (G : Polynomial (Polynomial ℂ)) (δ : ℕ)
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) (aux_sym_8921 : ∀ i, (G.coeff i).natDegree ≤ δ)
    (a y : ℂ) (ha : IsAlgebraic ℚ a) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (evalEval a y G) ∧
    aux_sym_8266.aux_decl_372 (evalEval a y G) ≤ Real.log ((G.natDegree : ℝ) + 1) +
      ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        aux_sym_8266.aux_decl_372 ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * (δ * aux_sym_8266.aux_decl_372 a + G.natDegree * aux_sym_8266.aux_decl_372 y) := by
  classical
  set n := G.natDegree with hn
  have h_step_32612 : ∀ l j : ℕ, IsAlgebraic ℚ ((G.coeff l).coeff j * a ^ j * y ^ l) := fun l j =>
    (aux_lem_29707 _).2 (mul_mem (mul_mem ((aux_lem_29707 _).1 (halg l j)) (pow_mem ((aux_lem_29707 _).1 ha) _))
      (pow_mem ((aux_lem_29707 _).1 hy) _))
  have h_step_51175 : ∀ l : ℕ, IsAlgebraic ℚ
      (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) := fun l =>
    (aux_lem_29707 _).2 (sum_mem fun j _ => (aux_lem_29707 _).1 (h_step_32612 l j))
  have heq : evalEval a y G = ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (δ + 1),
      (G.coeff l).coeff j * a ^ j * y ^ l := by
    rw [eval_eq_lem_121, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range' (Nat.lt_succ_of_le (aux_sym_8921 l)),
      Finset.sum_mul]
  have ha0 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_7207 a ha
  have hy0 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_7207 y hy
  refine ⟨heq ▸ (aux_lem_29707 _).2 (sum_mem fun l _ => (aux_lem_29707 _).1 (h_step_51175 l)), ?_⟩
  rw [heq]
  have h1 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.log_card_le_of_complex_lem (Finset.range (n + 1)) _ (fun l _ => h_step_51175 l)
  have h2 : ∀ l ∈ Finset.range (n + 1),
      aux_sym_8266.aux_decl_372 (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) ≤
        Real.log ((δ : ℝ) + 1) + ∑ j ∈ Finset.range (δ + 1),
          (aux_sym_8266.aux_decl_372 ((G.coeff l).coeff j) + (δ * aux_sym_8266.aux_decl_372 a + n * aux_sym_8266.aux_decl_372 y)) := by
    intro l hl
    have h3 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.log_card_le_of_complex_lem (Finset.range (δ + 1)) _ (fun j _ => h_step_32612 l j)
    rw [Finset.card_range] at h3
    push_cast at h3
    refine h3.trans (add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_))
    have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hj' : j ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e1 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_3903 ((G.coeff l).coeff j * a ^ j) (y ^ l)
      ((aux_lem_29707 _).2 (mul_mem ((aux_lem_29707 _).1 (halg l j)) (pow_mem ((aux_lem_29707 _).1 ha) j)))
      ((aux_lem_29707 _).2 (pow_mem ((aux_lem_29707 _).1 hy) l))
    have e2 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_3903 ((G.coeff l).coeff j) (a ^ j) (halg l j)
      ((aux_lem_29707 _).2 (pow_mem ((aux_lem_29707 _).1 ha) j))
    have aux_sym_7858 := le_of_complex_lem_88 a j ha
    have aux_sym_755 := le_of_complex_lem_88 y l hy
    have aux_sym_6595 : (j : ℝ) * aux_sym_8266.aux_decl_372 a ≤ δ * aux_sym_8266.aux_decl_372 a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj') ha0
    have aux_sym_8197 : (l : ℝ) * aux_sym_8266.aux_decl_372 y ≤ n * aux_sym_8266.aux_decl_372 y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl') hy0
    linarith
  rw [Finset.card_range] at h1
  push_cast at h1
  have h4 := Finset.sum_le_sum h2
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  push_cast at h4
  nlinarith [h1, h4]

end

end aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

namespace aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

open Polynomial

noncomputable section

theorem aux_le_lem_6137 (G : Polynomial (Polynomial ℂ))
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a z : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ z →
      IsAlgebraic ℚ (evalEval a z G) ∧ aux_sym_8266.aux_decl_372 (evalEval a z G) ≤ K * (1 + aux_sym_8266.aux_decl_372 a + aux_sym_8266.aux_decl_372 z) := by
  classical
  obtain ⟨δ, aux_sym_8921⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  have h_step_40807 : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      aux_sym_8266.aux_decl_372 ((G.coeff l).coeff j) :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ =>
      aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_7207 _ (halg l j)
  have aux_sym_1930 : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
  have aux_sym_6035 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have aux_sym_2961 : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) := Real.log_nonneg (by linarith)
  have aux_sym_7560 : 0 ≤ Real.log ((δ : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hP : (0 : ℝ) ≤ ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) := by positivity
  have hX : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        aux_sym_8266.aux_decl_372 ((G.coeff l).coeff j) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ (G.natDegree : ℝ) + 1) aux_sym_7560
    linarith
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        aux_sym_8266.aux_decl_372 ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * ((δ : ℝ) + G.natDegree),
    add_nonneg hX (mul_nonneg hP (by linarith)), ?_⟩
  intro a z ha hz
  obtain ⟨h1, h2⟩ := poly_log_le_of_complex_lem_2 G δ halg aux_sym_8921 a z ha hz
  refine ⟨h1, h2.trans ?_⟩
  have ha0 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_7207 a ha
  have h_step_18726 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_7207 z hz
  have s1 := le_mul_of_one_le_right hX (by linarith : (1 : ℝ) ≤ 1 + aux_sym_8266.aux_decl_372 a + aux_sym_8266.aux_decl_372 z)
  have s2 : (δ : ℝ) * aux_sym_8266.aux_decl_372 a + G.natDegree * aux_sym_8266.aux_decl_372 z ≤
      ((δ : ℝ) + G.natDegree) * (1 + aux_sym_8266.aux_decl_372 a + aux_sym_8266.aux_decl_372 z) := by
    linarith [mul_nonneg aux_sym_6035 h_step_18726, mul_nonneg aux_sym_1930 ha0]
  have aux_sym_7098 := mul_le_mul_of_nonneg_left s2 hP
  linarith [s1, aux_sym_7098]

theorem poly_complex_iff_of_log_lem (aux_sym_2246 : ℝ) (aux_sym_2752 : 0 < aux_sym_2246)
    (h_step_43708 : ∀ (N : ℕ) (x y : ℂ), aux_sym_1422.complexDef_349 N x y → IsAlgebraic ℚ x →
      aux_sym_8266.aux_decl_372 y ≤ aux_sym_2246 * (aux_sym_8266.aux_decl_372 x + Real.log (N : ℝ) + 1))
    (G : Polynomial (Polynomial ℂ)) (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Φ : Polynomial (Polynomial ℂ)), 1 ≤ N → Φ.Monic →
      Φ.natDegree ≤ N ^ 4 → (∀ i : ℕ, (Φ.coeff i).natDegree ≤ N ^ 4) →
      (∀ x y : ℂ, evalEval x y Φ = 0 ↔ aux_sym_1422.complexDef_349 N x y) → Polynomial.resultant Φ G ≠ 0 →
      ∀ x y : ℂ, aux_sym_1422.complexDef_349 N x y → evalEval x y G = 0 → aux_sym_8266.aux_decl_372 x ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨aux_sym_995, h_step_8071, h_step_8998⟩ := aux_sym_2662.AuxNs5951.aux_lem_27923
  obtain ⟨δ, aux_sym_8921⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  obtain ⟨K, hK0, h_step_33515⟩ := aux_le_lem_6137 G halg
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) := ⟨_, rfl⟩
  have h_step_34625 : 0 ≤ c0 := by rw [hc0]; positivity
  obtain ⟨aux_sym_2105, h_step_37854⟩ : ∃ aux_sym_2105 : ℝ, aux_sym_2105 = K * (2 + 3 * aux_sym_2246) + 1 := ⟨_, rfl⟩
  have h_step_17742 : 0 < aux_sym_2105 := by
    have := mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 2 + 3 * aux_sym_2246)
    linarith
  refine ⟨aux_sym_995 * aux_sym_2105 * (c0 + 1) ^ 5 + (c0 + 1), by positivity, ?_⟩
  intro N Φ hN hΦ h_step_26462 h_step_7858 hiff hR x y hxy hG
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aux_sym_8118 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = (Φ.natDegree + G.natDegree) * max (N ^ 4) δ := ⟨_, rfl⟩
  have h_step_51560 : (Polynomial.resultant Φ G).natDegree ≤ e := by
    rw [he]
    exact poly_le_lem_177 Φ G _ (fun i => (h_step_7858 i).trans (le_max_left _ _))
      (fun i => (aux_sym_8921 i).trans (le_max_right _ _))
  have hm : (Φ.natDegree : ℝ) ≤ (N : ℝ) ^ 4 := by exact_mod_cast h_step_26462
  have hE : (e : ℝ) ≤ c0 * ((N : ℝ) ^ 4) ^ 2 := by
    have hD : max (N ^ 4) δ ≤ N ^ 4 + δ := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hD' : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (N : ℝ) ^ 4 + δ := by exact_mod_cast hD
    have h1 : (e : ℝ) = ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ) := by
      rw [he]
      push_cast
      ring
    have aux_sym_1930 : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
    have aux_sym_6035 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
    have a1 : (Φ.natDegree : ℝ) + G.natDegree ≤ (1 + G.natDegree) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left aux_sym_8118 aux_sym_1930
      linarith
    have a2 : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (1 + δ) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left aux_sym_8118 aux_sym_6035
      linarith
    rw [h1, hc0]
    calc ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ)
        ≤ ((1 + G.natDegree) * (N : ℝ) ^ 4) * ((1 + δ) * (N : ℝ) ^ 4) :=
          mul_le_mul a1 a2 (Nat.cast_nonneg _) (by positivity)
      _ = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) * ((N : ℝ) ^ 4) ^ 2 := by ring
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (N : ℝ) ^ 4 *
      (K * (1 + ((e : ℝ) + 1) + aux_sym_2246 * (((e : ℝ) + 1) + N + 1))) := ⟨_, rfl⟩
  have aux_sym_989 : 0 ≤ K * (1 + ((e : ℝ) + 1) + aux_sym_2246 * (((e : ℝ) + 1) + N + 1)) := by
    apply mul_nonneg hK0
    have : 0 ≤ aux_sym_2246 * (((e : ℝ) + 1) + N + 1) := mul_nonneg aux_sym_2752.le (by positivity)
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (by positivity) aux_sym_989
  have aux_sym_1515 : ∀ a : ℕ, a ≤ e → IsAlgebraic ℚ ((Polynomial.resultant Φ G).eval (a : ℂ)) ∧
      aux_sym_8266.aux_decl_372 ((Polynomial.resultant Φ G).eval (a : ℂ)) ≤ B := by
    intro a hae
    have ha : IsAlgebraic ℚ (a : ℂ) := (aux_lem_29707 _).2 (natCast_mem _ a)
    have aux_sym_4153 : aux_sym_8266.aux_decl_372 (a : ℂ) ≤ (e : ℝ) + 1 := by
      have h1 := complex_le_lem_44 a
      have : (a : ℝ) ≤ e := by exact_mod_cast hae
      linarith
    have h_step_33088 : Real.log (N : ℝ) ≤ N := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
      linarith
    have aux_sym_5102 : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, aux_sym_1422.complexDef_349 N a z :=
      fun z hz => (hiff _ _).mp ((iff_of_poly_complex_lem Φ hΦ _ _).mp hz)
    have h_step_52669 : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ z :=
      fun z hz => aux_sym_1422.C.aux_lem_11378 N _ _ (aux_sym_5102 z hz) ha
    have hfac : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ (evalEval (a : ℂ) z G) ∧
        aux_sym_8266.aux_decl_372 (evalEval (a : ℂ) z G) ≤
          K * (1 + ((e : ℝ) + 1) + aux_sym_2246 * (((e : ℝ) + 1) + N + 1)) := by
      intro z hz
      obtain ⟨h1, h2⟩ := h_step_33515 _ _ ha (h_step_52669 z hz)
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hK0)⟩
      have hz' := h_step_43708 N _ _ (aux_sym_5102 z hz) ha
      have aux_sym_6691 : aux_sym_8266.aux_decl_372 z ≤ aux_sym_2246 * (((e : ℝ) + 1) + N + 1) :=
        hz'.trans (mul_le_mul_of_nonneg_left (by linarith) aux_sym_2752.le)
      linarith
    rw [poly_eval_of_complex_lem_2 Φ G hΦ]
    have h_step_4039 : ∀ w ∈ (Φ.map (evalRingHom (a : ℂ))).roots.map (fun z => evalEval (a : ℂ) z G),
        IsAlgebraic ℚ w := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).1
    refine ⟨(aux_lem_29707 _).2 (multiset_prod_mem _ fun w hw => (aux_lem_29707 w).1 (h_step_4039 w hw)), ?_⟩
    refine (sum_prod_le_of_complex_lem _ h_step_4039).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _
      (K * (1 + ((e : ℝ) + 1) + aux_sym_2246 * (((e : ℝ) + 1) + N + 1))) ?_).trans ?_
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).2
    · rw [Multiset.card_map, nsmul_eq_mul, hB]
      apply mul_le_mul_of_nonneg_right _ aux_sym_989
      have h1 := Polynomial.card_roots' (Φ.map (evalRingHom (a : ℂ)))
      rw [hΦ.natDegree_map] at h1
      have h2 : (Multiset.card (Φ.map (evalRingHom (a : ℂ))).roots : ℝ) ≤ Φ.natDegree := by
        exact_mod_cast h1
      linarith
  have h_step_36023 := h_step_8998 e (Polynomial.resultant Φ G) B h_step_51560 aux_sym_1515
  have hx0 : (Polynomial.resultant Φ G).eval x = 0 :=
    poly_eval_eq_zero_of_complex_lem Φ G hΦ x y ((hiff x y).mpr hxy) hG
  have hx := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.poly_log_le_of_complex_lem _ hR (fun i => (h_step_36023 i).1) x hx0
  obtain ⟨aux_sym_10091, hbc⟩ : ∃ aux_sym_10091 : ℝ, aux_sym_10091 = aux_sym_995 * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2)) :=
    ⟨_, rfl⟩
  have h_step_46413 : 0 ≤ Real.log ((e : ℝ) + 2) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith)
  have h_step_1230 : 0 ≤ aux_sym_10091 := by
    rw [hbc]
    exact mul_nonneg (mul_nonneg h_step_8071.le (by positivity)) (add_nonneg hB0 h_step_46413)
  have hsum : ∑ i ∈ Finset.range ((Polynomial.resultant Φ G).natDegree + 1),
      aux_sym_8266.aux_decl_372 ((Polynomial.resultant Φ G).coeff i) ≤ ((e : ℝ) + 1) * aux_sym_10091 := by
    refine (Finset.sum_le_card_nsmul _ _ aux_sym_10091 fun i _ => ?_).trans ?_
    · rw [hbc]; exact (h_step_36023 i).2
    · rw [Finset.card_range, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ h_step_1230
      have : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast h_step_51560
      push_cast
      linarith
  have h_step_40286 : Real.log ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by
    have h1 : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast h_step_51560
    rcases Nat.eq_zero_or_pos (Polynomial.resultant Φ G).natDegree with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Nat.cast_nonneg _
    · have := Real.log_le_sub_one_of_pos (by exact_mod_cast hpos :
        (0 : ℝ) < (Polynomial.resultant Φ G).natDegree)
      linarith
  have hxb : aux_sym_8266.aux_decl_372 x ≤ ((e : ℝ) + 1) * aux_sym_10091 + e := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 := ⟨_, rfl⟩
  have aux_sym_3777 : (1 : ℝ) ≤ ((N : ℝ) ^ 4) ^ 2 := one_le_pow₀ aux_sym_8118
  have h_step_7095 : ((N : ℝ) ^ 4) ^ 2 ≤ Q := by
    rw [hQ]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have h_step_2384 : 1 ≤ Q := aux_sym_3777.trans h_step_7095
  have aux_sym_4735 : (e : ℝ) + 1 ≤ Q := by
    rw [hQ]
    have : (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 = c0 * ((N : ℝ) ^ 4) ^ 2 + ((N : ℝ) ^ 4) ^ 2 := by ring
    linarith
  have h_step_54591 : (N : ℝ) ^ 4 ≤ Q := by
    have : (N : ℝ) ^ 4 ≤ ((N : ℝ) ^ 4) ^ 2 := le_self_pow₀ aux_sym_8118 (by norm_num)
    linarith
  have h_step_3798 : (N : ℝ) ≤ Q := by
    have : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    linarith
  have h_step_2166 : Q ≤ Q ^ 2 := le_self_pow₀ h_step_2384 (by norm_num)
  have h_step_50631 : B ≤ K * (2 + 3 * aux_sym_2246) * Q ^ 2 := by
    rw [hB]
    have aux_sym_7635 : 1 + ((e : ℝ) + 1) + aux_sym_2246 * (((e : ℝ) + 1) + N + 1) ≤ (2 + 3 * aux_sym_2246) * Q := by
      have : aux_sym_2246 * (((e : ℝ) + 1) + N + 1) ≤ aux_sym_2246 * (3 * Q) :=
        mul_le_mul_of_nonneg_left (by linarith) aux_sym_2752.le
      have : (2 + 3 * aux_sym_2246) * Q = 2 * Q + aux_sym_2246 * (3 * Q) := by ring
      linarith
    have aux_sym_4725 : K * (1 + ((e : ℝ) + 1) + aux_sym_2246 * (((e : ℝ) + 1) + N + 1)) ≤ K * ((2 + 3 * aux_sym_2246) * Q) :=
      mul_le_mul_of_nonneg_left aux_sym_7635 hK0
    calc (N : ℝ) ^ 4 * (K * (1 + ((e : ℝ) + 1) + aux_sym_2246 * (((e : ℝ) + 1) + N + 1)))
        ≤ Q * (K * ((2 + 3 * aux_sym_2246) * Q)) := mul_le_mul h_step_54591 aux_sym_4725 aux_sym_989 (by linarith)
      _ = K * (2 + 3 * aux_sym_2246) * Q ^ 2 := by ring
  have h_step_6634 : Real.log ((e : ℝ) + 2) ≤ Q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (e : ℝ) + 2)
    linarith
  have t1 : ((e : ℝ) + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) aux_sym_4735 2
  have t2 : B + Real.log ((e : ℝ) + 2) ≤ aux_sym_2105 * Q ^ 2 := by
    rw [h_step_37854]
    have : (K * (2 + 3 * aux_sym_2246) + 1) * Q ^ 2 = K * (2 + 3 * aux_sym_2246) * Q ^ 2 + Q ^ 2 := by ring
    linarith
  have h_step_52219 : aux_sym_10091 ≤ aux_sym_995 * (Q ^ 2 * (aux_sym_2105 * Q ^ 2)) := by
    rw [hbc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul t1 t2 (by positivity) (by positivity)) h_step_8071.le
  have hfin : ((e : ℝ) + 1) * aux_sym_10091 + e ≤ Q * (aux_sym_995 * (Q ^ 2 * (aux_sym_2105 * Q ^ 2))) + Q := by
    have := mul_le_mul aux_sym_4735 h_step_52219 h_step_1230 (by linarith)
    linarith
  have h_step_30660 : Q * (aux_sym_995 * (Q ^ 2 * (aux_sym_2105 * Q ^ 2))) = aux_sym_995 * aux_sym_2105 * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 := by
    rw [hQ]
    ring
  have h_step_51218 : Q ≤ (c0 + 1) * (N : ℝ) ^ 40 := by
    rw [hQ]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    calc ((N : ℝ) ^ 4) ^ 2 = (N : ℝ) ^ 8 := by ring
      _ ≤ (N : ℝ) ^ 40 := pow_le_pow_right₀ hN1 (by norm_num)
  rw [h_step_30660] at hfin
  have : (aux_sym_995 * aux_sym_2105 * (c0 + 1) ^ 5 + (c0 + 1)) * (N : ℝ) ^ 40 =
      aux_sym_995 * aux_sym_2105 * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 + (c0 + 1) * (N : ℝ) ^ 40 := by ring
  linarith

end

end aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

namespace aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

open Polynomial aux_sym_2662

noncomputable section

def aux_sym_3563 {n k : ℕ} (a b : Fin n ⊕ Fin k) : Polynomial (Polynomial aux_sym_1422.aux_sym_4014) →+* mvpolyDef_295 n k :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap aux_sym_1422.aux_sym_4014 (mvpolyDef_295 n k)) (MvPolynomial.X a)) (MvPolynomial.X b)

theorem mvpoly_aeval_eq_lem_55 {n k : ℕ} (a b : Fin n ⊕ Fin k) (P : Fin n ⊕ Fin k → ℂ)
    (Ψ : Polynomial (Polynomial aux_sym_1422.aux_sym_4014)) :
    MvPolynomial.aeval P (aux_sym_3563 a b Ψ) = evalEval (P a) (P b) (aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_1422.aux_sym_4014 Ψ) := by
  simp only [aux_sym_1422.C.polyRingHomAlgHomDef_4, Polynomial.coe_mapRingHom]
  rw [aux_sym_2662.AuxNs5951.MvpolyPolyNs16.poly_ring_hom_lem_2]
  have h := Polynomial.hom_eval₂ Ψ
    (Polynomial.eval₂RingHom (algebraMap aux_sym_1422.aux_sym_4014 (mvpolyDef_295 n k)) (MvPolynomial.X a))
    ((MvPolynomial.aeval P : mvpolyDef_295 n k →ₐ[aux_sym_1422.aux_sym_4014] ℂ) : mvpolyDef_295 n k →+* ℂ) (MvPolynomial.X b)
  simp only [RingHom.coe_coe] at h
  simp only [aux_sym_3563, Polynomial.coe_eval₂RingHom]
  rw [h, MvPolynomial.aeval_X]
  congr 1
  apply Polynomial.ringHom_ext
  · intro c
    simp
  · simp

theorem coeff_of_poly_lem_12 (G : Polynomial (Polynomial aux_sym_1422.aux_sym_4014)) (i j : ℕ) :
    IsAlgebraic ℚ (((aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_1422.aux_sym_4014 G).coeff i).coeff j) := by
  simp only [aux_sym_1422.C.polyRingHomAlgHomDef_4, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact aux_sym_1647 _

theorem alg_hom_complex_eq_of_ideal_lem_2 {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) (v : Fin n ⊕ Fin k) (aux_sym_6589 : v ∉ aux_sym_1629 p) :
    ∃ a : aux_sym_1422.aux_sym_4014, ∀ P ∈ mvpolyIdealAlgHomDef_4 p, P v = algebraMap aux_sym_1422.aux_sym_4014 ℂ a := by
  have hv' : ∃ a : aux_sym_1422.aux_sym_4014, (MvPolynomial.X v - MvPolynomial.C a : mvpolyDef_295 n k) ∈ p := by
    by_contra hc
    push_neg at hc
    exact aux_sym_6589 hc
  obtain ⟨a, ha⟩ := hv'
  refine ⟨a, fun P hP => ?_⟩
  have h := mem_of_ideal_complex_lem_2 p P hP _ ha
  simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
  exact sub_eq_zero.mp h

theorem poly_ne_zero_of_ideal_lem {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) (hp : mvpolyIdealDef_13 p)
    (a b : Fin n ⊕ Fin k) (ha : a ∈ aux_sym_1629 p) (hb : b ∈ aux_sym_1629 p) :
    ∃ G : Polynomial (Polynomial aux_sym_1422.aux_sym_4014), Irreducible G ∧ G.natDegree ≠ 0 ∧ aux_sym_3563 a b G ∈ p := by
  classical
  have hpr : p.IsPrime := hp.1
  have hI : (Ideal.comap (aux_sym_3563 a b) p).IsPrime := Ideal.comap_isPrime _ _
  have h_step_42629 : (MvPolynomial.X b : mvpolyDef_295 n k) ∉ p := by
    have hb' : ∀ c : aux_sym_1422.aux_sym_4014, (MvPolynomial.X b - MvPolynomial.C c : mvpolyDef_295 n k) ∉ p := hb
    simpa using hb' 0
  obtain ⟨aux_sym_6643, aux_sym_4746, hw0, hG⟩ := aux_sym_2662.AuxNs5951.MvpolyPolyNs16.aux_lem_32293 n k p hp a ha (MvPolynomial.X b) h_step_42629
  have aux_sym_398 : aux_sym_3563 a b (auxDef_3921 aux_sym_6643 aux_sym_4746) = Polynomial.aeval (MvPolynomial.X a : mvpolyDef_295 n k) aux_sym_6643 -
      MvPolynomial.X b * evalEval (MvPolynomial.X a) (MvPolynomial.X b)
        (aux_sym_4746.map (Polynomial.mapRingHom (algebraMap aux_sym_1422.aux_sym_4014 (mvpolyDef_295 n k)))) := by
    rw [aux_sym_2662.AuxNs5951.MvpolyPolyNs16.poly_ring_hom_lem_2]
    simp [aux_sym_3563, auxDef_3921, Polynomial.aeval_def]
  have hrel : auxDef_3921 aux_sym_6643 aux_sym_4746 ∈ Ideal.comap (aux_sym_3563 a b) p := by
    rw [Ideal.mem_comap, aux_sym_398]
    exact hG
  have aux_sym_8036 : auxDef_3921 aux_sym_6643 aux_sym_4746 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff 0) h0
    simp only [auxDef_3921, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.coeff_zero] at h1
    exact hw0 h1
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod aux_sym_8036
  have aux_sym_8200 : (UniqueFactorizationMonoid.factors (auxDef_3921 aux_sym_6643 aux_sym_4746)).prod ∈
      Ideal.comap (aux_sym_3563 a b) p := by
    have e : (UniqueFactorizationMonoid.factors (auxDef_3921 aux_sym_6643 aux_sym_4746)).prod =
        auxDef_3921 aux_sym_6643 aux_sym_4746 * ↑u⁻¹ := (Units.eq_mul_inv_iff_mul_eq u).mpr hu
    rw [e]
    exact Ideal.mul_mem_right _ _ hrel
  obtain ⟨q, hq, h_step_22709⟩ := (hI.multiset_prod_mem_iff_exists_mem _).1 aux_sym_8200
  have h_step_53421 := UniqueFactorizationMonoid.irreducible_of_factor q hq
  refine ⟨q, h_step_53421, ?_, h_step_22709⟩
  intro hd
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hC
    exact h_step_53421.ne_zero hC
  have hmem : aux_sym_3563 a b (Polynomial.C (q.coeff 0)) ∈ p := by
    rw [← hC]
    exact h_step_22709
  have : aux_sym_3563 a b (Polynomial.C (q.coeff 0)) = Polynomial.aeval (MvPolynomial.X a : mvpolyDef_295 n k) (q.coeff 0) := by
    simp [aux_sym_3563, Polynomial.aeval_def]
  rw [this] at hmem
  exact mvpoly_poly_of_ideal_lem p hpr a ha _ hc0 hmem

theorem poly_ne_zero_lem_4 (G Ψ : Polynomial (Polynomial aux_sym_1422.aux_sym_4014)) (hG : Irreducible G)
    (hd : G.natDegree ≠ 0) (hnd : ¬ G ∣ Ψ) :
    ∃ (u v : Polynomial (Polynomial aux_sym_1422.aux_sym_4014)) (w : Polynomial aux_sym_1422.aux_sym_4014), w ≠ 0 ∧
      G * u + Ψ * v = Polynomial.C w := by
  obtain ⟨u, v, -, -, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant G Ψ le_rfl le_rfl (Or.inl hd)
  refine ⟨u, v, _, ?_, huv⟩
  intro h0
  have hinj := IsFractionRing.injective (Polynomial aux_sym_1422.aux_sym_4014) (FractionRing (Polynomial aux_sym_1422.aux_sym_4014))
  have hprim := hG.isPrimitive hd
  have h_step_43365 : Irreducible (G.map (algebraMap (Polynomial aux_sym_1422.aux_sym_4014)
      (FractionRing (Polynomial aux_sym_1422.aux_sym_4014)))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial aux_sym_1422.aux_sym_4014))).1 hG
  have h_step_10654 : ¬ (G.map (algebraMap (Polynomial aux_sym_1422.aux_sym_4014) (FractionRing (Polynomial aux_sym_1422.aux_sym_4014)))) ∣
      (Ψ.map (algebraMap (Polynomial aux_sym_1422.aux_sym_4014) (FractionRing (Polynomial aux_sym_1422.aux_sym_4014)))) :=
    fun h => hnd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop := (h_step_43365.coprime_iff_not_dvd).2 h_step_10654
  have hres := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map, h0, map_zero] at hres
  exact hres rfl

end

end aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

namespace aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

open Polynomial aux_sym_2662

noncomputable section

theorem poly_ne_zero_of_ideal_complex_lem {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) (h_step_24381 : idealComplexDef_10 p) (i i' : Fin n)
    (hii : i ≠ i') (G : Polynomial (Polynomial aux_sym_1422.aux_sym_4014)) (hG : Irreducible G) (hd : G.natDegree ≠ 0)
    (h_step_15045 : aux_sym_3563 (Sum.inl i) (Sum.inl i') G ∈ p) (N : ℕ) (hN : 1 ≤ N)
    (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ aux_sym_1422.complexDef_349 N x y) :
    Polynomial.resultant Φ (aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_1422.aux_sym_4014 G) ≠ 0 := by
  intro h0
  obtain ⟨q, Ψ, hΨ⟩ := aux_sym_1422.C.aux_lem_12005 N hN
  obtain ⟨Q, hQ, h_step_22423⟩ := h_step_24381.2.1 i i' N hii
  have hj : ∃ j, evalEval (Q (Sum.inl i)) (Q (Sum.inl i')) (aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_1422.aux_sym_4014 (Ψ j)) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h_step_22423 ((hΨ _ _).2 hc)
  obtain ⟨j, hj⟩ := hj
  have hnd : ¬ G ∣ Ψ j := by
    rintro ⟨c, hc⟩
    apply hj
    rw [← mvpoly_aeval_eq_lem_55, hc, map_mul, map_mul, mem_of_ideal_complex_lem_2 p Q hQ _ h_step_15045, zero_mul]
  obtain ⟨u, v, w, hw, huv⟩ := poly_ne_zero_lem_4 G (Ψ j) hG hd hnd
  have aux_sym_3246 : ∀ a : ℂ, (w.map (algebraMap aux_sym_1422.aux_sym_4014 ℂ)).eval a = 0 := by
    intro a
    obtain ⟨y, h1, h2⟩ := complex_eq_zero_of_poly_lem Φ _ hΦ h0 a
    have hψ := (hΨ a y).mp ((hiff a y).mp h1) j
    have h3 : evalEval a y (aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_1422.aux_sym_4014 (G * u + Ψ j * v)) =
        evalEval a y (aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_1422.aux_sym_4014 (Polynomial.C w)) := by rw [huv]
    rw [map_add, map_mul, map_mul, evalEval_add, evalEval_mul, evalEval_mul, h2, hψ, zero_mul,
      zero_mul, add_zero] at h3
    have h4 : evalEval a y (aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_1422.aux_sym_4014 (Polynomial.C w)) =
        (w.map (algebraMap aux_sym_1422.aux_sym_4014 ℂ)).eval a := by
      simp [aux_sym_1422.C.polyRingHomAlgHomDef_4, Polynomial.evalEval_C]
    rw [← h4, ← h3]
  have hw0 : w.map (algebraMap aux_sym_1422.aux_sym_4014 ℂ) = 0 :=
    Polynomial.funext (fun a => by rw [aux_sym_3246 a, eval_zero])
  exact hw ((Polynomial.map_eq_zero_iff (algebraMap aux_sym_1422.aux_sym_4014 ℂ).injective).mp hw0)

theorem le_of_complex_lem_19 {N : ℕ} {x y : ℂ} (h : aux_sym_1422.complexDef_349 N x y) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h (aux_sym_1422.of_complex_lem_649 x y)
  · exact h0

theorem log_le_lem_868 (N : ℕ) (hN : 1 ≤ N) (h0 : ℝ) (aux_sym_8602 : 0 ≤ h0) :
    h0 + Real.log (N : ℝ) + 1 ≤ (h0 + 2) * (N : ℝ) ^ 40 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aux_sym_5417 : Real.log (N : ℝ) ≤ N := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
    linarith
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 40 := le_self_pow₀ hN1 (by norm_num)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 40 := one_le_pow₀ hN1
  have := le_mul_of_one_le_right aux_sym_8602 h1
  linarith

theorem le_of_ideal_lem_64 (h2 : AuxNs138) {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) (hp : mvpolyIdealDef_13 p) (h_step_24381 : idealComplexDef_10 p)
    (i i' : Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ mvpolyIdealAlgHomDef_4 p, ∀ N : ℕ, aux_sym_1422.AuxNs297 N (complexDef_34 P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ aux_sym_1629 p ∧
        aux_sym_8266.aux_decl_372 (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨aux_sym_2246, aux_sym_2752, h_step_43708⟩ := h2
  by_cases hii : i = i'
  · subst hii
    by_cases hi : Sum.inl i ∈ aux_sym_1629 p
    · have h_step_43943 : (Polynomial.X - Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)) =
          aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_1422.aux_sym_4014 (Polynomial.X - Polynomial.C Polynomial.X) := by
        simp [aux_sym_1422.C.polyRingHomAlgHomDef_4]
      obtain ⟨C, hC, h_step_2030⟩ := poly_complex_iff_of_log_lem aux_sym_2246 aux_sym_2752 h_step_43708
        (Polynomial.X - Polynomial.C Polynomial.X) (by rw [h_step_43943]; exact coeff_of_poly_lem_12 _)
      refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
      obtain ⟨aux_sym_3024, hN2⟩ := hrel
      have h_step_10870 := hN2 rfl
      obtain ⟨m, Φ, hm, h_step_16576, aux_sym_8921, h_step_36023, hiff⟩ :=
        aux_sym_2662.AuxNs5951.PolyMatrixNs17.aux_lem_31671 N (by omega)
      exact h_step_2030 N Φ (by omega) h_step_16576 (aux_sym_8921.trans hm) (fun j => (h_step_36023 j).trans hm) hiff
        (poly_ne_zero_of_complex_lem N h_step_10870 Φ h_step_16576 hiff) _ _ aux_sym_3024
        (by simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X, complexDef_34, sub_self])
    · obtain ⟨a, ha⟩ := alg_hom_complex_eq_of_ideal_lem_2 p _ hi
      refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
      exfalso
      obtain ⟨aux_sym_3024, hN2⟩ := hrel
      have hx : complexDef_34 P i = algebraMap aux_sym_1422.aux_sym_4014 ℂ a := ha P hP
      rw [hx] at aux_sym_3024
      have aux_sym_7610 : aux_sym_1422.complexDef_637 (algebraMap aux_sym_1422.aux_sym_4014 ℂ a) := (aux_sym_1422.J.aux_lem_4817 _).2 ⟨N, hN2 rfl, aux_sym_3024⟩
      obtain ⟨P', hP', aux_sym_8036⟩ := h_step_24381.1 i _ aux_sym_7610
      exact aux_sym_8036 (ha P' hP')
  · by_cases hi : Sum.inl i ∈ aux_sym_1629 p
    · by_cases hi' : Sum.inl i' ∈ aux_sym_1629 p
      · obtain ⟨G, hG, hd, h_step_15045⟩ := poly_ne_zero_of_ideal_lem p hp _ _ hi hi'
        obtain ⟨C, hC, h_step_2030⟩ := poly_complex_iff_of_log_lem aux_sym_2246 aux_sym_2752 h_step_43708 (aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_1422.aux_sym_4014 G) (coeff_of_poly_lem_12 G)
        refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨aux_sym_3024, -⟩ := hrel
        have hN := le_of_complex_lem_19 aux_sym_3024
        obtain ⟨m, Φ, hm, h_step_16576, aux_sym_8921, h_step_36023, hiff⟩ := aux_sym_2662.AuxNs5951.PolyMatrixNs17.aux_lem_31671 N hN
        have h_step_7652 : evalEval (P (Sum.inl i)) (P (Sum.inl i')) (aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_1422.aux_sym_4014 G) = 0 := by
          rw [← mvpoly_aeval_eq_lem_55]
          exact mem_of_ideal_complex_lem_2 p P hP _ h_step_15045
        exact h_step_2030 N Φ hN h_step_16576 (aux_sym_8921.trans hm) (fun j => (h_step_36023 j).trans hm) hiff
          (poly_ne_zero_of_ideal_complex_lem p h_step_24381 i i' hii G hG hd h_step_15045 N hN Φ h_step_16576 hiff) _ _ aux_sym_3024 h_step_7652
      · obtain ⟨a', ha'⟩ := alg_hom_complex_eq_of_ideal_lem_2 p _ hi'
        have h0 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_7207 _ (aux_sym_1647 a')
        refine ⟨aux_sym_2246 * (aux_sym_8266.aux_decl_372 (algebraMap aux_sym_1422.aux_sym_4014 ℂ a') + 2), mul_pos aux_sym_2752 (by linarith),
          fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨aux_sym_3024, -⟩ := hrel
        have hN := le_of_complex_lem_19 aux_sym_3024
        have hsym := aux_sym_1422.J.aux_lem_25185 N _ _ aux_sym_3024
        have hx : complexDef_34 P i' = algebraMap aux_sym_1422.aux_sym_4014 ℂ a' := ha' P hP
        rw [hx] at hsym
        have hb := h_step_43708 N _ _ hsym (aux_sym_1647 a')
        have hl := log_le_lem_868 N hN _ h0
        calc aux_sym_8266.aux_decl_372 (P (Sum.inl i)) ≤
            aux_sym_2246 * (aux_sym_8266.aux_decl_372 (algebraMap aux_sym_1422.aux_sym_4014 ℂ a') + Real.log (N : ℝ) + 1) := hb
          _ ≤ aux_sym_2246 * ((aux_sym_8266.aux_decl_372 (algebraMap aux_sym_1422.aux_sym_4014 ℂ a') + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl aux_sym_2752.le
          _ = aux_sym_2246 * (aux_sym_8266.aux_decl_372 (algebraMap aux_sym_1422.aux_sym_4014 ℂ a') + 2) * (N : ℝ) ^ 40 := by ring
    · obtain ⟨a, ha⟩ := alg_hom_complex_eq_of_ideal_lem_2 p _ hi
      by_cases hi' : Sum.inl i' ∈ aux_sym_1629 p
      · have h0 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_7207 _ (aux_sym_1647 a)
        refine ⟨aux_sym_2246 * (aux_sym_8266.aux_decl_372 (algebraMap aux_sym_1422.aux_sym_4014 ℂ a) + 2), mul_pos aux_sym_2752 (by linarith),
          fun P hP N hrel => ⟨i', Or.inr rfl, hi', ?_⟩⟩
        obtain ⟨aux_sym_3024, -⟩ := hrel
        have hN := le_of_complex_lem_19 aux_sym_3024
        have hx : complexDef_34 P i = algebraMap aux_sym_1422.aux_sym_4014 ℂ a := ha P hP
        rw [hx] at aux_sym_3024
        have hb := h_step_43708 N _ _ aux_sym_3024 (aux_sym_1647 a)
        have hl := log_le_lem_868 N hN _ h0
        calc aux_sym_8266.aux_decl_372 (P (Sum.inl i')) ≤
            aux_sym_2246 * (aux_sym_8266.aux_decl_372 (algebraMap aux_sym_1422.aux_sym_4014 ℂ a) + Real.log (N : ℝ) + 1) := hb
          _ ≤ aux_sym_2246 * ((aux_sym_8266.aux_decl_372 (algebraMap aux_sym_1422.aux_sym_4014 ℂ a) + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl aux_sym_2752.le
          _ = aux_sym_2246 * (aux_sym_8266.aux_decl_372 (algebraMap aux_sym_1422.aux_sym_4014 ℂ a) + 2) * (N : ℝ) ^ 40 := by ring
      · obtain ⟨a', ha'⟩ := alg_hom_complex_eq_of_ideal_lem_2 p _ hi'
        refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
        exfalso
        obtain ⟨aux_sym_3024, -⟩ := hrel
        obtain ⟨Q, hQ, h_step_22423⟩ := h_step_24381.2.1 i i' N hii
        apply h_step_22423
        have e1 : Q (Sum.inl i) = P (Sum.inl i) := (ha Q hQ).trans (ha P hP).symm
        have e2 : Q (Sum.inl i') = P (Sum.inl i') := (ha' Q hQ).trans (ha' P hP).symm
        rw [e1, e2]
        exact aux_sym_3024

theorem aux_lem_31656 (h2 : AuxNs138) : aux_sym_2662.AuxNs5951.aux_sym_5587 := by
  intro n k p hp h_step_24381
  classical
  choose C hC hb using fun ii : Fin n × Fin n => le_of_ideal_lem_64 h2 p hp h_step_24381 ii.1 ii.2
  have hS : 0 ≤ ∑ ii, C ii := Finset.sum_nonneg fun ii _ => (hC ii).le
  refine ⟨∑ ii, C ii + 1, by linarith, fun P hP i i' N hrel => ?_⟩
  obtain ⟨v, aux_sym_6589, h_step_47981, hh⟩ := hb (i, i') P hP N hrel
  refine ⟨v, aux_sym_6589, h_step_47981, hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  have := Finset.single_le_sum (f := C) (fun ii _ => (hC ii).le) (Finset.mem_univ (i, i'))
  linarith

end

end aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

namespace aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44

theorem aux_lem_12880 : aux_sym_2662.AuxNs5951.aux_sym_5587 := aux_lem_31656 aux_sym_2662.AuxNs5951.aux_lem_14760

end aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs44
