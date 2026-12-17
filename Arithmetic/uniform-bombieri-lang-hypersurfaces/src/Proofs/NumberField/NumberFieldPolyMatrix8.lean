import Mathlib
import Proofs.Polynomial.Poly
import Proofs.Polynomial.PolyFinrankSubmoduleEq
import Proofs.Polynomial.PolyFinrankSubmodule4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open Polynomial Height

namespace C.AuxNs1421

variable {L : Type} [Field L]

open Classical in
noncomputable def aux_decl_782 {κ : Type} (S : Finset κ) (c : S → L) : κ → L :=
  fun j => if h : j ∈ S then c ⟨j, h⟩ else 0

theorem eq_of_finset_lem_242 {κ : Type} [Fintype κ] (S : Finset κ) (c : S → L) (r : κ → L) :
    r ⬝ᵥ aux_decl_782 S c = (fun j : S => r j) ⬝ᵥ c := by
  classical
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [aux_decl_782, hj]),
    ← Finset.sum_attach S, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [aux_decl_782, j.2]

theorem eq_of_number_field_finset_lem_3 [NumberField L] {κ : Type} [Fintype κ] (S : Finset κ) (c : S → L) :
    logHeight (aux_decl_782 S c) = logHeight c := by
  classical
  have h : aux_decl_782 S c ∘ Equiv.sumCompl (fun j => j ∈ S) = Sum.elim c (0 : {j // ¬ j ∈ S} → L) := by
    funext x
    cases x with
    | inl j => simp [aux_decl_782, j.2]
    | inr j => simp [aux_decl_782, j.2]
  rw [← logHeight_comp_equiv (Equiv.sumCompl (fun j => j ∈ S)) (aux_decl_782 S c), h,
    logHeight_sumElim_zero_eq]

theorem le_of_number_field_lem_28 [NumberField L] {ι : Type} [Finite ι] (x : ι → L)
    (hx : ∀ i, x i = 0 ∨ x i = -1 ∨ x i = 1) : logHeight x ≤ 0 := by
  classical
  let y : Fin 3 → L := ![0, -1, 1]
  let g : ι → Fin 3 := fun i => if x i = 0 then 0 else if x i = -1 then 1 else 2
  have hxy : x = y ∘ g := by
    funext i
    simp only [Function.comp_apply, g, y]
    rcases hx i with h | h | h <;> split_ifs <;> simp_all
  rw [hxy]
  refine (logHeight_comp_le g y).trans (le_of_eq ?_)
  show logHeight (Matrix.vecCons 0 ![-1, 1]) = 0
  rw [logHeight_cons_zero, ← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one]

end C.AuxNs1421

theorem aux_sym_8862 {L : Type} [Field L] [NumberField L] {ι κ : Type} [Fintype κ]
    (R : ι → κ → L) (J : ℝ) (aux_sym_5952 : 0 ≤ J) (hR : ∀ i, logHeight (R i) ≤ J)
    (aux_sym_5181 : ∃ v : κ → L, v ≠ 0 ∧ ∀ i, R i ⬝ᵥ v = 0) :
    ∃ v : κ → L, v ≠ 0 ∧ (∀ i, R i ⬝ᵥ v = 0) ∧
      logHeight v ≤ (Fintype.card κ : ℝ) * J +
        (Module.finrank ℚ L : ℝ) * Real.log ((Fintype.card κ).factorial : ℝ) := by
  classical
  let supp : (κ → L) → Finset κ := fun w => Finset.univ.filter (fun j => w j ≠ 0)
  have hP : ∃ n, ∃ w : κ → L, w ≠ 0 ∧ (∀ i, R i ⬝ᵥ w = 0) ∧ (supp w).card = n := by
    obtain ⟨w, hw, hwk⟩ := aux_sym_5181
    exact ⟨_, w, hw, hwk, rfl⟩
  obtain ⟨v, aux_sym_6589, h_step_10227, hvs⟩ := Nat.find_spec hP
  have aux_sym_2099 : ∀ w : κ → L, w ≠ 0 → (∀ i, R i ⬝ᵥ w = 0) → (supp v).card ≤ (supp w).card := by
    intro w hw hwk
    rw [hvs]
    exact Nat.find_min' hP ⟨w, hw, hwk, rfl⟩
  set S := supp v with hS
  have h_step_50922 : ∀ j, j ∈ S ↔ v j ≠ 0 := fun j => by simp [hS, supp]
  obtain ⟨aux_sym_3336, hj0⟩ : ∃ aux_sym_3336, v aux_sym_3336 ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_6589 (funext h)
  have h_step_45700 : aux_sym_3336 ∈ S := (h_step_50922 aux_sym_3336).mpr hj0
  have h_step_39849 : ∀ w : κ → L, (∀ i, R i ⬝ᵥ w = 0) → (∀ j, j ∉ S → w j = 0) →
      w = (w aux_sym_3336 / v aux_sym_3336) • v := by
    intro w hwk h_step_53232
    by_contra aux_sym_8036
    have hu : w - (w aux_sym_3336 / v aux_sym_3336) • v ≠ 0 := sub_ne_zero.mpr aux_sym_8036
    have h_step_27189 : ∀ i, R i ⬝ᵥ (w - (w aux_sym_3336 / v aux_sym_3336) • v) = 0 := by
      intro i
      rw [dotProduct_sub, dotProduct_smul, hwk i, h_step_10227 i, smul_zero, sub_zero]
    have h1 := aux_sym_2099 _ hu h_step_27189
    have h2 : supp (w - (w aux_sym_3336 / v aux_sym_3336) • v) ⊆ S.erase aux_sym_3336 := by
      intro j hj
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hj
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro rfl
        apply hj
        rw [div_mul_cancel₀ _ hj0, sub_self]
      · by_contra h_step_47315
        apply hj
        have h_step_20349 : v j = 0 := by
          by_contra h'
          exact h_step_47315 ((h_step_50922 j).mpr h')
        rw [h_step_53232 j h_step_47315, h_step_20349, mul_zero, sub_zero]
    have h3 := Finset.card_le_card h2
    rw [Finset.card_erase_of_mem h_step_45700] at h3
    have h4 := Finset.card_pos.mpr ⟨aux_sym_3336, h_step_45700⟩
    omega
  let B : ι → (S → L) := fun i j => R i j
  let vS : S → L := fun j => v j
  have h_step_53146 : C.AuxNs1421.aux_decl_782 S vS = v := by
    funext j
    by_cases h : j ∈ S
    · simp [C.AuxNs1421.aux_decl_782, h, vS]
    · have h_step_20349 : v j = 0 := by
        by_contra h'
        exact h ((h_step_50922 j).mpr h')
      simp [C.AuxNs1421.aux_decl_782, h, h_step_20349]
  have h_step_25496 : ∀ i (u : S → L), R i ⬝ᵥ C.AuxNs1421.aux_decl_782 S u = B i ⬝ᵥ u :=
    fun i u => C.AuxNs1421.eq_of_finset_lem_242 S u (R i)
  let h_step_6759 : (S → L) → ((S → L) →ₗ[L] L) := fun c =>
    { toFun := fun u => u ⬝ᵥ c
      map_add' := fun u w => add_dotProduct u w c
      map_smul' := fun a u => by simp [smul_dotProduct] }
  obtain ⟨b, h_step_45919, h_step_47815, h_step_8315⟩ := exists_linearIndependent L (Set.range B)
  have h_step_11911 : b.Finite := h_step_8315.setFinite
  have : Fintype b := h_step_11911.fintype
  set t := Fintype.card b with ht
  let e := Fintype.equivFin b
  let A : Fin t → (S → L) := fun k => ((e.symm k : b) : S → L)
  have hA : LinearIndependent L A := h_step_8315.comp _ e.symm.injective
  have h_step_9657 : Set.range A = b := by
    ext u
    constructor
    · rintro ⟨k, rfl⟩
      exact (e.symm k).2
    · intro hu
      exact ⟨e ⟨u, hu⟩, by simp [A]⟩
  have h_step_26873 : Submodule.span L (Set.range A) = Submodule.span L (Set.range B) := by
    rw [h_step_9657, h_step_47815]
  have hAB : ∀ k, ∃ i, B i = A k := fun k => h_step_45919 (e.symm k).2
  have h_step_35412 : ∀ c : S → L, (∀ k, A k ⬝ᵥ c = 0) →
      ∀ u ∈ Submodule.span L (Set.range B), u ⬝ᵥ c = 0 := by
    intro c hc u hu
    rw [← h_step_26873] at hu
    have hle : Submodule.span L (Set.range A) ≤ LinearMap.ker (h_step_6759 c) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (LinearMap.mem_ker.mpr (hc k) : A k ∈ LinearMap.ker (h_step_6759 c))
    exact LinearMap.mem_ker.mp (hle hu)
  have h_step_31628 : Fintype.card S = S.card := Fintype.card_coe S
  have h_step_38687 : Module.finrank L (S → L) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card, h_step_31628]
  have hne_top : Submodule.span L (Set.range A) ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single ⟨aux_sym_3336, h_step_45700⟩ 1 : S → L) ∈ Submodule.span L (Set.range B) := by
      rw [← h_step_26873, htop]
      exact Submodule.mem_top
    have hz := h_step_35412 vS (fun k => ?_) _ hmem
    · rw [single_dotProduct, one_mul] at hz
      exact hj0 hz
    · obtain ⟨i, hi⟩ := hAB k
      rw [← hi, ← h_step_25496, h_step_53146, h_step_10227 i]
  have htS : t < S.card := by
    have h1 := Submodule.finrank_lt hne_top
    rw [finrank_span_eq_card hA, Fintype.card_fin, h_step_38687] at h1
    exact h1
  let φ : (S → L) →ₗ[L] (Fin t → L) := Matrix.mulVecLin (Matrix.of A)
  have hφ : ∀ u k, φ u k = A k ⬝ᵥ u := fun u k => rfl
  have h_step_9571 : LinearMap.ker φ ≤ Submodule.span L {vS} := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have h_step_1139 : ∀ k, A k ⬝ᵥ u = 0 := fun k => by rw [← hφ]; exact congrFun hu k
    have h_step_53770 : ∀ i, B i ⬝ᵥ u = 0 :=
      fun i => h_step_35412 u h_step_1139 (B i) (Submodule.subset_span ⟨i, rfl⟩)
    have hl := h_step_39849 (C.AuxNs1421.aux_decl_782 S u) (fun i => by rw [h_step_25496]; exact h_step_53770 i)
      (fun j hj => by simp [C.AuxNs1421.aux_decl_782, hj])
    rw [Submodule.mem_span_singleton]
    refine ⟨C.AuxNs1421.aux_decl_782 S u aux_sym_3336 / v aux_sym_3336, ?_⟩
    funext j
    have h1 := congrFun hl j.1
    rw [Pi.smul_apply, smul_eq_mul] at h1
    have hj : C.AuxNs1421.aux_decl_782 S u j.1 = u j := by simp [C.AuxNs1421.aux_decl_782, j.2]
    rw [hj] at h1
    rw [Pi.smul_apply, smul_eq_mul]
    exact h1.symm
  have h_step_36671 : vS ≠ 0 := by
    intro h
    apply hj0
    exact congrFun h ⟨aux_sym_3336, h_step_45700⟩
  have h_step_49971 : S.card ≤ t + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : Module.finrank L (LinearMap.range φ) ≤ t :=
      (Submodule.finrank_le _).trans (by simp)
    have h3 : Module.finrank L (LinearMap.ker φ) ≤ 1 :=
      (Submodule.finrank_mono h_step_9571).trans (finrank_span_singleton h_step_36671).le
    rw [h_step_38687] at h1
    omega
  have hst : S.card = t + 1 := by omega
  have h_step_13127 : Fintype.card S = t + 1 := by rw [h_step_31628, hst]
  let σ : Fin (t + 1) ≃ S := (Fintype.equivFinOfCardEq h_step_13127).symm
  let aux_sym_4952 : Fin (t + 1) × Equiv.Perm (Fin t) → L :=
    fun x => ∏ k, A k (σ (x.1.succAbove (x.2 k)))
  let aux_sym_8442 : S × (Fin (t + 1) × Equiv.Perm (Fin t)) → L := fun p =>
    if σ p.2.1 = p.1 then (-1 : L) ^ (p.2.1 : ℕ) * ((Equiv.Perm.sign p.2.2 : ℤ) : L) else 0
  let c : S → L := fun j => ∑ x, aux_sym_8442 (j, x) * aux_sym_4952 x
  let aux_sym_9930 : (S → L) → Matrix (Fin (t + 1)) (Fin (t + 1)) L := fun u =>
    Matrix.of fun k l => (Fin.cons u A : Fin (t + 1) → S → L) k (σ l)
  have aux_sym_6395 : ∀ u : S → L, u ⬝ᵥ c = (aux_sym_9930 u).det := by
    intro u
    rw [Matrix.det_succ_row_zero]
    simp only [dotProduct, c, Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    rw [Finset.sum_eq_single (σ l)]
    · simp [aux_sym_8442, aux_sym_4952, aux_sym_9930, Matrix.submatrix_apply, Units.smul_def]
      ring
    · intro j _ hj
      have aux_sym_8036 : ¬ σ l = j := fun h => hj h.symm
      simp [aux_sym_8442, aux_sym_8036]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h_step_30459 : ∀ k, A k ⬝ᵥ c = 0 := by
    intro k
    rw [aux_sym_6395]
    apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero k).symm
    funext l
    simp [aux_sym_9930]
  have hc : c ≠ 0 := by
    obtain ⟨u, hu⟩ : ∃ u : S → L, u ∉ Submodule.span L (Set.range A) := by
      by_contra h
      push Not at h
      exact hne_top (eq_top_iff.mpr (fun u _ => h u))
    have hli : LinearIndependent L (Fin.cons u A : Fin (t + 1) → S → L) :=
      linearIndependent_finCons.mpr ⟨hA, hu⟩
    let f := LinearEquiv.funCongrLeft L L σ
    have h_step_55727 : LinearIndependent L (fun k => aux_sym_9930 u k) := by
      have heq : (fun k => aux_sym_9930 u k) = f.toLinearMap ∘ Fin.cons u A := by
        funext k l
        rfl
      rw [heq]
      exact hli.map' f.toLinearMap f.ker
    have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp h_step_55727
    have hd : (aux_sym_9930 u).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    intro h0
    apply hd
    rw [← aux_sym_6395, h0, dotProduct_zero]
  refine ⟨C.AuxNs1421.aux_decl_782 S c, ?_, ?_, ?_⟩
  · intro h0
    apply hc
    funext j
    have := congrFun h0 j.1
    simpa [C.AuxNs1421.aux_decl_782, j.2] using this
  · intro i
    rw [h_step_25496]
    exact h_step_35412 c h_step_30459 (B i) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [C.AuxNs1421.eq_of_number_field_finset_lem_3]
    have h1 : logHeight c ≤ (totalWeight L : ℝ) *
        Real.log (Nat.card (Fin (t + 1) × Equiv.Perm (Fin t))) + logHeight aux_sym_8442 + logHeight aux_sym_4952 :=
      logHeight_linearMap_apply_le aux_sym_8442 aux_sym_4952
    have h2 : logHeight aux_sym_8442 ≤ 0 := by
      refine C.AuxNs1421.le_of_number_field_lem_28 aux_sym_8442 (fun p => ?_)
      simp only [aux_sym_8442]
      split_ifs
      · right
        rcases neg_one_pow_eq_or L (p.2.1 : ℕ) with h | h <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign p.2.2) with h' | h' <;> simp [h, h']
      · left
        rfl
    have h3 : logHeight aux_sym_4952 ≤ logHeight (fun f : Fin t → S => ∏ k, A k (f k)) := by
      have := logHeight_comp_le (fun x : Fin (t + 1) × Equiv.Perm (Fin t) =>
        fun k => σ (x.1.succAbove (x.2 k))) (fun f : Fin t → S => ∏ k, A k (f k))
      exact this
    rw [logHeight_fun_prod_eq (x := A) (ι := fun _ => S) (fun k => hA.ne_zero k)] at h3
    have h4 : ∀ k, logHeight (A k) ≤ J := by
      intro k
      obtain ⟨i, hi⟩ := hAB k
      rw [← hi]
      exact (logHeight_comp_le Subtype.val (R i)).trans (hR i)
    have h5 : ∑ k, logHeight (A k) ≤ t * J := by
      calc ∑ k, logHeight (A k) ≤ ∑ _k : Fin t, J := Finset.sum_le_sum (fun k _ => h4 k)
        _ = t * J := by simp
    have h_step_55572 : S.card ≤ Fintype.card κ := Finset.card_le_univ S
    have aux_sym_10106 : (Nat.card (Fin (t + 1) × Equiv.Perm (Fin t)) : ℝ) ≤
        ((Fintype.card κ).factorial : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_perm,
        Fintype.card_fin, ← Nat.factorial_succ]
      exact_mod_cast Nat.factorial_le (by omega)
    have h7 : (t : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : t ≤ Fintype.card κ)
    have hpos : (0 : ℝ) < Nat.card (Fin (t + 1) × Equiv.Perm (Fin t)) := by
      exact_mod_cast Nat.card_pos
    have h_step_21241 := Real.log_le_log hpos aux_sym_10106
    rw [NumberField.totalWeight_eq_finrank] at h1
    have h_step_256 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
    have hA1 := mul_le_mul_of_nonneg_left h_step_21241 h_step_256
    have hA2 := mul_le_mul_of_nonneg_right h7 aux_sym_5952
    linarith

namespace C.AuxNs1421

variable {L : Type} [Field L]

noncomputable def aux_decl_80 (k aux_sym_1749 : ℕ) (c : Fin (k + 1) × Fin (aux_sym_1749 + 1) → L) : L[X][X] :=
  ∑ aux_sym_9412, monomial (aux_sym_9412.2 : ℕ) (monomial (aux_sym_9412.1 : ℕ) (c aux_sym_9412))

theorem aux_mem_lem_391 (k aux_sym_1749 : ℕ) (c : Fin (k + 1) × Fin (aux_sym_1749 + 1) → L) : aux_decl_80 k aux_sym_1749 c ∈ box k aux_sym_1749 := by
  rw [← AuxNs604.C.iff_of_poly_lem_24]
  refine Submodule.sum_mem _ (fun aux_sym_9412 _ => ?_)
  rw [AuxNs604.C.iff_of_poly_lem_24]
  exact AuxNs604.C.poly_mem_lem_12 (Nat.lt_succ_iff.mp aux_sym_9412.1.2) (Nat.lt_succ_iff.mp aux_sym_9412.2.2) _

theorem sum_eq_lem_71 (k aux_sym_1749 : ℕ) (c : Fin (k + 1) × Fin (aux_sym_1749 + 1) → L) (x y : L) :
    evalEval x y (aux_decl_80 k aux_sym_1749 c) = ∑ aux_sym_9412, c aux_sym_9412 * (x ^ (aux_sym_9412.1 : ℕ) * y ^ (aux_sym_9412.2 : ℕ)) := by
  unfold aux_decl_80
  rw [evalEval_finsetSum]
  refine Finset.sum_congr rfl (fun aux_sym_9412 _ => ?_)
  simp [evalEval, eval_monomial]
  ring

theorem coeff_eq_lem_54 (k aux_sym_1749 : ℕ) (c : Fin (k + 1) × Fin (aux_sym_1749 + 1) → L) (i0 : Fin (k + 1))
    (aux_sym_3336 : Fin (aux_sym_1749 + 1)) : ((aux_decl_80 k aux_sym_1749 c).coeff aux_sym_3336).coeff i0 = c (i0, aux_sym_3336) := by
  simp only [aux_decl_80, finsetSum_coeff]
  rw [Finset.sum_eq_single (i0, aux_sym_3336)]
  · simp
  · rintro ⟨i, j⟩ _ hij
    by_cases hj : (j : ℕ) = aux_sym_3336
    · have hi : (i : ℕ) ≠ i0 := fun hi => hij (Prod.ext (Fin.ext hi) (Fin.ext hj))
      simp [coeff_monomial, hj, hi]
    · simp [coeff_monomial, hj]
  · simp

theorem aux_eq_zero_lem_105 {k aux_sym_1749 : ℕ} {c : Fin (k + 1) × Fin (aux_sym_1749 + 1) → L}
    (h : aux_decl_80 k aux_sym_1749 c = 0) : c = 0 := by
  funext aux_sym_9412
  rw [← coeff_eq_lem_54 k aux_sym_1749 c aux_sym_9412.1 aux_sym_9412.2, h]
  simp

theorem aux_eq_lem_8911 (k aux_sym_1749 : ℕ) (f g : Fin (k + 1) × Fin (aux_sym_1749 + 1) → L) :
    aux_decl_80 k aux_sym_1749 (fun aux_sym_9412 => f aux_sym_9412 + g aux_sym_9412) = aux_decl_80 k aux_sym_1749 f + aux_decl_80 k aux_sym_1749 g := by
  simp only [aux_decl_80, map_add, Finset.sum_add_distrib]

theorem aux_eq_lem_2409 (k aux_sym_1749 : ℕ) (a : L) (f : Fin (k + 1) × Fin (aux_sym_1749 + 1) → L) :
    aux_decl_80 k aux_sym_1749 (fun aux_sym_9412 => a • f aux_sym_9412) = a • aux_decl_80 k aux_sym_1749 f := by
  simp only [aux_decl_80, Finset.smul_sum, smul_monomial]

noncomputable def polyLinearMapRingHomDef (k aux_sym_1749 n : ℕ) : (Fin 2 × (Fin (k + 1) × Fin (aux_sym_1749 + 1)) → L) →ₗ[L] L[X][X] where
  toFun c := aux_decl_80 k aux_sym_1749 (fun aux_sym_9412 => c (1, aux_sym_9412)) * (X : L[X][X]) ^ n - aux_decl_80 k aux_sym_1749 (fun aux_sym_9412 => c (0, aux_sym_9412))
  map_add' c d := by
    simp only [Pi.add_apply, aux_eq_lem_8911]
    ring
  map_smul' a c := by
    simp only [Pi.smul_apply, aux_eq_lem_2409, RingHom.id_apply]
    rw [smul_sub, smul_mul_assoc]

theorem poly_eq_lem_133 (k aux_sym_1749 n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (aux_sym_1749 + 1)) → L) :
    polyLinearMapRingHomDef k aux_sym_1749 n c = aux_decl_80 k aux_sym_1749 (fun aux_sym_9412 => c (1, aux_sym_9412)) * (X : L[X][X]) ^ n -
      aux_decl_80 k aux_sym_1749 (fun aux_sym_9412 => c (0, aux_sym_9412)) := rfl

theorem poly_mem_lem_15 (n : ℕ) : (X : L[X][X]) ^ n ∈ box 0 n := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap ((X : L[X][X]) ^ n)).natDegree ≤ 0
    rw [map_pow, Bivariate.swap_Y, ← C_pow, natDegree_C]
  · show ((X : L[X][X]) ^ n).natDegree ≤ n
    rw [natDegree_X_pow]

theorem aux_mem_lem_1721 (k aux_sym_1749 n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (aux_sym_1749 + 1)) → L) :
    polyLinearMapRingHomDef k aux_sym_1749 n c ∈ box k (n + aux_sym_1749) := by
  rw [poly_eq_lem_133, ← AuxNs604.C.iff_of_poly_lem_24]
  refine Submodule.sub_mem _ ?_ ?_
  · have := AuxNs604.C.aux_mem_lem_1640 (aux_mem_lem_391 k aux_sym_1749 (fun aux_sym_9412 => c (1, aux_sym_9412))) (poly_mem_lem_15 (L := L) n)
    exact AuxNs604.C.aux_lem_19508 (by omega) (by omega) this
  · exact AuxNs604.C.aux_lem_19508 le_rfl (by omega) (aux_mem_lem_391 k aux_sym_1749 _)

def auxDef_11448 (x y : L) (k aux_sym_1749 n : ℕ) : Fin 2 × (Fin (k + 1) × Fin (aux_sym_1749 + 1)) → L := fun p =>
  if p.1 = 0 then -(x ^ (p.2.1 : ℕ) * y ^ (p.2.2 : ℕ)) else x ^ (p.2.1 : ℕ) * y ^ (p.2.2 : ℕ) * y ^ n

theorem aux_eq_lem_3733 (x y : L) (k aux_sym_1749 n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (aux_sym_1749 + 1)) → L) :
    auxDef_11448 x y k aux_sym_1749 n ⬝ᵥ c = evalEval x y (polyLinearMapRingHomDef k aux_sym_1749 n c) := by
  rw [poly_eq_lem_133, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X, sum_eq_lem_71, sum_eq_lem_71]
  unfold dotProduct
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_mul, sub_eq_neg_add,
    ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl (fun aux_sym_9412 _ => ?_) <;> simp [auxDef_11448] <;> ring

theorem prod_lt_lem_11 (x : L) (p i : ℕ) (hi : i ≤ p) :
    ∏ a : Fin p, (if (a : ℕ) < i then x else 1) = x ^ i := by
  rw [Fin.prod_univ_eq_prod_range (fun a => if a < i then x else 1) p, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have : (Finset.range p).filter (fun a => a < i) = Finset.range i := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem aux_le_lem_8472 [NumberField L] (x y : L) (p q : ℕ) :
    logHeight (fun aux_sym_9412 : Fin (p + 1) × Fin (q + 1) => x ^ (aux_sym_9412.1 : ℕ) * y ^ (aux_sym_9412.2 : ℕ)) ≤
      p * logHeight₁ x + q * logHeight₁ y := by
  classical
  let W : Fin p ⊕ Fin q → Fin 2 → L := fun a => Sum.elim (fun _ => ![x, 1]) (fun _ => ![y, 1]) a
  let g : Fin (p + 1) × Fin (q + 1) → (Fin p ⊕ Fin q → Fin 2) := fun aux_sym_9412 a =>
    Sum.elim (fun a : Fin p => if (a : ℕ) < aux_sym_9412.1 then (0 : Fin 2) else 1)
      (fun b : Fin q => if (b : ℕ) < aux_sym_9412.2 then (0 : Fin 2) else 1) a
  have hW : ∀ a, W a ≠ 0 := by
    intro a h
    have := congrFun h 1
    cases a <;> simp [W] at this
  have hcomp : (fun aux_sym_9412 : Fin (p + 1) × Fin (q + 1) => x ^ (aux_sym_9412.1 : ℕ) * y ^ (aux_sym_9412.2 : ℕ)) =
      (fun I : Fin p ⊕ Fin q → Fin 2 => ∏ a, W a (I a)) ∘ g := by
    funext aux_sym_9412
    simp only [Function.comp_apply, Fintype.prod_sum_type, W, g, Sum.elim_inl, Sum.elim_inr]
    rw [← prod_lt_lem_11 x p aux_sym_9412.1 (Nat.lt_succ_iff.mp aux_sym_9412.1.2),
      ← prod_lt_lem_11 y q aux_sym_9412.2 (Nat.lt_succ_iff.mp aux_sym_9412.2.2)]
    congr 1 <;> refine Finset.prod_congr rfl (fun a _ => ?_) <;> split_ifs <;> simp
  rw [hcomp]
  refine (logHeight_comp_le g _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq (x := W) (ι := fun _ => Fin 2) hW, Fintype.sum_sum_type]
  simp [W, ← logHeight₁_eq_logHeight]

theorem le_of_number_field_lem_60 [NumberField L] (x y : L) (k aux_sym_1749 n : ℕ) :
    logHeight (auxDef_11448 x y k aux_sym_1749 n) ≤ k * logHeight₁ x + ((n + aux_sym_1749 : ℕ) : ℝ) * logHeight₁ y := by
  classical
  let g : Fin 2 × (Fin (k + 1) × Fin (aux_sym_1749 + 1)) → Fin (k + 1) × Fin (n + aux_sym_1749 + 1) := fun p =>
    (p.2.1, if p.1 = 0 then ⟨p.2.2, by have := p.2.2.isLt; omega⟩
      else ⟨p.2.2 + n, by have := p.2.2.isLt; omega⟩)
  let sg : Fin 2 × (Fin (k + 1) × Fin (aux_sym_1749 + 1)) → L := fun p => if p.1 = 0 then -1 else 1
  have heq : auxDef_11448 x y k aux_sym_1749 n =
      sg * ((fun aux_sym_9412 : Fin (k + 1) × Fin (n + aux_sym_1749 + 1) => x ^ (aux_sym_9412.1 : ℕ) * y ^ (aux_sym_9412.2 : ℕ)) ∘ g) := by
    funext p
    by_cases h : p.1 = 0
    · simp [auxDef_11448, sg, g, h]
    · simp [auxDef_11448, sg, g, h, pow_add, mul_assoc]
  rw [heq]
  refine (logHeight_mul_le _ _).trans ?_
  have h1 : logHeight sg ≤ 0 := le_of_number_field_lem_28 sg (fun p => by
    by_cases h : p.1 = 0 <;> simp [sg, h])
  have h2 := (logHeight_comp_le g _).trans (aux_le_lem_8472 x y k (n + aux_sym_1749))
  linarith

theorem log_le_lem_604 (N : ℕ) : Real.log (N.factorial : ℝ) ≤ (N : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log (N : ℝ) ≤ N := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  nlinarith

end C.AuxNs1421

theorem aux_sym_11020 {L : Type} [Field L] [NumberField L] {m M : ℕ} {U : ℝ} {aux_sym_1797 : L[X][X]}
    (h_step_10452 : AuxNs699 m aux_sym_1797) (hU : (Module.finrank ℚ L : ℝ) ≤ U)
    (aux_sym_4529 : Finset (L × L)) (aux_sym_5944 : ∀ z ∈ aux_sym_4529, z ∈ auxDef_3113 aux_sym_1797)
    (hh : ∀ z ∈ aux_sym_4529, logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U)
    (hcard : 3 * m ^ 3 * M < aux_sym_4529.card) :
    ∃ aux_sym_2678 : Finset (L × L), aux_sym_2678.card ≤ 3 * m ^ 3 * M ∧ ∀ z ∈ auxDef_3113 aux_sym_1797, z ∉ aux_sym_2678 →
      (polyDef_208 aux_sym_1797 : ℝ) * ((M : ℝ) - 1) * logHeight₁ z.2 ≤
        (aux_decl_550 aux_sym_1797 : ℝ) * M * logHeight₁ z.1 + 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
  classical
  obtain ⟨hirr, aux_sym_4153, ham, hb1, aux_sym_4348⟩ := h_step_10452
  have h_step_6566 : AuxNs699 m aux_sym_1797 := ⟨hirr, aux_sym_4153, ham, hb1, aux_sym_4348⟩
  have h_step_28247 : aux_sym_1797 ≠ 0 := hirr.ne_zero
  have aux_sym_1930 : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_step_23455 : 0 < U := lt_of_lt_of_le aux_sym_1930 hU
  by_cases hM : M ≤ 1
  · refine ⟨∅, by simp, fun z _ _ => ?_⟩
    have hx := zero_le_logHeight₁ z.1
    have hy := zero_le_logHeight₁ z.2
    have hMr : (M : ℝ) ≤ 1 := by exact_mod_cast hM
    have hb : (0 : ℝ) ≤ polyDef_208 aux_sym_1797 := Nat.cast_nonneg _
    have h2 : 0 ≤ (aux_decl_550 aux_sym_1797 : ℝ) * M * logHeight₁ z.1 := by positivity
    have h3 : (0 : ℝ) ≤ 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by positivity
    nlinarith [mul_nonneg hb hy]
  have hM2 : 2 ≤ M := by omega
  obtain ⟨a, ha⟩ : ∃ a, aux_decl_550 aux_sym_1797 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, polyDef_208 aux_sym_1797 = b := ⟨_, rfl⟩
  rw [ha] at aux_sym_4153 ham
  rw [hb] at hb1 aux_sym_4348
  obtain ⟨aux_sym_1749, rfl⟩ : ∃ aux_sym_1749, b = aux_sym_1749 + 1 := ⟨b - 1, by omega⟩
  rw [ha, hb]
  obtain ⟨k, hk⟩ : ∃ k, k = a * M := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (aux_sym_1749 + 1) * M := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans aux_sym_4153 ham
  have aux_sym_9143 : k ≤ m * M := by rw [hk]; exact Nat.mul_le_mul_right M ham
  have hnm : n ≤ m * M := by rw [hn]; exact Nat.mul_le_mul_right M aux_sym_4348
  have hak : a ≤ k := by rw [hk]; exact Nat.le_mul_of_pos_right a (by omega)
  have aux_sym_9715 : aux_sym_1749 + 1 ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hmM : m ≤ m * M := Nat.le_mul_of_pos_right m (by omega)
  let aux_sym_6886 := C.AuxNs1421.polyLinearMapRingHomDef (L := L) k aux_sym_1749 n
  have h_step_17180 : ∀ c, aux_sym_1797 ∣ aux_sym_6886 c → ∀ z ∈ auxDef_3113 aux_sym_1797, evalEval z.1 z.2 (aux_sym_6886 c) = 0 := by
    intro c hd z hz
    obtain ⟨r, hr⟩ := hd
    rw [hr, evalEval_mul, show evalEval z.1 z.2 aux_sym_1797 = 0 from hz, zero_mul]
  have hW : (k + 1) * (n + aux_sym_1749 + 1) - (k + 1 - aux_decl_550 aux_sym_1797) * (n + aux_sym_1749 + 1 - polyDef_208 aux_sym_1797) <
      Module.finrank L (Fin 2 × (Fin (k + 1) × Fin (aux_sym_1749 + 1)) → L) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ha, hb]
    have e1 : n + aux_sym_1749 + 1 - (aux_sym_1749 + 1) = n := by omega
    rw [e1]
    obtain ⟨d, hd⟩ : ∃ d, k + 1 = d + a := ⟨k + 1 - a, by omega⟩
    rw [hd, Nat.add_sub_cancel]
    have e2 : (d + a) * (n + aux_sym_1749 + 1) = d * n + (a * n + (d + a) * (aux_sym_1749 + 1)) := by ring
    rw [e2, Nat.add_sub_cancel_left]
    have aux_sym_7858 : a * n = k * (aux_sym_1749 + 1) := by rw [hn, hk]; ring
    have aux_sym_755 : (d + a) * (aux_sym_1749 + 1) = k * (aux_sym_1749 + 1) + (aux_sym_1749 + 1) := by rw [← hd]; ring
    rw [aux_sym_7858, aux_sym_755]
    generalize k * (aux_sym_1749 + 1) = P
    omega
  obtain ⟨c0, hc0, h_step_201⟩ := AuxNs335 h_step_28247 (p := k) (q := n + aux_sym_1749) (by rw [ha]; exact hak)
    (by rw [hb]; omega) aux_sym_6886 (C.AuxNs1421.aux_mem_lem_1721 k aux_sym_1749 n) hW
  let R : aux_sym_4529 → (Fin 2 × (Fin (k + 1) × Fin (aux_sym_1749 + 1)) → L) :=
    fun z => C.AuxNs1421.auxDef_11448 z.1.1 z.1.2 k aux_sym_1749 n
  let J : ℝ := 2 * U * ((k : ℝ) + ((n + aux_sym_1749 : ℕ) : ℝ))
  have h_step_5234 : J = 2 * U * ((k : ℝ) + ((n + aux_sym_1749 : ℕ) : ℝ)) := rfl
  have aux_sym_5952 : 0 ≤ J := by positivity
  have hR : ∀ z, logHeight (R z) ≤ J := by
    intro z
    obtain ⟨h1, h2⟩ := hh z.1 z.2
    have h0 := C.AuxNs1421.le_of_number_field_lem_60 z.1.1 z.1.2 k aux_sym_1749 n
    have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h_step_8984 : (0 : ℝ) ≤ ((n + aux_sym_1749 : ℕ) : ℝ) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left h1 aux_sym_6142
    have e2 := mul_le_mul_of_nonneg_left h2 h_step_8984
    show logHeight (C.AuxNs1421.auxDef_11448 z.1.1 z.1.2 k aux_sym_1749 n) ≤ 2 * U * ((k : ℝ) + ((n + aux_sym_1749 : ℕ) : ℝ))
    nlinarith
  obtain ⟨c, hc, h_step_54076, hch⟩ := aux_sym_8862 R J aux_sym_5952 hR ⟨c0, hc0, fun z => by
    show C.AuxNs1421.auxDef_11448 z.1.1 z.1.2 k aux_sym_1749 n ⬝ᵥ c0 = 0
    rw [C.AuxNs1421.aux_eq_lem_3733]
    exact h_step_17180 c0 h_step_201 z.1 (aux_sym_5944 z.1 z.2)⟩
  have h_step_40890 : m ^ 2 * (k + (n + aux_sym_1749)) ≤ 3 * m ^ 3 * M := by
    have h1 : k + (n + aux_sym_1749) ≤ 3 * (m * M) := by linarith
    calc m ^ 2 * (k + (n + aux_sym_1749)) ≤ m ^ 2 * (3 * (m * M)) := Nat.mul_le_mul_left _ h1
      _ = 3 * m ^ 3 * M := by ring
  have hdvd : aux_sym_1797 ∣ aux_sym_6886 c := by
    by_contra hnd
    have h1 := aux_sym_2246 h_step_6566 (C.AuxNs1421.aux_mem_lem_1721 k aux_sym_1749 n c) hnd aux_sym_4529 (fun z hz => ⟨aux_sym_5944 z hz, by
      show evalEval z.1 z.2 (aux_sym_6886 c) = 0
      rw [← C.AuxNs1421.aux_eq_lem_3733]
      exact h_step_54076 ⟨z, hz⟩⟩)
    exact absurd (h1.trans h_step_40890) (not_le.mpr hcard)
  have h_step_41736 : ∀ G ∈ box k aux_sym_1749, aux_sym_1797 ∣ G → G = 0 := by
    intro G hG hd
    by_contra h_step_41509
    obtain ⟨r, rfl⟩ := hd
    have hr : r ≠ 0 := right_ne_zero_of_mul h_step_41509
    have h1 := hG.2
    rw [AuxNs604.C.eq_of_poly_lem_174 h_step_28247 hr, hb] at h1
    omega
  set aux_sym_918 := C.AuxNs1421.aux_decl_80 k aux_sym_1749 (fun aux_sym_9412 => c (1, aux_sym_9412)) with h_step_42290
  set P0 := C.AuxNs1421.aux_decl_80 k aux_sym_1749 (fun aux_sym_9412 => c (0, aux_sym_9412)) with h_step_42837
  have h_step_41289 : aux_sym_6886 c = aux_sym_918 * (X : L[X][X]) ^ n - P0 := C.AuxNs1421.poly_eq_lem_133 k aux_sym_1749 n c
  have hP1 : aux_sym_918 ≠ 0 := by
    intro h0
    have aux_sym_6653 : aux_sym_1797 ∣ P0 := by
      have h1 : aux_sym_6886 c = -P0 := by rw [h_step_41289, h0, zero_mul, zero_sub]
      rw [h1] at hdvd
      exact dvd_neg.mp hdvd
    have h_step_18726 := C.AuxNs1421.aux_eq_zero_lem_105 (h_step_41736 P0 (C.AuxNs1421.aux_mem_lem_391 k aux_sym_1749 _) aux_sym_6653)
    have aux_sym_10234 := C.AuxNs1421.aux_eq_zero_lem_105 h0
    apply hc
    funext p
    obtain ⟨r, aux_sym_9412⟩ := p
    fin_cases r
    · exact congrFun h_step_18726 aux_sym_9412
    · exact congrFun aux_sym_10234 aux_sym_9412
  have h_step_22107 : ¬ aux_sym_1797 ∣ aux_sym_918 := fun hd => hP1 (h_step_41736 aux_sym_918 (C.AuxNs1421.aux_mem_lem_391 k aux_sym_1749 _) hd)
  have h_step_50452 : m ^ 2 * (k + aux_sym_1749) ≤ 3 * m ^ 3 * M :=
    (Nat.mul_le_mul_left _ (by omega)).trans h_step_40890
  have hfin : {z : L × L | z ∈ auxDef_3113 aux_sym_1797 ∧ z ∈ auxDef_3113 aux_sym_918}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 * (k + aux_sym_1749) + 1)
    have h1 := aux_sym_2246 h_step_6566 (C.AuxNs1421.aux_mem_lem_391 k aux_sym_1749 _) h_step_22107 t
      (fun z hz => ht (Finset.mem_coe.mpr hz))
    rw [htc] at h1
    exact Nat.not_succ_le_self _ h1
  refine ⟨hfin.toFinset, ?_, fun z hz h_step_18620 => ?_⟩
  · exact (aux_sym_2246 h_step_6566 (C.AuxNs1421.aux_mem_lem_391 k aux_sym_1749 _) h_step_22107 hfin.toFinset
      (fun z hz => (Set.Finite.mem_toFinset hfin).mp hz)).trans h_step_50452
  have h_step_33122 : evalEval z.1 z.2 aux_sym_918 ≠ 0 := by
    intro h0
    exact h_step_18620 ((Set.Finite.mem_toFinset hfin).mpr ⟨hz, h0⟩)
  have h_step_130 := h_step_17180 c hdvd z hz
  rw [h_step_41289, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X, sub_eq_zero] at h_step_130
  have h_step_16070 : z.2 ^ n = evalEval z.1 z.2 P0 / evalEval z.1 z.2 aux_sym_918 := by
    rw [eq_div_iff h_step_33122, mul_comm, h_step_130]
  have h_step_7688 : (n : ℝ) * logHeight₁ z.2 ≤ (Module.finrank ℚ L : ℝ) *
      Real.log (((k + 1) * (aux_sym_1749 + 1) : ℕ) : ℝ) + logHeight c +
        ((k : ℝ) * logHeight₁ z.1 + (aux_sym_1749 : ℝ) * logHeight₁ z.2) := by
    rw [← logHeight₁_pow, h_step_16070, logHeight₁_div_eq_logHeight]
    have aux_sym_7047 : ![evalEval z.1 z.2 P0, evalEval z.1 z.2 aux_sym_918] = fun r : Fin 2 =>
        ∑ aux_sym_9412 : Fin (k + 1) × Fin (aux_sym_1749 + 1), c (r, aux_sym_9412) * (z.1 ^ (aux_sym_9412.1 : ℕ) * z.2 ^ (aux_sym_9412.2 : ℕ)) := by
      funext r
      fin_cases r
      · simp [P0, C.AuxNs1421.sum_eq_lem_71]
      · simp [aux_sym_918, C.AuxNs1421.sum_eq_lem_71]
    rw [aux_sym_7047]
    have h1 := logHeight_linearMap_apply_le c
      (fun aux_sym_9412 : Fin (k + 1) × Fin (aux_sym_1749 + 1) => z.1 ^ (aux_sym_9412.1 : ℕ) * z.2 ^ (aux_sym_9412.2 : ℕ))
    have h2 := C.AuxNs1421.aux_le_lem_8472 z.1 z.2 k aux_sym_1749
    rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at h1
    linarith
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hch
  have h_step_51443 := zero_le_logHeight₁ z.1
  have h_step_14470 := zero_le_logHeight₁ z.2
  have h_step_12780 : 2 * ((k + 1) * (aux_sym_1749 + 1)) ≤ 3 * m ^ 2 * M := by
    have h1 : (k + 1) * (aux_sym_1749 + 1) ≤ (m * M + 1) * m := Nat.mul_le_mul (by omega) aux_sym_4348
    nlinarith [Nat.mul_le_mul_left (m ^ 2) hM2, Nat.mul_le_mul_left m hm1]
  have h_step_51299 : m ^ 2 * M ≤ m ^ 4 * M ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hm1 (by norm_num)) (Nat.le_self_pow (by norm_num) M)
  have h_step_39892 : 2 * ((k + 1) * (aux_sym_1749 + 1)) ≤ 3 * m ^ 4 * M ^ 2 := by nlinarith
  have h_step_21700 : (2 * ((k + 1) * (aux_sym_1749 + 1))) ^ 2 ≤ 9 * m ^ 4 * M ^ 2 := by
    calc (2 * ((k + 1) * (aux_sym_1749 + 1))) ^ 2 ≤ (3 * m ^ 2 * M) ^ 2 := Nat.pow_le_pow_left h_step_12780 2
      _ = 9 * m ^ 4 * M ^ 2 := by ring
  have h_step_45962 : 2 * ((k + 1) * (aux_sym_1749 + 1)) * (k + (n + aux_sym_1749)) ≤ 9 * m ^ 4 * M ^ 2 := by
    have h1 : k + (n + aux_sym_1749) ≤ 3 * (m * M) := by linarith
    have aux_sym_4030 : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by norm_num)
    calc 2 * ((k + 1) * (aux_sym_1749 + 1)) * (k + (n + aux_sym_1749)) ≤ (3 * m ^ 2 * M) * (3 * (m * M)) :=
          Nat.mul_le_mul h_step_12780 h1
      _ = 9 * m ^ 3 * M ^ 2 := by ring
      _ ≤ 9 * m ^ 4 * M ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 aux_sym_4030)
  have h_step_437 : ((2 * ((k + 1) * (aux_sym_1749 + 1)) : ℕ) : ℝ) ≤ 3 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast h_step_39892
  have h_step_22705 : ((2 * ((k + 1) * (aux_sym_1749 + 1)) : ℕ) : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast h_step_21700
  have h_step_36985 : ((2 * ((k + 1) * (aux_sym_1749 + 1)) : ℕ) : ℝ) * ((k : ℝ) + ((n + aux_sym_1749 : ℕ) : ℝ)) ≤
      9 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast h_step_45962
  have h_step_28299 : Real.log (((k + 1) * (aux_sym_1749 + 1) : ℕ) : ℝ) ≤ ((2 * ((k + 1) * (aux_sym_1749 + 1)) : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (((k + 1) * (aux_sym_1749 + 1) : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hp
    have h2 : (((k + 1) * (aux_sym_1749 + 1) : ℕ) : ℝ) ≤ ((2 * ((k + 1) * (aux_sym_1749 + 1)) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (k + 1) * (aux_sym_1749 + 1) ≤ 2 * ((k + 1) * (aux_sym_1749 + 1)))
    linarith
  have h_step_45269 : 0 ≤ Real.log (((k + 1) * (aux_sym_1749 + 1) : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
  have h_step_11388 := C.AuxNs1421.log_le_lem_604 (2 * ((k + 1) * (aux_sym_1749 + 1)))
  have h_step_33162 : 0 ≤ Real.log (((2 * ((k + 1) * (aux_sym_1749 + 1))).factorial : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have p1 : (Module.finrank ℚ L : ℝ) * Real.log (((k + 1) * (aux_sym_1749 + 1) : ℕ) : ℝ) ≤
      U * ((2 * ((k + 1) * (aux_sym_1749 + 1)) : ℕ) : ℝ) := mul_le_mul hU h_step_28299 h_step_45269 h_step_23455.le
  have p2 : (Module.finrank ℚ L : ℝ) * Real.log (((2 * ((k + 1) * (aux_sym_1749 + 1))).factorial : ℕ) : ℝ) ≤
      U * ((2 * ((k + 1) * (aux_sym_1749 + 1)) : ℕ) : ℝ) ^ 2 := mul_le_mul hU h_step_11388 h_step_33162 h_step_23455.le
  have aux_sym_838 : ((2 * ((k + 1) * (aux_sym_1749 + 1)) : ℕ) : ℝ) * J ≤ 18 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
    rw [h_step_5234]
    have := mul_le_mul_of_nonneg_left h_step_36985 h_step_23455.le
    linarith
  have aux_sym_2364 := mul_le_mul_of_nonneg_left h_step_437 h_step_23455.le
  have aux_sym_7726 := mul_le_mul_of_nonneg_left h_step_22705 h_step_23455.le
  have hpos : (0 : ℝ) ≤ (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by positivity
  have aux_sym_1009 : (n : ℝ) = ((aux_sym_1749 : ℝ) + 1) * M := by rw [hn]; push_cast; ring
  have rk : (k : ℝ) = (a : ℝ) * M := by rw [hk]; push_cast; ring
  rw [aux_sym_1009, rk] at h_step_7688
  push_cast
  linarith

theorem aux_sym_11020.swap {L : Type} [Field L] [NumberField L] {m M : ℕ} {U : ℝ} {aux_sym_1797 : L[X][X]}
    (h_step_10452 : AuxNs699 m aux_sym_1797) (hU : (Module.finrank ℚ L : ℝ) ≤ U)
    (aux_sym_4529 : Finset (L × L)) (aux_sym_5944 : ∀ z ∈ aux_sym_4529, z ∈ auxDef_3113 aux_sym_1797)
    (hh : ∀ z ∈ aux_sym_4529, logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U)
    (hcard : 3 * m ^ 3 * M < aux_sym_4529.card) :
    ∃ aux_sym_2678 : Finset (L × L), aux_sym_2678.card ≤ 3 * m ^ 3 * M ∧ ∀ z ∈ auxDef_3113 aux_sym_1797, z ∉ aux_sym_2678 →
      (aux_decl_550 aux_sym_1797 : ℝ) * ((M : ℝ) - 1) * logHeight₁ z.1 ≤
        (polyDef_208 aux_sym_1797 : ℝ) * M * logHeight₁ z.2 + 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
  classical
  obtain ⟨aux_sym_2678, h_step_9502, h_step_55316⟩ := aux_sym_11020 (AuxNs604.C.iff_of_poly_lem_18.mpr h_step_10452) hU (aux_sym_4529.image Prod.swap)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      rw [AuxNs604.C.iff_of_poly_lem_14, Prod.swap_swap]
      exact aux_sym_5944 w hw)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(hh w hw).2, (hh w hw).1⟩)
    (by rw [Finset.card_image_of_injective _ Prod.swap_injective]; exact hcard)
  refine ⟨aux_sym_2678.image Prod.swap, Finset.card_image_le.trans h_step_9502, fun z hz h_step_18620 => ?_⟩
  have h1 := h_step_55316 z.swap (by rw [AuxNs604.C.iff_of_poly_lem_14, Prod.swap_swap]; exact hz)
    (fun h => h_step_18620 (Finset.mem_image.mpr ⟨z.swap, h, Prod.swap_swap z⟩))
  rw [AuxNs604.C.eq_of_poly_lem_10, AuxNs604.C.eq_of_poly_lem_276] at h1
  simpa using h1

end AuxNs604
