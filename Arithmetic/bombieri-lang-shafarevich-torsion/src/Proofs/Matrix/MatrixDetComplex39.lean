import Proofs.MvPolynomial.MvpolyMatrixComplex57
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero2

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_3620.AuxNs931
open Finset Matrix AuxNs6402 AuxNs6402.A
open scoped ContDiff Real
variable {ι : Type} {L L' : List (aux_sym_6047 ι)} {D D' : ℕ} {f f' : aux_sym_10302 ι}

theorem of_complex_lem_695 (D : ℕ) (z : ℂ) : aux_sym_5576 L D fun _ => z := ⟨aux_sym_3826 _, aux_sym_3826 _⟩
theorem complex_lem_112 {u : aux_sym_6047 ι} (h : u ∈ W L ^ D) : aux_sym_5576 L D fun x => (u x : ℂ) := ⟨h, aux_sym_3826 0⟩
theorem aux_lem_31096 (h : aux_sym_5576 L D f) (hD : D ≤ D') : aux_sym_5576 L D' f := ⟨up hD h.1, up hD h.2⟩
theorem aux_lem_26670 (hL : ∀ u ∈ L, u ∈ L') (h : aux_sym_5576 L D f) : aux_sym_5576 L' D f := ⟨aux_sym_60 hL h.1, aux_sym_60 hL h.2⟩
theorem aux_lem_8843 (h : aux_sym_5576 L D f) (h' : aux_sym_5576 L D f') : aux_sym_5576 L D fun x => f x + f' x := ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
theorem aux_lem_16493 (h : aux_sym_5576 L D f) : aux_sym_5576 L D fun x => -f x := ⟨neg_mem h.1, neg_mem h.2⟩
theorem aux_lem_32003 (h : aux_sym_5576 L D f) (h' : aux_sym_5576 L D' f') : aux_sym_5576 L (D + D') fun x => f x * f' x :=
  ⟨Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_re _ _) (sub_mem (A.aux_mem_lem_20 h.1 h'.1) (A.aux_mem_lem_20 h.2 h'.2)),
    Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_im _ _) (add_mem (A.aux_mem_lem_20 h.1 h'.2) (A.aux_mem_lem_20 h.2 h'.1))⟩
theorem of_complex_lem_898 (z : ℂ) (h : aux_sym_5576 L D f) : aux_sym_5576 L D fun x => z * f x := aux_lem_31096 (aux_lem_32003 (of_complex_lem_695 0 z) h) (zero_add D).le

theorem sum_mem_of_finset_lem_13 {κ : Type} (s : Finset κ) {F : κ → aux_sym_10302 ι} (h : ∀ i, aux_sym_5576 L D (F i)) : aux_sym_5576 L D fun x => ∑ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact of_complex_lem_695 D 0
  | cons a s _ ih => simp only [sum_cons]; exact aux_lem_8843 (h a) ih

theorem card_prod_mem_of_finset_lem_14 {κ : Type} (s : Finset κ) {F : κ → aux_sym_10302 ι} (h : ∀ i, aux_sym_5576 L D (F i)) :
    aux_sym_5576 L (s.card * D) fun x => ∏ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact of_complex_lem_695 _ 1
  | cons a s _ ih => simp only [prod_cons, card_cons]; exact aux_lem_31096 (aux_lem_32003 (h a) ih) (by rw [add_one_mul, add_comm])

theorem of_matrix_complex_lem_38 {l m n : Type} [Fintype m] {P : (ι → ℝ) → Matrix l m ℂ} {Q : (ι → ℝ) → Matrix m n ℂ}
    (h : ∀ i j, aux_sym_5576 L D fun x => P x i j) (h' : ∀ i j, aux_sym_5576 L D' fun x => Q x i j) (i : l) (j : n) :
    aux_sym_5576 L (D + D') fun x => (P x * Q x) i j := by
  simp only [Matrix.mul_apply]
  exact sum_mem_of_finset_lem_13 _ fun k => aux_lem_32003 (h i k) (h' k j)

section
variable {n : Type} [Fintype n] [DecidableEq n] {P : (ι → ℝ) → Matrix n n ℂ}

theorem det_card_lem (h : ∀ i j, aux_sym_5576 L D fun x => P x i j) : aux_sym_5576 L (Fintype.card n * D) fun x => (P x).det := by
  simp only [det_apply']
  exact sum_mem_of_finset_lem_13 _ fun σ => of_complex_lem_898 _ (card_prod_mem_of_finset_lem_14 _ fun i => h _ i)

theorem matrix_card_lem_2 (h : ∀ i j, aux_sym_5576 L D fun x => P x i j) (i j : n) : aux_sym_5576 L (Fintype.card n * D) fun x => (P x).adjugate i j := by
  simp only [adjugate_apply]
  refine det_card_lem fun a b => ?_
  rcases eq_or_ne a j with rfl | e
  · simp only [updateRow_self]; exact of_complex_lem_695 _ _
  · simp only [updateRow_ne e]; exact h a b
end

theorem aux_lem_26025 {g : ℕ} (p : AuxNs2322 g) : aux_sym_5576 (aux_sym_1764 g) 3 fun t => aux_sym_178 t p :=
  aux_lem_8843 (complex_lem_112 (up (by norm_num) (aux_le_lem_9546 (aux_mem_lem_2180 (.inl p)))))
    (aux_lem_32003 (complex_lem_112 (aux_sym_60 (List.subset_append_right _ (aux_sym_6390 g)) (aux_mem_lem_1597 p.1.1 p.1.2))) (of_complex_lem_695 0 _))

theorem complex_exp_lem_6 {g : ℕ} (p : AuxNs2322 g) : aux_sym_5576 (aux_sym_1764 g) 7 fun t => Complex.exp (2 * π * Complex.I * aux_sym_178 t p) := by
  simp only [aux_sym_178, aux_sym_4166, exp_lem_11]
  have a : aux_sym_5576 (aux_sym_1764 g) 1 fun t => 1 + Complex.I * (t (.inl p) : ℝ) :=
    aux_lem_8843 (of_complex_lem_695 1 1) (of_complex_lem_898 _ (complex_lem_112 ((pow_one (W _)).ge (aux_lem_6079 _))))
  have w : aux_sym_5576 (aux_sym_1764 g) 1 fun t => (((1 + t (.inl p) * t (.inl p))⁻¹ : ℝ) : ℂ) :=
    complex_lem_112 (aux_le_lem_9546 (aux_sym_3055 (List.mem_append_right _ (aux_mem_lem_2033 (fun l (t : AuxStruct232 g → ℝ) => (1 + t l * t l)⁻¹) (.inl p)))))
  have e : aux_sym_5576 (aux_sym_1764 g) 1 fun t => ((Real.exp (-(2 * π) * aux_sym_3429 p.1.1 p.1.2 t) : ℝ) : ℂ) :=
    complex_lem_112 (aux_sym_3055 (aux_mem_lem_2033 (fun (p : AuxNs2322 g) t => Real.exp (-(2 * π) * aux_sym_3429 p.1.1 p.1.2 t)) p))
  have q := aux_lem_32003 (aux_lem_32003 a a) w
  exact aux_lem_32003 (aux_lem_32003 q q) e

variable [Fintype ι]

theorem aux_lem_5529 (hL : ∀ f ∈ L, ContDiff ℝ ω f) (h : aux_sym_5576 L D f) : ContDiff ℝ ω f := of_complex_lem_957 (aux_lem_23786 hL h.1) (aux_lem_23786 hL h.2)

variable [DecidableEq ι]

theorem aux_lem_3265 (h : listDef_44 D L) (hD : D ≤ D') : listDef_44 D' L := fun f hf => ⟨(h f hf).1, fun j => up hD ((h f hf).2 j)⟩

theorem aux_lem_12079 (h_step_3116 : mvpolyComplexNormDef_13) (h : aux_sym_5576 L D f) (hL : listDef_44 D' L) : auxDef_11768 f ∧ ∀ j, aux_sym_5576 L (D + D') (derivDef_5 j f) :=
  ((h_step_3116 ι L D 0 f 0).2.2.1 h).2.2.2.2.2 D' hL

theorem aux_mem_lem_2400 (adj : auxDef_3765) (h_step_3116 : mvpolyComplexNormDef_13) {c B : ℕ} (hB : 16 ≤ B) (hD : D ≤ B) (h : aux_sym_5576 L D f) (h0 : ∀ x, f x ≠ 0)
    (hL : listDef_44 D L) (hK : aux_sym_6304 L c B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (aux_sym_5576 L' 1 fun x => (f x)⁻¹) ∧ listDef_44 (2 + (D + D)) L' ∧ aux_sym_6304 L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, aux_sym_6438⟩ := (h_step_3116 ι L (2 + (D + D)) 0 0 0).2.2.2.2 Unit fun _ x => (f x)⁻¹
  have d := aux_lem_12079 h_step_3116 h hL
  have aux_sym_10448 : auxDef_11768 fun x => (f x)⁻¹ := fun k => (d.1 k).inv h0
  obtain ⟨B, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
  refine ⟨L', a2, a3 (), aux_sym_6438 (aux_lem_3265 hL (by omega)) fun _ => ⟨aux_sym_10448, fun j => ?_⟩,
    adj ι L L' c _ Unit _ (fun _ k => k.casesOn (fun _ => -1) fun k => k.casesOn f fun _ _ => 0) hB hK
      (fun u hu => (hL u hu).1) (by simp) (fun _ => aux_sym_10448) (fun _ k => ?_) (fun _ x => ?_) (fun _ => ?_) a1⟩
  · rw [show derivDef_5 j (fun x => (f x)⁻¹) = _ from funext fun x => deriv_eq_of_complex_lem_4 ((d.1 1).differentiable one_ne_zero x) (h0 x)]
    exact of_complex_lem_898 _ (aux_lem_32003 (aux_lem_32003 (a3 ()) (a3 ())) (aux_lem_26670 a2 (d.2 j)))
  · rcases k with _ | _ | k
    exacts [of_complex_lem_695 _ _, aux_lem_31096 h hD, of_complex_lem_695 _ _]
  · simp [sum_range_succ', h0 x]
  · exact dense_univ.mono fun x _ => by simp [sum_range_succ', h0 x]

end aux_sym_3620.AuxNs931
