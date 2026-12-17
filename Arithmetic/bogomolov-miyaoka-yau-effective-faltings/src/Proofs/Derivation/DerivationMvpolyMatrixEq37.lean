module
public import Proofs.MvPolynomial.MvpolyFinsetCard17

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs961
open MvPolynomial aux_sym_5167.AuxNs3151
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aeval_eq_of_mvpoly_lem_32 {R A σ : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : A) (x : σ → A) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private def mvpolyDef_88 {σ : Type} [Fintype σ] {L : Type} [Field L] [Algebra k L] (x y : σ → L)
    (P : MvPolynomial σ k) : L :=
  ∑ j, y j * aeval x (pderiv j P)

section mvpolyDef_88
variable {σ τ : Type} [Fintype σ] [Fintype τ] {L : Type} [Field L] [Algebra k L]

private theorem eq_of_mvpoly_lem_246 (x y : σ → L) (P Q : MvPolynomial σ k) :
    mvpolyDef_88 x y (P + Q) = mvpolyDef_88 x y P + mvpolyDef_88 x y Q := by
  simp [mvpolyDef_88, mul_add, Finset.sum_add_distrib]

private theorem eq_of_mvpoly_lem_114 (x y : σ → L) (P Q : MvPolynomial σ k) :
    mvpolyDef_88 x y (P - Q) = mvpolyDef_88 x y P - mvpolyDef_88 x y Q := by
  simp [mvpolyDef_88, mul_sub, Finset.sum_sub_distrib]

private theorem aeval_eq_of_mvpoly_lem_243 (x y : σ → L) (P Q : MvPolynomial σ k) :
    mvpolyDef_88 x y (P * Q) = aeval x P * mvpolyDef_88 x y Q + aeval x Q * mvpolyDef_88 x y P := by
  simp only [mvpolyDef_88, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

private theorem aux_eq_lem_11061 [DecidableEq σ] (x y : σ → L) (i : σ) :
    mvpolyDef_88 x y (X i : MvPolynomial σ k) = y i := by
  simp only [mvpolyDef_88, pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, Ne.symm hj]
  · simp

private theorem aux_eq_zero_lem_126 (x y : σ → L) (c : k) : mvpolyDef_88 x y (C c : MvPolynomial σ k) = 0 := by
  simp [mvpolyDef_88]

private theorem eq_of_mvpoly_lem_130 [DecidableEq σ] [DecidableEq τ] (f : σ → τ) (x y : τ → L)
    (P : MvPolynomial σ k) : mvpolyDef_88 x y (rename f P) = mvpolyDef_88 (x ∘ f) (y ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [rename_C, aux_eq_zero_lem_126, aux_eq_zero_lem_126]
  | add p q hp hq => rw [map_add, eq_of_mvpoly_lem_246, eq_of_mvpoly_lem_246, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, rename_X, aeval_eq_of_mvpoly_lem_243, aeval_eq_of_mvpoly_lem_243, aux_eq_lem_11061, aux_eq_lem_11061, hp, aeval_rename]
    simp

end mvpolyDef_88

section Point
variable {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}

private theorem sum_eq_lem_422 {M : Type} [AddCommMonoid M] (F : Fin (dim S r + 1) → M) :
    ∑ j, F j = ∑ l, ∑ κ, F (aux_decl_164 S r (l, κ)) := by
  rw [← (aux_decl_164 S r).sum_comp, Fintype.sum_prod_type]

private theorem aux_sym_10129 {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {l b : Fin (r + 1)} {κ κ' : AuxNs3155 S} :
    aux_decl_164 S r (l, κ') ∈ aux_sym_9638 Λ (aux_decl_164 S r (b, κ)) ↔ (l ∈ Λ b ∧ κ' = κ) ∨ (κ ≠ none ∧ l = b) := by
  simp only [aux_sym_9638, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]

private theorem ne_zero_of_finset_lem_36 {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (h : InteriorInternal (aux_sym_9638 (S := S) Λ) x) :
    ∃ o, Λ o = ∅ ∧ x (aux_decl_164 S r (o, none)) ≠ 0 := by
  obtain ⟨j, hj, hx⟩ := h
  obtain ⟨⟨o, κ⟩, rfl⟩ := (aux_decl_164 S r).surjective j
  have hκ : κ = none := by
    by_contra hκ
    have : aux_decl_164 S r (o, κ) ∈ aux_sym_9638 (S := S) Λ (aux_decl_164 S r (o, κ)) := aux_sym_10129.2 (Or.inr ⟨hκ, rfl⟩)
    simp [hj] at this
  subst hκ
  refine ⟨o, ?_, hx⟩
  by_contra aux_sym_8036
  obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 aux_sym_8036
  have : aux_decl_164 S r (l, none) ∈ aux_sym_9638 (S := S) Λ (aux_decl_164 S r (o, none)) := aux_sym_10129.2 (Or.inl ⟨hl, rfl⟩)
  simp [hj] at this

variable (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0)
include hx

private theorem aux_sym_14 (l : Fin (r + 1)) (κ : AuxNs3155 S) (l' : Fin (r + 1)) (κ' : AuxNs3155 S) :
    x (aux_decl_164 S r (l, κ)) * x (aux_decl_164 S r (l', κ')) = x (aux_decl_164 S r (l, κ')) * x (aux_decl_164 S r (l', κ)) := by
  have := hx (.inl ((l, κ), (l', κ')))
  simp only [eqns, Y, map_sub, map_mul, aeval_X] at this
  exact sub_eq_zero.1 this

private theorem aeval_eq_zero_lem_11 (i : ι) (κ : AuxNs3155 S) : aeval (fun m => x (aux_decl_164 S r (m, κ))) (ρ i) = 0 := by
  have := hx (.inr (.inl (i, κ)))
  simpa [eqns, aeval_rename, Function.comp_def] using this

private theorem aux_eq_lem_547 (b : Fin (r + 1)) (s : S) (t : Fin 2) :
    x (aux_decl_164 S r (b, aux_sym_373 s t)) * x (aux_decl_164 S r (b, den s t)) = x (aux_decl_164 S r (b, none)) ^ 2 := by
  fin_cases t
  · simpa [eqns, aux_sym_282, Y, aux_sym_373, den, sub_eq_zero] using hx (.inr (.inr (b, s, 0)))
  · simpa [eqns, aux_sym_282, Y, aux_sym_373, den, sub_eq_zero] using hx (.inr (.inr (b, s, 2)))

private theorem aux_lem_26783 {b : Fin (r + 1)} (hb : x (aux_decl_164 S r (b, none)) ≠ 0) (κ : AuxNs3155 S) :
    x (aux_decl_164 S r (b, κ)) ≠ 0 := by
  rcases κ with _ | ⟨s, t⟩
  · exact hb
  · have h0 : x (aux_decl_164 S r (b, some (s, 0))) * x (aux_decl_164 S r (b, some (s, 1))) ≠ 0 := by
      have := aux_eq_lem_547 hx b s 0
      simp only [aux_sym_373, den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
      rw [this]; exact pow_ne_zero 2 hb
    have h2 : x (aux_decl_164 S r (b, some (s, 2))) * x (aux_decl_164 S r (b, some (s, 3))) ≠ 0 := by
      have := aux_eq_lem_547 hx b s 1
      simp only [aux_sym_373, den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
      rw [this]; exact pow_ne_zero 2 hb
    fin_cases t
    · exact left_ne_zero_of_mul h0
    · exact right_ne_zero_of_mul h0
    · exact left_ne_zero_of_mul h2
    · exact right_ne_zero_of_mul h2

private theorem aux_ne_zero_lem_995 {o : Fin (r + 1)} (ho : x (aux_decl_164 S r (o, none)) ≠ 0) {b : Fin (r + 1)} {κ : AuxNs3155 S}
    (hb : x (aux_decl_164 S r (b, κ)) ≠ 0) : x (aux_decl_164 S r (b, none)) ≠ 0 := by
  intro h
  have := aux_sym_14 hx b κ o none
  rw [h, zero_mul] at this
  exact mul_ne_zero hb ho this

end Point

section Values
variable {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}

private theorem aux_eq_zero_lem_501 {y : Fin (dim S r + 1) → L} (hxy : AuxNs332 (eqns (S := S) ρ) x y) (l : Fin (r + 1))
    (κ : AuxNs3155 S) (l' : Fin (r + 1)) (κ' : AuxNs3155 S) :
    y (aux_decl_164 S r (l, κ)) * x (aux_decl_164 S r (l', κ')) + x (aux_decl_164 S r (l, κ)) * y (aux_decl_164 S r (l', κ')) -
      y (aux_decl_164 S r (l, κ')) * x (aux_decl_164 S r (l', κ)) - x (aux_decl_164 S r (l, κ')) * y (aux_decl_164 S r (l', κ)) = 0 := by
  have := (hxy.2 (.inl ((l, κ), (l', κ')))).2
  change mvpolyDef_88 x y _ = 0 at this
  simp only [eqns, Y, eq_of_mvpoly_lem_114, aeval_eq_of_mvpoly_lem_243, aux_eq_lem_11061, aeval_X] at this
  linear_combination this

private theorem aux_lem_23193 {y : Fin (dim S r + 1) → L} (hxy : AuxNs332 (eqns (S := S) ρ) x y) {o : Fin (r + 1)}
    (ho : x (aux_decl_164 S r (o, none)) ≠ 0) :
    AuxNs332 ρ (fun m => x (aux_decl_164 S r (m, none))) (fun m => y (aux_decl_164 S r (m, none))) := by
  refine ⟨fun h => ho (congrFun h o), fun i => ⟨aeval_eq_zero_lem_11 (fun i => (hxy.2 i).1) i none, ?_⟩⟩
  have := (hxy.2 (.inr (.inl (i, none)))).2
  change mvpolyDef_88 x y _ = 0 at this
  simp only [eqns] at this
  rw [eq_of_mvpoly_lem_130] at this
  exact this

private theorem eq_of_mvpoly_finset_lem_5 (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1)) (X W : Fin (r + 1) → L) (t : L) :
    auxDef_5937 M c Λ b X (fun m => W m + t * X m) = auxDef_5937 M c Λ b X W + t * auxDef_5937 M c Λ b X X := by
  simp only [auxDef_5937]
  rw [mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem coeff_of_aeval_lem (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) (ω : AuxNs3590 ρ) {o : Fin (r + 1)}
    (h_step_6787 : ω.Λ o = ∅) (ho : x (aux_decl_164 S r (o, none)) ≠ 0) (a : Fin ω.g) {b : Fin (r + 1)} {κ : AuxNs3155 S}
    (hj : x (aux_decl_164 S r (b, κ)) ≠ 0) (y : Fin (dim S r + 1) → L) :
    auxDef_5937 (ω.M + 1) (coeff ω (cardDef_146 S ω.g (.inl a)) (aux_decl_164 S r (b, κ))) (aux_sym_9638 ω.Λ (aux_decl_164 S r (b, κ)))
      (aux_decl_164 S r (b, κ)) x y =
    auxDef_5937 ω.M (ω.c a b) (ω.Λ b) b (fun m => x (aux_decl_164 S r (m, none)))
      (fun m => y (aux_decl_164 S r (m, κ)) * x (aux_decl_164 S r (b, none)) / x (aux_decl_164 S r (b, κ))) := by
  have h_step_42629 := aux_ne_zero_lem_995 hx ho hj
  have hunit : ∀ l ∈ ω.Λ b, x (aux_decl_164 S r (l, none)) ≠ 0 :=
    ω.unit L _ (fun i => aeval_eq_zero_lem_11 hx i none) ⟨o, h_step_6787, ho⟩ b h_step_42629
  have hcol : (x ∘ fun m => aux_decl_164 S r (m, κ)) =
      (x (aux_decl_164 S r (b, κ)) / x (aux_decl_164 S r (b, none))) • fun m => x (aux_decl_164 S r (m, none)) := by
    funext m
    have := aux_sym_14 hx m κ b none
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  have hf : ∀ l, (if aux_decl_164 S r (l, κ) ∈ aux_sym_9638 ω.Λ (aux_decl_164 S r (b, κ)) then
      x (aux_decl_164 S r (b, κ)) / x (aux_decl_164 S r (l, κ)) else 1) =
      (if l ∈ ω.Λ b then x (aux_decl_164 S r (b, none)) / x (aux_decl_164 S r (l, none)) else 1) := by
    intro l
    by_cases hl : l ∈ ω.Λ b
    · rw [if_pos (aux_sym_10129.2 (Or.inl ⟨hl, rfl⟩)), if_pos hl]
      have := aux_sym_14 hx l κ b none
      have h_step_17229 := hunit l hl
      have h_step_3365 := aux_lem_26783 hx h_step_17229 κ
      rw [div_eq_div_iff h_step_3365 h_step_17229]
      linear_combination -this
    · rw [if_neg hl]
      split_ifs with h
      · rcases aux_sym_10129.1 h with ⟨h', -⟩ | ⟨-, rfl⟩
        · exact absurd h' hl
        · exact div_self hj
      · rfl
  have key : ∀ l, ∑ κ', aeval x (coeff ω (cardDef_146 S ω.g (.inl a)) (aux_decl_164 S r (b, κ)) (aux_decl_164 S r (l, κ'))) *
      (if aux_decl_164 S r (l, κ') ∈ aux_sym_9638 ω.Λ (aux_decl_164 S r (b, κ)) then x (aux_decl_164 S r (b, κ)) / x (aux_decl_164 S r (l, κ')) else 1) *
      y (aux_decl_164 S r (l, κ')) = x (aux_decl_164 S r (b, κ)) ^ (ω.M + 2) / x (aux_decl_164 S r (b, none)) ^ (ω.M + 1) *
      (aeval (fun m => x (aux_decl_164 S r (m, none))) (ω.c a b l) *
        (if l ∈ ω.Λ b then x (aux_decl_164 S r (b, none)) / x (aux_decl_164 S r (l, none)) else 1) *
        (y (aux_decl_164 S r (l, κ)) * x (aux_decl_164 S r (b, none)) / x (aux_decl_164 S r (b, κ)))) := by
    intro l
    rw [Finset.sum_eq_single κ (fun κ' _ h => by simp [coeff, mvpolyDef_250, h]) (by simp), hf l]
    simp only [coeff, Equiv.symm_apply_apply, mvpolyDef_250, if_true, map_mul, Y, aeval_X, aeval_rename, hcol,
      aeval_eq_of_mvpoly_lem_32 (ω.homogeneous a b l), div_pow]
    field_simp
    ring
  simp only [auxDef_5937]
  rw [sum_eq_lem_422, Finset.sum_congr rfl fun l _ => key l, ← Finset.mul_sum,
    div_eq_div_iff (pow_ne_zero _ hj) (pow_ne_zero _ h_step_42629), div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_iff (pow_ne_zero _ h_step_42629)]
  ring

private theorem coeff_of_aeval_lem_2 (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) (ω : AuxNs3590 ρ) (s : S) (t : Fin 2)
    {b : Fin (r + 1)} (aux_sym_10077 : ∀ κ, x (aux_decl_164 S r (b, κ)) ≠ 0) (κ : AuxNs3155 S) (y : Fin (dim S r + 1) → L) :
    auxDef_5937 (ω.M + 1) (coeff ω (cardDef_146 S ω.g (.inr (s, t))) (aux_decl_164 S r (b, κ))) (aux_sym_9638 ω.Λ (aux_decl_164 S r (b, κ)))
      (aux_decl_164 S r (b, κ)) x y =
    y (aux_decl_164 S r (b, aux_sym_373 s t)) / x (aux_decl_164 S r (b, aux_sym_373 s t)) - y (aux_decl_164 S r (b, none)) / x (aux_decl_164 S r (b, none)) := by
  have aux_sym_8036 : (b, (none : AuxNs3155 S)) ≠ (b, aux_sym_373 s t) := by simp [aux_sym_373]
  simp only [auxDef_5937]
  rw [Fintype.sum_eq_add (aux_decl_164 S r (b, none)) (aux_decl_164 S r (b, aux_sym_373 s t)) ((aux_decl_164 S r).injective.ne aux_sym_8036) ?_]
  · have hnd := aux_eq_lem_547 hx b s t
    have h0 := aux_sym_10077 none
    have hn := aux_sym_10077 (aux_sym_373 s t)
    have hj := aux_sym_10077 κ
    rcases κ with _ | h_step_15108
    · have e1 : (if aux_decl_164 S r (b, none) ∈ aux_sym_9638 ω.Λ (aux_decl_164 S r (b, none)) then
          x (aux_decl_164 S r (b, none)) / x (aux_decl_164 S r (b, none)) else 1) = 1 := by
        split_ifs <;> simp [h0]
      have e2 : aux_decl_164 S r (b, aux_sym_373 s t) ∉ aux_sym_9638 ω.Λ (aux_decl_164 S r (b, none)) := by
        rw [aux_sym_10129]; simp [aux_sym_373]
      have hd : x (aux_decl_164 S r (b, den s t)) = x (aux_decl_164 S r (b, none)) ^ 2 / x (aux_decl_164 S r (b, aux_sym_373 s t)) := by
        rw [eq_div_iff hn, ← hnd, mul_comm]
      rw [e1, if_neg e2]
      simp only [coeff, Equiv.symm_apply_apply, mvpolyDef_37, if_true, Ne.symm aux_sym_8036, if_false, map_neg, map_pow,
        map_mul, Y, aeval_X, hd]
      field_simp
      ring
    · have e1 : aux_decl_164 S r (b, none) ∈ aux_sym_9638 ω.Λ (aux_decl_164 S r (b, some h_step_15108)) := aux_sym_10129.2 (Or.inr ⟨by simp, rfl⟩)
      have e2 : aux_decl_164 S r (b, aux_sym_373 s t) ∈ aux_sym_9638 ω.Λ (aux_decl_164 S r (b, some h_step_15108)) := aux_sym_10129.2 (Or.inr ⟨by simp, rfl⟩)
      rw [if_pos e1, if_pos e2]
      simp only [coeff, Equiv.symm_apply_apply, mvpolyDef_37, if_true, Ne.symm aux_sym_8036, if_false, map_neg, map_pow,
        map_mul, Y, aeval_X, reduceCtorEq]
      field_simp
      ring
  · intro j ⟨h1, h2⟩
    obtain ⟨q, rfl⟩ := (aux_decl_164 S r).surjective j
    have h_step_48525 : q ≠ (b, none) := fun h => h1 (by rw [h])
    have h2' : q ≠ (b, aux_sym_373 s t) := fun h => h2 (by rw [h])
    simp [coeff, mvpolyDef_37, h_step_48525, h2']

private theorem aux_lem_24132 {y : Fin (dim S r + 1) → L} (hxy : AuxNs332 (eqns (S := S) ρ) x y) {b : Fin (r + 1)}
    {κ : AuxNs3155 S} (h_step_42629 : x (aux_decl_164 S r (b, none)) ≠ 0) (hj : x (aux_decl_164 S r (b, κ)) ≠ 0) :
    (fun m => y (aux_decl_164 S r (m, κ)) * x (aux_decl_164 S r (b, none)) / x (aux_decl_164 S r (b, κ))) =
      fun m => y (aux_decl_164 S r (m, none)) + (y (aux_decl_164 S r (b, κ)) / x (aux_decl_164 S r (b, κ)) -
        y (aux_decl_164 S r (b, none)) / x (aux_decl_164 S r (b, none))) * x (aux_decl_164 S r (m, none)) := by
  funext m
  have Mi := aux_sym_14 (fun i => (hxy.2 i).1) m κ b none
  have D := aux_eq_zero_lem_501 hxy m κ b none
  have key : y (aux_decl_164 S r (m, κ)) * x (aux_decl_164 S r (b, none)) * x (aux_decl_164 S r (b, none)) =
      y (aux_decl_164 S r (m, none)) * x (aux_decl_164 S r (b, none)) * x (aux_decl_164 S r (b, κ)) +
      (y (aux_decl_164 S r (b, κ)) * x (aux_decl_164 S r (b, none)) - x (aux_decl_164 S r (b, κ)) * y (aux_decl_164 S r (b, none))) *
        x (aux_decl_164 S r (m, none)) := by
    linear_combination x (aux_decl_164 S r (b, none)) * D - y (aux_decl_164 S r (b, none)) * Mi
  rw [← mul_div_mul_right _ _ h_step_42629, key]
  field_simp

end Values

theorem coeff_lem_68 (ω : AuxNs3590 ρ) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (j j' : Fin (dim S r + 1)) : (coeff ω a j j').IsHomogeneous (ω.M + 1) := by
  have hp : ∀ (i : Fin (dim S r + 1)) (n : ℕ), ((X i : MvPolynomial _ k) ^ n).IsHomogeneous n :=
    fun i n => by simpa using (isHomogeneous_X k i).pow n
  obtain ⟨a, rfl⟩ := (cardDef_146 S ω.g).surjective a
  rcases a with a | ⟨s, t⟩
  · simp only [coeff, Equiv.symm_apply_apply, mvpolyDef_250]
    split_ifs
    · have h := (isHomogeneous_X k (aux_decl_164 S r (((aux_decl_164 S r).symm j).1, ((aux_decl_164 S r).symm j).2))).mul
        ((ω.homogeneous a ((aux_decl_164 S r).symm j).1 ((aux_decl_164 S r).symm j').1).rename_isHomogeneous
          (f := fun m => aux_decl_164 S r (m, ((aux_decl_164 S r).symm j).2)))
      rw [show 1 + ω.M = ω.M + 1 from Nat.add_comm _ _] at h
      exact h
    · exact isHomogeneous_zero _ _ _
  · simp only [coeff, Equiv.symm_apply_apply, mvpolyDef_37]
    split_ifs
    · exact (hp _ _).neg
    · exact (hp _ _).mul (isHomogeneous_X _ _)
    · exact hp _ _
    · exact isHomogeneous_zero _ _ _

theorem ne_zero_of_aeval_lem_3 (ω : AuxNs3590 ρ) (L : Type) [Field L] [Algebra k L] (x : Fin (dim S r + 1) → L)
    (hx : ∀ i, aeval x (eqns ρ i) = 0) (hint : InteriorInternal (aux_sym_9638 ω.Λ) x) (b : Fin (dim S r + 1)) (hb : x b ≠ 0) :
    ∀ l ∈ aux_sym_9638 ω.Λ b, x l ≠ 0 := by
  obtain ⟨o, h_step_6787, ho⟩ := ne_zero_of_finset_lem_36 hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (aux_decl_164 S r).surjective b
  have h_step_42629 := aux_ne_zero_lem_995 hx ho hb
  intro l hl
  obtain ⟨⟨l, κ'⟩, rfl⟩ := (aux_decl_164 S r).surjective l
  rcases aux_sym_10129.1 hl with ⟨hl, -⟩ | ⟨-, rfl⟩
  · exact aux_lem_26783 hx (ω.unit L _ (fun i => aeval_eq_zero_lem_11 hx i none) ⟨o, h_step_6787, ho⟩ b h_step_42629 l hl) κ'
  · exact aux_lem_26783 hx h_step_42629 κ'

theorem coeff_eq_zero_of_card_aeval_lem (ω : AuxNs3590 ρ) (L : Type) [Field L] [Algebra k L] (x : Fin (dim S r + 1) → L)
    (hx : ∀ i, aeval x (eqns ρ i) = 0) (hint : InteriorInternal (aux_sym_9638 ω.Λ) x) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (b : Fin (dim S r + 1)) (hb : x b ≠ 0) :
    auxDef_5937 (ω.M + 1) (coeff ω a b) (aux_sym_9638 ω.Λ b) b x x = 0 := by
  obtain ⟨o, h_step_6787, ho⟩ := ne_zero_of_finset_lem_36 hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (aux_decl_164 S r).surjective b
  obtain ⟨a, rfl⟩ := (cardDef_146 S ω.g).surjective a
  have h_step_42629 := aux_ne_zero_lem_995 hx ho hb
  rcases a with a | ⟨s, t⟩
  · rw [coeff_of_aeval_lem hx ω h_step_6787 ho a hb]
    have : (fun m => x (aux_decl_164 S r (m, κ)) * x (aux_decl_164 S r (b, none)) / x (aux_decl_164 S r (b, κ))) =
        fun m => x (aux_decl_164 S r (m, none)) := by
      funext m
      rw [div_eq_iff hb]
      exact aux_sym_14 hx m κ b none
    rw [this]
    exact ω.aux_sym_931 L _ (fun i => aeval_eq_zero_lem_11 hx i none) ⟨o, h_step_6787, ho⟩ a b h_step_42629
  · rw [coeff_of_aeval_lem_2 hx ω s t (aux_lem_26783 hx h_step_42629), div_self (aux_lem_26783 hx h_step_42629 _), div_self h_step_42629, sub_self]

theorem coeff_eq_of_card_lem (ω : AuxNs3590 ρ) (L : Type) [Field L] [Algebra k L] (x y : Fin (dim S r + 1) → L)
    (hxy : AuxNs332 (eqns (S := S) ρ) x y) (hint : InteriorInternal (aux_sym_9638 ω.Λ) x) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (b b' : Fin (dim S r + 1)) (hb : x b ≠ 0) (hb' : x b' ≠ 0) :
    auxDef_5937 (ω.M + 1) (coeff ω a b) (aux_sym_9638 ω.Λ b) b x y = auxDef_5937 (ω.M + 1) (coeff ω a b') (aux_sym_9638 ω.Λ b') b' x y := by
  have hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0 := fun i => (hxy.2 i).1
  obtain ⟨o, h_step_6787, ho⟩ := ne_zero_of_finset_lem_36 hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (aux_decl_164 S r).surjective b
  obtain ⟨⟨b', κ'⟩, rfl⟩ := (aux_decl_164 S r).surjective b'
  obtain ⟨a, rfl⟩ := (cardDef_146 S ω.g).surjective a
  have h_step_42629 := aux_ne_zero_lem_995 hx ho hb
  have h_step_7083 := aux_ne_zero_lem_995 hx ho hb'
  have hX : ∀ i, aeval (fun m => x (aux_decl_164 S r (m, none))) (ρ i) = 0 := fun i => aeval_eq_zero_lem_11 hx i none
  rcases a with a | ⟨s, t⟩
  · rw [coeff_of_aeval_lem hx ω h_step_6787 ho a hb, coeff_of_aeval_lem hx ω h_step_6787 ho a hb', aux_lem_24132 hxy h_step_42629 hb, aux_lem_24132 hxy h_step_7083 hb',
      eq_of_mvpoly_finset_lem_5, eq_of_mvpoly_finset_lem_5, ω.aux_sym_931 L _ hX ⟨o, h_step_6787, ho⟩ a b h_step_42629,
      ω.aux_sym_931 L _ hX ⟨o, h_step_6787, ho⟩ a b' h_step_7083, mul_zero, mul_zero, add_zero, add_zero]
    exact ω.glue L _ _ (aux_lem_23193 hxy ho) ⟨o, h_step_6787, ho⟩ a b b' h_step_42629 h_step_7083
  · rw [coeff_of_aeval_lem_2 hx ω s t (aux_lem_26783 hx h_step_42629), coeff_of_aeval_lem_2 hx ω s t (aux_lem_26783 hx h_step_7083)]
    have Mi := aux_sym_14 hx b (aux_sym_373 s t) b' none
    have D := aux_eq_zero_lem_501 hxy b (aux_sym_373 s t) b' none
    rw [div_sub_div _ _ (aux_lem_26783 hx h_step_42629 _) h_step_42629, div_sub_div _ _ (aux_lem_26783 hx h_step_7083 _) h_step_7083,
      div_eq_div_iff (mul_ne_zero (aux_lem_26783 hx h_step_42629 _) h_step_42629) (mul_ne_zero (aux_lem_26783 hx h_step_7083 _) h_step_7083)]
    linear_combination x (aux_decl_164 S r (b, none)) * x (aux_decl_164 S r (b', aux_sym_373 s t)) * D -
      (y (aux_decl_164 S r (b, none)) * x (aux_decl_164 S r (b', aux_sym_373 s t)) + y (aux_decl_164 S r (b', aux_sym_373 s t)) * x (aux_decl_164 S r (b, none))) * Mi

end AuxNs3019.AuxNs3294.AuxNs961
