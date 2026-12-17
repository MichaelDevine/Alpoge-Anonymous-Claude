import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero2

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_3620.AuxNs931
open Finset AuxNs6402 AuxNs6402.A Real
variable {g : ℕ}

theorem aux_le_lem_8298 {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : AuxNs2322 g → ℝ) (hX : ∀ p, |X p| < 1)
    (n1 : ∀ i, ν i i = 1) (aux_sym_6544 : ∀ i j, i < j → |ν i j| ≤ 3 / 4) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i)
    (hη : ∀ i, 16 * η ≤ d i) (h : ∀ i j, i ≤ j → |aux_decl_142 Y i j - d i * ν i j| ≤ η) :
    ∃ t, (∀ p, aux_sym_4166 p t = X p) ∧ (∀ i, aux_sym_4684 i t = aux_decl_142 Y i i) ∧ ∀ i j, i ≤ j → aux_sym_3429 i j t = Y i j := by
  have w : ∀ i, d i - η ≤ aux_decl_142 Y i i ∧ aux_decl_142 Y i i ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1] at this
    constructor <;> linarith [this.1, this.2]
  have aux_sym_6643 : ∀ i, 0 < aux_decl_142 Y i i := fun i => by linarith [(w i).1, hη i, d0 i]
  let D : ℕ → ℝ := fun k => k.casesOn 1 fun k => if h : k < g then aux_decl_142 Y ⟨k, h⟩ ⟨k, h⟩ else 1
  have D1 : ∀ i : Fin g, D (i + 1) = aux_decl_142 Y i i := fun i => dif_pos i.2
  have D2 : ∀ i : Fin g, 0 < D i ∧ D i < 4 * aux_decl_142 Y i i := by
    rintro ⟨_ | k, hk⟩
    · exact ⟨one_pos, show (1 : ℝ) < _ by linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]⟩
    · have hk' := Nat.lt_of_succ_lt hk
      rw [show D (⟨k + 1, hk⟩ : Fin g) = _ from D1 ⟨k, hk'⟩]
      exact ⟨aux_sym_6643 _, by linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩]⟩
  let t : AuxStruct232 g → ℝ := fun l => tan (π / 2 * l.elim X fun p =>
    if p.1.1 = p.1.2 then D p.1.1 / aux_decl_142 Y p.1.1 p.1.1 / 2 - 1 else aux_decl_142 Y p.1.1 p.1.2 / aux_decl_142 Y p.1.1 p.1.1)
  have r : ∀ i : Fin g, aux_sym_74 i t = D i / aux_decl_142 Y i i := fun i => by
    have a := div_pos (D2 i).1 (aux_sym_6643 i)
    have b := (div_lt_iff₀ (aux_sym_6643 i)).2 (D2 i).2
    rw [aux_sym_74, dif_pos i.2]
    simp only [t, Sum.elim_inr, if_true, Fin.eta]
    rw [aux_eq_lem_16363 (abs_lt.2 ⟨by linarith, by linarith⟩)]
    ring
  have e : ∀ k ≤ g, aux_sym_2758 k t = (D k)⁻¹ := fun k hk => by
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      rw [aux_eq_lem_1942, ih (Nat.le_of_succ_le hk), r ⟨k, hk⟩, D1 ⟨k, hk⟩, div_eq_mul_inv, inv_mul_cancel_left₀ (D2 ⟨k, hk⟩).1.ne']
  have e1 : ∀ i, aux_sym_4684 i t = aux_decl_142 Y i i := fun i => by rw [aux_sym_4684, e _ i.2, inv_inv, D1]
  have e2 : ∀ i j, i ≤ j → aux_sym_344 i j t = aux_decl_142 Y i j / aux_decl_142 Y i i := fun i j hij => by
    rcases hij.eq_or_lt with rfl | l
    · rw [div_self (aux_sym_6643 i).ne']; exact (aux_sym_3790 t).one i
    · rw [aux_sym_344, dif_pos l]
      simp only [t, Sum.elim_inr, if_neg l.ne]
      refine aux_eq_lem_16363 ?_
      have a := abs_sub_abs_le_abs_sub (aux_decl_142 Y i j) (d i * ν i j)
      rw [abs_mul, abs_of_pos (d0 i)] at a
      rw [abs_div, abs_of_pos (aux_sym_6643 i), div_lt_one (aux_sym_6643 i)]
      linarith [h i j hij, (w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (aux_sym_6544 i j l) (d0 i).le]
  refine ⟨t, fun p => aux_eq_lem_16363 (hX p), e1, fun i j hij => ?_⟩
  rw [aux_sym_3429, sum_eq_lem_295 (aux_sym_3790 t), e1, e2 i j hij, mul_div_cancel₀ _ (aux_sym_6643 i).ne', aux_eq_lem_5894, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Iio.1 hk).le
  rw [e1, e2 k i hk, e2 k j (hk.trans hij), mul_div_cancel₀ _ (aux_sym_6643 k).ne', mul_div_assoc]

theorem eq_zero_of_deriv_lem_2 {a b : ℝ} (h : HasDerivAt (fun s : ℝ => aux_sym_5344 (a + s * b)) 0 0) : b = 0 := by
  have k := ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).arctan.const_mul (2 / π)).unique h
  have p : (2 / π) * (1 / (1 + (a + id 0 * b) ^ 2)) ≠ 0 := by positivity
  exact (mul_eq_zero.1 (by linarith : (2 / π) * (1 / (1 + (a + id 0 * b) ^ 2)) * b = 0)).resolve_left p

def aux_sym_5249 (t ξ : AuxStruct232 g → ℝ) (f : aux_sym_6047 (AuxStruct232 g)) : Prop := HasDerivAt (fun s : ℝ => f (t + s • ξ)) 0 0

theorem eq_zero_of_deriv_lem {t ξ : AuxStruct232 g → ℝ} (h : ∀ p, HasDerivAt (fun s : ℝ => aux_sym_178 (t + s • ξ) p) 0 0) : ξ = 0 := by
  have mul : ∀ {f f'}, aux_sym_5249 t ξ f → aux_sym_5249 t ξ f' → aux_sym_5249 t ξ fun x => f x * f' x := fun a b => (HasDerivAt.mul a b).congr_deriv (by simp)
  have inv : ∀ {f}, aux_sym_5249 t ξ f → (∀ x, f x ≠ 0) → aux_sym_5249 t ξ fun x => (f x)⁻¹ := fun a b => (HasDerivAt.inv a (b _)).congr_deriv (by simp)
  have y : ∀ i j, i ≤ j → aux_sym_5249 t ξ (aux_sym_3429 i j) := fun i j l => by
    simpa [aux_sym_5249, aux_sym_178, Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (h ⟨(i, j), l⟩)
  have k : ∀ i, aux_sym_5249 t ξ (aux_sym_4684 i) ∧ ∀ j, i ≤ j → aux_sym_5249 t ξ (aux_sym_344 i j) := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
    have a : ∀ j, i ≤ j → aux_sym_5249 t ξ fun x => aux_sym_4684 i x * aux_sym_344 i j x := fun j l => by
      have e : (fun x => aux_sym_4684 i x * aux_sym_344 i j x) = fun x => aux_sym_3429 i j x - ∑ k ∈ Iio i, aux_sym_4684 k x * aux_sym_344 k i x * aux_sym_344 k j x :=
        funext fun x => by rw [aux_sym_3429, sum_eq_lem_295 (aux_sym_3790 x), add_sub_cancel_right]
      rw [e]
      have m : ∀ k ∈ Iio i, aux_sym_5249 t ξ fun x => aux_sym_4684 k x * aux_sym_344 k i x * aux_sym_344 k j x := fun k hk =>
        have hk := mem_Iio.1 hk
        mul (mul (ih k hk).1 ((ih k hk).2 i hk.le)) ((ih k hk).2 j (hk.le.trans l))
      exact (HasDerivAt.fun_sub (y i j l) (HasDerivAt.fun_sum m)).congr_deriv (by simp)
    have b : aux_sym_5249 t ξ (aux_sym_4684 i) := by simpa only [(aux_sym_3790 _).one, mul_one] using a i le_rfl
    exact ⟨b, fun j l => by
      simpa only [inv_mul_cancel_left₀ ((aux_sym_10741 _).pos i).ne'] using mul (inv b fun x => ((aux_sym_10741 x).pos i).ne') (a j l)⟩
  have e : ∀ n ≤ g, aux_sym_5249 t ξ (aux_sym_2758 n) := fun n hn => by
    cases n with
    | zero => exact hasDerivAt_const _ (1 : ℝ)
    | succ n => simpa only [aux_sym_4684, inv_inv] using inv (k ⟨n, hn⟩).1 fun x => ((aux_sym_10741 x).pos _).ne'
  funext l
  rcases l with p | ⟨⟨i, j⟩, hij⟩
  · exact eq_zero_of_deriv_lem_2 (a := t (.inl p)) (by
      simpa [aux_sym_178, aux_sym_4166, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h p))
  rcases hij.eq_or_lt with q | l
  · obtain rfl : i = j := q
    have r := mul (inv (e i i.2.le) fun x => (aux_lt_lem_476 _ x).ne') (e (i + 1) i.2)
    simp only [aux_eq_lem_1942, inv_mul_cancel_left₀ (aux_lt_lem_476 _ _).ne', aux_sym_74, dif_pos i.2] at r
    exact eq_zero_of_deriv_lem_2 (a := t (.inr ⟨(i, i), hij⟩)) (by simpa using (HasDerivAt.sub_const 2 r).const_mul (1 / 2 : ℝ))
  · have r := (k i).2 j hij
    rw [aux_sym_344, dif_pos (show i < j from l)] at r
    exact eq_zero_of_deriv_lem_2 r

end aux_sym_3620.AuxNs931
