import Proofs.NumberField.NumberFieldPlaceMvpoly82

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module NumberField AuxNs5946 MvPolynomial Height
open scoped Classical

namespace AuxNs5302

variable {E : Type} [Field E] {ι κ : Type} [Fintype ι] [Fintype κ]

def aux_decl_102 (x u : ι → E) (p : MvPolynomial ι ℤ) : E := ∑ l, u l * aeval x (pderiv l p)

theorem aux_eq_lem_11152 (x u : ι → E) (l : ι) : aux_decl_102 x u (X l) = u l := by
  simp [aux_decl_102, pderiv_X, Pi.single_apply, apply_ite]

theorem aux_lem_15392 (x u : ι → E) (p q : MvPolynomial ι ℤ) : aux_decl_102 x u (p + q) = aux_decl_102 x u p + aux_decl_102 x u q := by
  simp [aux_decl_102, mul_add, Finset.sum_add_distrib]

theorem aux_lem_4985 (x u : ι → E) (p q : MvPolynomial ι ℤ) : aux_decl_102 x u (p - q) = aux_decl_102 x u p - aux_decl_102 x u q := by
  simp [aux_decl_102, mul_sub, Finset.sum_sub_distrib]

theorem aux_lem_21298 (x u : ι → E) (p q : MvPolynomial ι ℤ) :
    aux_decl_102 x u (p * q) = aeval x p * aux_decl_102 x u q + aeval x q * aux_decl_102 x u p := by
  simp only [aux_decl_102, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem eq_of_mvpoly_lem_74 (x u : ι → E) (f : κ → ι) (p : MvPolynomial κ ℤ) : aux_decl_102 x u (rename f p) = aux_decl_102 (x ∘ f) (u ∘ f) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C]; simp only [aux_decl_102, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq => rw [map_add, aux_lem_15392, aux_lem_15392, hp, hq]
  | mul_X p i hp => rw [map_mul, rename_X, aux_lem_21298, aux_lem_21298, aux_eq_lem_11152, aux_eq_lem_11152, hp, aeval_rename, aeval_X, aeval_X]; rfl

theorem aux_sym_5152 [CharZero E] (v : AbsoluteValue E ℝ) (aux_sym_6589 : IsNonarchimedean v) (p : ℕ) (hp : p.Prime) (h : v p < 1)
    (ρ : ℚ) (hρ : padicNorm p ρ ≤ p) : v (p * ρ) ≤ 1 := by
  have := Fact.mk hp
  have hi : ∀ n : ℤ, v n ≤ 1 := fun n => aux_sym_6589.apply_intCast_le_one (by simp) (by simp) (by simp)
  have p0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have h1 : padicNorm p (p * ρ) ≤ 1 := by
    rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime, inv_mul_le_iff₀ p0, mul_one]; exact hρ
  have e : (p * ρ : E) = ((p * ρ : ℚ) : E) := by push_cast; rfl
  rw [e]
  generalize (p * ρ : ℚ) = τ at h1
  have h2 : ¬p ∣ τ.den := fun hd => by
    have h3 : ¬(p : ℤ) ∣ τ.num := fun hn => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes τ.reduced
      (Int.natCast_dvd.1 hn) hd)
    have h4 := (padicNorm.int_eq_one_iff (p := p) τ.num).2 h3
    have h5 := (padicNorm.nat_lt_one_iff (p := p) τ.den).2 hd
    rw [← Rat.mul_den_eq_num, padicNorm.mul] at h4
    have := padicNorm.nonneg (p := p) (τ.den : ℚ)
    nlinarith
  obtain ⟨a, c, hac⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 h2)
  have aux_sym_10106 : (a * p + c * τ.den : E) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → E) hac
  have h7 := aux_sym_6589 (a * p) (c * τ.den)
  rw [aux_sym_10106, map_one, map_mul, map_mul] at h7
  have h_step_21241 : 1 ≤ v τ.den := by
    rcases le_max_iff.1 h7 with h_step_256 | h_step_256
    · nlinarith [hi a, v.nonneg a, v.nonneg (p : E)]
    · nlinarith [hi c, v.nonneg c, v.nonneg (τ.den : E)]
  have h_step_256 : (τ * τ.den : E) = τ.num := by exact_mod_cast congrArg (Rat.cast : ℚ → E) (Rat.mul_den_eq_num τ)
  have h_step_42554 := hi τ.num
  rw [← h_step_256, map_mul] at h_step_42554
  nlinarith [v.nonneg (τ : E)]

theorem aux_sym_351 (v : AbsoluteValue E ℝ) (aux_sym_6589 : IsNonarchimedean v) {p ρ c y : E} (hp : v p < 1) (hρ : v (p * ρ) ≤ 1)
    (hy : v (y - c * ρ) ≤ 1) : (v c ≤ 1 → v (p * y) ≤ 1) ∧ (v c < 1 → v (p * y) < 1) := by
  have h := aux_sym_6589 (p * (y - c * ρ)) (c * (p * ρ))
  rw [show p * (y - c * ρ) + c * (p * ρ) = p * y by ring, map_mul v p (y - _), map_mul v c] at h
  have h1 : v p * v (y - c * ρ) < 1 := by nlinarith [v.nonneg p, v.nonneg (y - c * ρ)]
  have h2 : v c * v (p * ρ) ≤ v c := by nlinarith [v.nonneg c]
  exact ⟨fun hc => h.trans (max_le h1.le (h2.trans hc)), fun hc => h.trans_lt (max_lt h1 (h2.trans_lt hc))⟩

variable {s : ℕ} (b : Fin s → E)

def aux_sym_3635 (π : Fin s × Fin s) : E := if π.1 = π.2 then 1 else b π.1 - b π.2

abbrev aux_sym_6119 (s : ℕ) : Type := Fin s ⊕ (Fin s × Fin s) ⊕ (Fin s × Fin s × Fin s)

def aux_sym_283 : aux_sym_6119 s → E := Sum.elim b (Sum.elim (aux_sym_3635 b) fun τ => aux_sym_3635 b (τ.1, τ.2.1) / aux_sym_3635 b (τ.1, τ.2.2))

theorem aux_ne_zero_lem_575 (hb : Function.Injective b) (π : Fin s × Fin s) : aux_sym_3635 b π ≠ 0 := by
  unfold aux_sym_3635
  split_ifs with h
  · exact one_ne_zero
  · exact sub_ne_zero.2 fun h' => h (hb h')

theorem aux_sym_3047 [NumberField E] (d : ℕ) (hd : finrank ℚ E ≤ d) (l : aux_sym_6119 s) :
    logHeight₁ (aux_sym_283 b l) ≤ (2 * d + 4) * (∑ i, logHeight₁ (b i) + 1) := by
  have h0 : 0 ≤ ∑ i, logHeight₁ (b i) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h1 : ∀ i, logHeight₁ (b i) ≤ ∑ i, logHeight₁ (b i) := fun i =>
    Finset.single_le_sum (f := fun i => logHeight₁ (b i)) (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h2 : ∀ π, logHeight₁ (aux_sym_3635 b π) ≤ d + 2 * ∑ i, logHeight₁ (b i) := fun π => by
    unfold aux_sym_3635
    split_ifs
    · rw [logHeight₁_one]; positivity
    · have h3 := logHeight₁_sub_le (b π.1) (b π.2)
      have h4 : (totalWeight E : ℝ) ≤ d := by rw [totalWeight_eq_finrank]; exact_mod_cast hd
      have h5 : (totalWeight E : ℝ) * Real.log 2 ≤ d * 1 :=
        mul_le_mul h4 (by linarith [Real.log_le_sub_one_of_pos two_pos]) (Real.log_nonneg one_le_two) aux_sym_6653
      linarith [h1 π.1, h1 π.2]
  have aux_sym_10106 := mul_nonneg aux_sym_6653 h0
  rcases l with i | π | τ
  · have := h1 i
    simp only [aux_sym_283, Sum.elim_inl]; nlinarith
  · have := h2 π
    simp only [aux_sym_283, Sum.elim_inr, Sum.elim_inl]; nlinarith
  · have h7 := logHeight₁_mul_le (aux_sym_3635 b (τ.1, τ.2.1)) (aux_sym_3635 b (τ.1, τ.2.2))⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h7
    have := h2 (τ.1, τ.2.1)
    have := h2 (τ.1, τ.2.2)
    simp only [aux_sym_283, Sum.elim_inr]; nlinarith

end AuxNs5302

open AuxNs5302

theorem aux_lem_29468 : AuxNs5302 := by
  intro hD d s A ε hε
  have hc : (0 : ℝ) < (Fintype.card (aux_sym_6119 s) + 1) * (2 * d + 4) := by positivity
  obtain ⟨Z, aux_sym_5944, H⟩ := hD (aux_sym_6119 s) (A.image (rename .inl) ∪
    Finset.univ.image (fun π : Fin s × Fin s => X (.inr (.inl π)) - (X (.inl π.1) - X (.inl π.2))) ∪
    Finset.univ.image fun τ : Fin s × Fin s × Fin s =>
      X (.inr (.inr τ)) * X (.inr (.inl (τ.1, τ.2.2))) - X (.inr (.inl (τ.1, τ.2.1)))) (max d s) _ (div_pos hε hc)
  refine ⟨Z, aux_sym_5944, fun E _ _ b hd hb aux_sym_989 => ?_⟩
  have aux_sym_7270 := aux_ne_zero_lem_575 b hb
  obtain ⟨r, U, h1, h2, h3, h4, h5⟩ := H E (aux_sym_283 b) (hd.trans (le_max_left _ _)) (by
    rintro (i | π | τ)
    exacts [aux_sym_989 i, aux_sym_7270 π, div_ne_zero (aux_sym_7270 _) (aux_sym_7270 _)])
  have e1 : ∀ a (π : Fin s × Fin s), π.1 ≠ π.2 →
      aux_sym_326 b (fun i => U a (.inl i)) π = U a (.inr (.inl π)) / aux_sym_283 b (.inr (.inl π)) := fun a π hπ => by
    have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ π))))
      (by simp [aux_sym_283, aux_sym_3635, hπ])
    change aux_decl_102 _ _ _ = 0 at this
    rw [aux_lem_4985, aux_lem_4985, aux_eq_lem_11152, aux_eq_lem_11152, aux_eq_lem_11152, sub_eq_zero] at this
    simp [aux_sym_326, this, aux_sym_283, aux_sym_3635, hπ]
  have e0 : ∀ a (π : Fin s × Fin s), π.1 = π.2 → aux_sym_326 b (fun i => U a (.inl i)) π = 0 := fun a π hπ => by
    simp [aux_sym_326, hπ]
  have e2 : ∀ a i j l, j ≠ i → l ≠ i → aux_sym_326 b (fun i => U a (.inl i)) (i, j) - aux_sym_326 b (fun i => U a (.inl i)) (i, l) =
      U a (.inr (.inr (i, j, l))) / aux_sym_283 b (.inr (.inr (i, j, l))) := fun a i j l hj hl => by
    have := h1 a _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j, l))))
      (by simp [aux_sym_283, aux_sym_7270])
    change aux_decl_102 _ _ _ = 0 at this
    rw [aux_lem_4985, aux_lem_21298, aux_eq_lem_11152, aux_eq_lem_11152, aux_eq_lem_11152, sub_eq_zero, aeval_X, aeval_X] at this
    rw [e1 a (i, j) hj.symm, e1 a (i, l) hl.symm, ← this]
    have := aux_sym_7270 (i, j)
    have := aux_sym_7270 (i, l)
    simp only [aux_sym_283, Sum.elim_inr, Sum.elim_inl]
    field_simp
    ring
  refine ⟨r, fun a i => U a (.inl i), ⟨fun a p hp h => ?_, fun n hn T => ?_⟩, fun φ i j h a => h3 φ (.inl i) (.inl j) h a,
    fun v a => ?_, fun w p hp hw => ?_⟩
  · have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
      (by rw [aeval_rename]; exact h)
    change aux_decl_102 _ _ _ = 0 at this
    rwa [eq_of_mvpoly_lem_74] at this
  · exact h2 n (hn.trans (le_max_right _ _)) (.inl ∘ T)
  · have h0 : 0 ≤ ∑ i, logHeight₁ (b i) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have aux_sym_10106 : ∀ l, v (U a l / aux_sym_283 b l) ≤ Real.exp (ε * (∑ i, logHeight₁ (b i) + 1)) := fun l => by
      refine (h4 v a l).trans (Real.exp_le_exp.2 ?_)
      have := Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => aux_sym_3047 b d hd l
      rw [nsmul_eq_mul, Finset.card_univ] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc]
      refine mul_le_mul_of_nonneg_left (this.trans ?_) hε.le
      have : (0 : ℝ) ≤ (2 * d + 4) * (∑ i, logHeight₁ (b i) + 1) := by positivity
      nlinarith
    refine ⟨fun i => aux_sym_10106 (.inl i), fun π => ?_⟩
    by_cases hπ : π.1 = π.2
    · rw [e0 a π hπ, map_zero]; positivity
    · rw [e1 a π hπ]; exact aux_sym_10106 _
  · obtain ⟨ρ, hρ, aux_sym_10106⟩ := h5 ⟨p, hp⟩
    clear H h1 h2 h3 h4 h5
    choose c hc1 aux_sym_514 hc3 using aux_sym_10106 w hw
    have aux_sym_6589 : IsNonarchimedean w.1 := w.add_le
    have h7 : ∀ a, w.1 (p * ρ a) ≤ 1 := fun a => aux_sym_5152 w.1 aux_sym_6589 p hp hw (ρ a) (hρ a)
    have h_step_21241 := fun a l => aux_sym_351 w.1 aux_sym_6589 hw (h7 a) (hc3 l a)
    have h_step_256 : ∀ a i, w.1 (p * U a (.inl i)) = w.1 (p * (U a (.inl i) / aux_sym_283 b (.inl i))) * w.1 (b i) := fun a i => by
      rw [← map_mul, mul_assoc]
      exact congrArg (fun y => w.1 (p * y)) (div_mul_cancel₀ _ (aux_sym_989 i)).symm
    refine ⟨⟨fun a => ρ a, fun π => if π.1 = π.2 then 0 else c (.inr (.inl π)), h7, fun π => ?_, fun a π => ?_⟩,
      fun a i => ?_, fun a i hi => ?_, fun a i j l hj hl h => ?_⟩
    · dsimp only
      split_ifs
      exacts [by simp, hc1 _]
    · dsimp only
      split_ifs with hπ
      · rw [e0 a π hπ]; simp
      · rw [e1 a π hπ]; exact hc3 _ a
    · exact (h_step_256 a i).trans_le (mul_le_of_le_one_left (w.1.nonneg _) ((h_step_21241 a _).1 (hc1 _)))
    · refine (h_step_256 a i).trans_lt ?_
      rw [show w.1 (b i) = 1 from hi, mul_one]
      exact (h_step_21241 a _).2 (aux_sym_514 (.inl i) hi)
    · rw [e2 a i j l hj hl]
      refine (h_step_21241 a _).2 (aux_sym_514 _ ?_)
      have := aux_sym_7270 (i, l)
      simp only [aux_sym_3635, hl.symm, if_false] at this
      simp only [aux_sym_283, Sum.elim_inr, aux_sym_3635, hj.symm, hl.symm, if_false, map_div₀, h]
      exact div_self (w.pos_iff.2 this).ne'

end aux_sym_5167.AuxNs6225.AuxNs9
