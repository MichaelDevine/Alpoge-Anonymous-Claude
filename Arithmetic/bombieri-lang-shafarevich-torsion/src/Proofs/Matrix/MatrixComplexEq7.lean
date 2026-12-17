import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
set_option autoImplicit false

namespace aux_sym_3085.P.AuxNs3035
open AuxNs2092.K
open Matrix hiding vec
theorem aux_sym_10046 (x : Fin 4) : ∃ (y : Fin 4) (z : ℤ), -(((x : ℕ) : ℝ) / (4 : ℕ)) = ((y : ℕ) : ℝ) / (4 : ℕ) + z := by
  fin_cases x
  exacts [⟨0, 0, by norm_num⟩, ⟨3, -1, by norm_num⟩, ⟨2, -1, by norm_num⟩, ⟨1, -1, by norm_num⟩]
theorem aux_sym_191 {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} (s : aux_sym_4990 W) (b : aux_sym_6119 (Fin h) 4) :
    ∃ (b' : aux_sym_6119 (Fin h) 4) (t : ℚ), ∀ a, aux_sym_317 4 W (-a) b = ex t * aux_sym_317 4 W a b' := by
  choose y z c using aux_sym_10046
  let b' : aux_sym_6119 (Fin h) 4 := (y ∘ b.1, y ∘ b.2)
  let l : (Fin h → ℤ) × (Fin h → ℤ) := (z ∘ b.1, z ∘ b.2)
  have q : -aux_sym_283 b = aux_sym_283 b' + aux_sym_5846 l := Prod.ext (funext fun i => c _) (funext fun i => c _)
  obtain ⟨t, ht⟩ : ∃ t : ℚ, sym (aux_sym_5846 l) (aux_sym_283 b') = t :=
    ⟨(fun i => (l.1 i : ℚ)) ⬝ᵥ (aux_sym_1701.aux_sym_9366 b').2 - (fun i => (l.2 i : ℚ)) ⬝ᵥ (aux_sym_1701.aux_sym_9366 b').1, by simp [sym, aux_sym_5846, aux_sym_283, aux_sym_1701.aux_sym_9366, dotProduct]⟩
  refine ⟨b', (l.1 ⬝ᵥ l.2 : ℤ) - t, fun a => ?_⟩
  have k := congrFun (eq_of_complex_lem_1000 1 (aux_sym_283 b') (aux_sym_5846 l) (AuxNs2092.K.aux_sym_4578 W)) (((4 : ℕ) : ℝ) • a)
  rw [s.complex_eq_lem_402, ← q, ht] at k
  have e1 : aux_sym_317 4 W (-a) b = aux_sym_79 1 (-aux_sym_283 b) (AuxNs2092.K.aux_sym_4578 W) (((4 : ℕ) : ℝ) • a) := by
    have : sym (aux_sym_283 b) (-(((4 : ℕ) : ℝ) • a)) = sym (-aux_sym_283 b) (((4 : ℕ) : ℝ) • a) := by simp [sym]
    unfold aux_sym_317 aux_sym_79
    rw [smul_neg, this, ← aux_eq_lem_15567, neg_add, neg_neg]
  refine mul_left_cancel₀ (ne_zero_of_complex_lem_37 ((1 : ℝ) * ((t : ℝ) : ℂ))) ?_
  rw [e1, ← mul_assoc, ← eq_of_complex_lem_376, show ((1 : ℝ) * ((t : ℝ) : ℂ) + (((l.1 ⬝ᵥ l.2 : ℤ) - t : ℚ) : ℂ)) = ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) by
    rw [Rat.cast_sub, Rat.cast_intCast, Complex.ofReal_ratCast, Complex.ofReal_one]; ring, complex_eq_lem_177]
  refine k.symm.trans ?_
  simp only [aux_sym_317, aux_sym_79, Pi.smul_apply, smul_eq_mul]
  ring
theorem aux_sym_216 : auxDef_5044 fun x _ _ => ∃ J : Matrix _ _ Q, (∀ a, aux_sym_5591 (x (-a)) (J *ᵥ x a)) ∧ ∀ a, 2 • a = 0 → J *ᵥ x a = x a := by
  intro h e W c ε θ aux_sym_5355 T _ x τ ρ P
  choose σ t ht using AuxNs3035.aux_sym_191 aux_sym_5355.sg
  let J : Matrix (aux_sym_6119 (Fin h) 4) (aux_sym_6119 (Fin h) 4) Q := of fun b j => if j = σ b then ε (t b) else 0
  have aux_sym_5952 : ∀ y b, (J *ᵥ y) b = ε (t b) * y (σ b) := fun y b => by simp [J, mulVec, dotProduct]
  have ne : ∀ {v} {s : ℂ} {y}, aux_sym_317 4 W v = s • y → s ≠ 0 := fun {v s y} k z =>
    aux_sym_5355.sg.aux_ne_zero_lem_1108 (m := 4) (by decide) (by norm_num) v (by rw [k, z, zero_smul])
  have key : ∀ a v (s : ℂ), aux_sym_317 4 W v = s • (e ∘ x a) → ∀ b, aux_sym_317 4 W (-v) b = s * e ((J *ᵥ x a) b) := fun a v s k b => by
    rw [ht, k, aux_sym_5952, map_mul, aux_sym_5355.ex]
    simp only [Pi.smul_apply, Function.comp, smul_eq_mul]
    ring
  refine ⟨J, fun a => ?_, fun a a2 => ?_⟩ <;> obtain ⟨v, aux_sym_6589⟩ := QuotientAddGroup.mk_surjective (ρ a) <;>
    obtain ⟨s, k⟩ := P.val a v aux_sym_6589.symm
  · obtain ⟨s', k'⟩ := P.val (-a) (-v) (by rw [map_neg, ← aux_sym_6589]; rfl)
    have w : ∀ b, s' * e (x (-a) b) = s * e ((J *ᵥ x a) b) := fun b => (congrFun k' b).symm.trans (key a v s k b)
    obtain ⟨b, aux_sym_3389⟩ := Function.ne_iff.1 (aux_sym_5355.sg.aux_ne_zero_lem_1108 (m := 4) (by decide) (by norm_num) (-v))
    have aux_sym_8407 : s' * e (x (-a) b) ≠ 0 := fun z => aux_sym_3389 ((congrFun k' b).trans z)
    have aux_sym_6691 : (J *ᵥ x a) b ≠ 0 := fun z => aux_sym_8407 (by rw [w, z, map_zero, mul_zero])
    refine ⟨x (-a) b / (J *ᵥ x a) b, div_ne_zero (fun z => aux_sym_8407 (by rw [z, map_zero, mul_zero])) aux_sym_6691, funext fun i => e.injective
      (mul_left_cancel₀ (ne k') ?_)⟩
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, ← mul_assoc, ← mul_div_assoc, w, w, mul_div_cancel_right₀ _ ((map_ne_zero e).2 aux_sym_6691)]
  · have m : v + v ∈ aux_sym_2950.T.aux_sym_5109 h := (QuotientAddGroup.eq_zero_iff _).1 (by
      rw [QuotientAddGroup.mk_add, aux_sym_6589, ← map_add, ← two_nsmul, a2, map_zero])
    obtain ⟨l, hl⟩ : ∃ l, aux_sym_5846 l = v + v := AddSubgroup.closure_induction (fun _ m => m) ⟨0, by ext <;> simp [aux_sym_5846]⟩
      (by rintro _ _ - - ⟨l, rfl⟩ ⟨l', rfl⟩; exact ⟨l + l', by ext <;> simp [aux_sym_5846]⟩)
      (by rintro _ - ⟨l, rfl⟩; exact ⟨-l, by ext <;> simp [aux_sym_5846]⟩) m
    have w := aux_sym_5355.sg.aux_eq_lem_8871 (m := 4) (by decide) (-v) l
    have z : sym (-v) (v + v) = 0 := by simp [sym, dotProduct_comm v.1 v.2]
    rw [hl, neg_add_cancel_left, z, Complex.ofReal_zero, mul_zero, aux_eq_lem_5886, one_smul] at w
    exact funext fun b => e.injective (mul_left_cancel₀ (ne k) ((key a v s k b).symm.trans (congrFun (w.symm.trans k) b)))
end aux_sym_3085.P.AuxNs3035
