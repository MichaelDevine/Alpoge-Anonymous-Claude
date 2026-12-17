import Proofs.Matrix.MatrixSubmoduleLinearMapEq9

namespace aux_sym_1701

open Complex AuxNs2092 AuxNs2092.K
namespace MatrixComplexNs17

open aux_sym_6445 Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

noncomputable def Q (m : ℕ) (β : V n) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : aux_sym_6119 n m, ex (-2 * sym β (aux_sym_5846 (up c))) • S (up c) F

theorem aux_sym_5201 (hm : Even m) (hl : ∀ l, aux_sym_79 1 ((m : ℝ) • aux_sym_5846 l) F = F) {β : V n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = aux_sym_5846 u) (c c' : (n → ℤ) × (n → ℤ)) :
    ex (-2 * sym β (aux_sym_5846 (c + (m : ℤ) • c'))) • S (c + (m : ℤ) • c') F =
      ex (-2 * sym β (aux_sym_5846 c)) • S c F := by
  rw [aux_eq_lem_3535 hm hl]
  congr 1
  refine eq_of_complex_lem_13 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [aux_lem_8507, aux_eq_lem_10001, aux_eq_lem_11325, aux_eq_lem_9227, ← aux_eq_lem_6377, Int.cast_natCast, hu,
    aux_eq_lem_5543]
  push_cast
  ring

theorem aux_eq_lem_4855 [NeZero m] (h : aux_sym_4990 Ω) (hm : Even m) (hF : aux_sym_8435 Ω 1 F)
    (hl : ∀ l, aux_sym_79 1 ((m : ℝ) • aux_sym_5846 l) F = F) {β : V n} {u : (n → ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = aux_sym_5846 u) : ∃ c : ℂ, Q m β F = c • aux_sym_79 1 β (aux_sym_4578 Ω) := by
  have h₁ : aux_sym_8435 Ω 1 (Q m β F) := Finset.sum_induction _ _ (fun _ _ => aux_sym_8435.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.aux_sym_79 h _).smul _).smul _
  have h₂ : ∀ l, aux_sym_79 1 (aux_sym_5846 l) (Q m β F) =
      ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym β (aux_sym_5846 l)) • Q m β F := by
    intro l
    rw [Q, aux_lem_25693, ← sum_lem_243 (fun c => ex (-2 * sym β (aux_sym_5846 c)) • S c F) (aux_sym_5201 hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [aux_eq_lem_401, eq_of_complex_lem_657, smul_comm, smul_smul (ex (2 * _)), ← aux_lem_32162, aux_lem_8507, aux_eq_lem_11325]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.aux_lem_392 (h₁.aux_sym_79 h (-β)) fun l => by
    have e := congrArg (aux_sym_79 1 (-β)) (h₂ l)
    rw [eq_of_complex_lem_1000, aux_eq_lem_401, aux_eq_lem_401, aux_lem_5761, smul_comm, ← inv_smul_eq_iff₀ (aux_ne_zero_lem_866 _)] at e
    rw [← e, eq_of_complex_lem_1000, add_comm, smul_smul, aux_eq_lem_2536 (aux_sym_5846 l), aux_eq_lem_16444]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (aux_ne_zero_lem_866 _), ← aux_lem_32162]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← aux_eq_lem_401, ← hc, eq_of_complex_lem_1000, aux_eq_lem_16444, aux_eq_zero_lem_1624, add_neg_cancel, aux_eq_lem_9178]
  simp [aux_eq_lem_5043]

omit [Fintype n] [DecidableEq n] in
theorem aux_injective_lem_368 : Function.Injective (aux_sym_5846 (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem aux_lem_5275 {c c' : aux_sym_6119 n m} {l : (n → ℤ) × (n → ℤ)} (e : up c = up c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end MatrixComplexNs17

variable {κ N : ℕ} {σ : RingAut ℂ} {τ : ℂ}
end aux_sym_1701
