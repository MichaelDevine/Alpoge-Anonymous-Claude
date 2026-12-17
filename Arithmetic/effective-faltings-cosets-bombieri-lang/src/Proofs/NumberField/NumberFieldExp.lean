module
public import Proofs.NumberField.NumberFieldPlaceMvpoly87
public import Proofs.NumberField.NumberFieldMvpolyLog6
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 NumberField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs890.aux_sym_7242 Real

namespace aux_sym_9399

theorem aux_lem_24747 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {u : Fin P.n → P.K} (h : g ≤ g')
    (hu : AuxNs564 g P T u) : AuxNs564 g' P T u :=
  ⟨fun l => aux_sym_10705 h (hu.1 l), hu.2⟩

theorem aux_sym_7600 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {e s : ℕ} {t : Fin s → P.K}
    {b : P.K} (h : g ≤ g') (hr : auxDef_6837 g P T e t b) : auxDef_6837 g' P T e t b := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := hr
  exact ⟨aux_sym_9639 h h1, h2, h3.trans h, h4.trans h, fun j => aux_sym_10705 h (h5 j),
    aux_sym_10705 h aux_sym_10106, h7, h_step_21241⟩

theorem aux_lem_19923 {e e' : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : AuxStruct13 K F} (h : e ≤ e')
    (hz : auxDef_12161 e' y z) : auxDef_12161 e y z :=
  fun f hf => hz f (aux_sym_10705 h hf)

theorem eq_of_number_field_lem_2 (hP : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) {a b : ℕ}
    (hab : a ≤ b) (hb : w.bound (aux_decl_18 b) = 1) : w.bound (aux_decl_18 a) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hab
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hc
      exact absurd hc (Nat.factorial_pos b).ne'
    · exact h0
  have hfac : aux_decl_18 b = aux_decl_18 a * ⟨c, hcpos⟩ := PNat.eq (by simp only [aux_decl_18, PNat.mul_coe, PNat.mk_coe]; exact hc)
  obtain ⟨h1, hmul, -, -⟩ := (hP F).2.1 w (aux_decl_18 a) ⟨c, hcpos⟩
  have h2 := ((hP F).2.1 w ⟨c, hcpos⟩ 1).1
  rw [hfac, hmul] at hb
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

end aux_sym_9399

open aux_sym_9399 in
theorem aux_lem_11395 : aux_sym_9399 := by
  intro hP G G' aux_sym_5952 hR g L P T e s t b u _ hL hreg hu F _ _ z w hz hw ht hu1
  have hG := aux_sym_5952.1
  have h_step_40805 : ∀ j ≤ g, G^[j] g ≤ G' g := fun j hj =>
    (hG.aux_le_lem_5661 (hj.trans (hG.aux_sym_582 99 g))).trans (by simpa using aux_sym_5952.2 g)
  have key : ∀ j ≤ L, ∃ u', AuxNs564 (G^[j] g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
      (1 ≤ w (z.val b) * w (z.val (P.aux_sym_10671 u')) ^ e ∨
        exp (j * aux_sym_9762.aux_sym_4393 (.inr w)) * w (z.val (P.aux_sym_10671 u)) ≤ w (z.val (P.aux_sym_10671 u'))) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨u, hu, hu1, Or.inr (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, aux_sym_6589, hv1, aux_sym_6598⟩ := ih (by omega)
      have h_step_52986 : j + 1 ≤ g := hj.trans hL
      have hmono : G^[j] g ≤ G^[j + 1] g := hG.aux_sym_3857 (by omega) le_rfl
      rcases aux_sym_6598 with hstop | h_step_47766
      · exact ⟨v, aux_lem_24747 hmono aux_sym_6589, hv1, Or.inl hstop⟩
      · have h_step_26091 : G (G^[j] g) = G^[j + 1] g := (Function.iterate_succ_apply' G j g).symm
        have hle : G (G^[j] g) ≤ G' g := h_step_26091 ▸ h_step_40805 (j + 1) h_step_52986
        have h_step_9107 : g ≤ G^[j] g := hG.aux_sym_582 j g
        obtain ⟨v', hv', h_step_49380, aux_sym_10554⟩ := hR (G^[j] g) 1 P T e s t b v rfl (by omega)
          (aux_sym_7600 h_step_9107 hreg) aux_sym_6589 F z w (aux_lem_19923 hle hz)
          (eq_of_number_field_lem_2 hP _ hle hw) ht hv1
        refine ⟨v', h_step_26091 ▸ hv', h_step_49380, ?_⟩
        rcases aux_sym_10554 with h | h
        · exact Or.inl h
        · right
          calc exp (((j + 1 : ℕ) : ℝ) * aux_sym_9762.aux_sym_4393 (.inr w)) * w (z.val (P.aux_sym_10671 u))
              = exp (((1 : ℕ) : ℝ) * aux_sym_9762.aux_sym_4393 (.inr w)) *
                  (exp ((j : ℝ) * aux_sym_9762.aux_sym_4393 (.inr w)) * w (z.val (P.aux_sym_10671 u))) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
            _ ≤ exp (((1 : ℕ) : ℝ) * aux_sym_9762.aux_sym_4393 (.inr w)) * w (z.val (P.aux_sym_10671 v)) :=
                mul_le_mul_of_nonneg_left h_step_47766 (exp_pos _).le
            _ ≤ w (z.val (P.aux_sym_10671 v')) := h
  obtain ⟨u', hu', h_step_14437, aux_sym_6598⟩ := key L le_rfl
  exact ⟨u', aux_lem_24747 (h_step_40805 L hL) hu', h_step_14437, aux_sym_6598⟩

end aux_sym_5167.aux_sym_6159
