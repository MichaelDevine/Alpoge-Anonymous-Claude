module
public import Proofs.NumberField.NumberFieldPlaceMvpoly14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open AuxNs2565 NumberField Height MvPolynomial Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs417

namespace AuxNs2475

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem aux_le_lem_5447 {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (h.2 b)
  rw [Function.iterate_succ_apply']
  exact h.1.1 (Function.id_le_iterate_of_id_le (aux_sym_5016 h.1) 98 b)

private theorem aux_lem_30828 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {H : MvPolynomial ι ℤ}
    (h : aux_sym_270 β m H) (hmn : m ≤ n) : aux_sym_270 β n H :=
  ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

private theorem log_le_lem_338 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

end AuxNs2475

open AuxNs2475 in
theorem aux_lem_26505 : AuxNs5556 := by
  intro h_step_16045 G G' hL hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ x v h0 aux_sym_6395 aux_sym_6589 h_step_25268
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have hB : S.AuxNs203 (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    h_step_16045 S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 n)) (fun d => by positivity)
      fun lead hlead => hN S lead n hlead hn hρ
  rcases hB F x v ⟨h0, aux_sym_6395, aux_sym_6589, h_step_25268⟩ with ⟨H, hH, hs, hx⟩ | hle
  · exact Or.inl ⟨H, hH, aux_lem_30828 hs (aux_le_lem_5447 hL n), hx⟩
  · refine Or.inr (hle.trans ?_)
    simp only [System.rhs, auxDef_4561]
    gcongr
    · exact log_le_lem_338 F
    · exact_mod_cast aux_le_lem_5447 hL _

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
