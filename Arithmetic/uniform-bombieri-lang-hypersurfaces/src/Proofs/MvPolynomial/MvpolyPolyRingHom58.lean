import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.MvPolynomial.MvpolyPolyRingHomDefs
set_option autoImplicit false

namespace AuxNs2186.AuxNs540.W
open MvPolynomial AuxNs2186.AuxNs540.aux_sym_7730
open Fintype (card)

theorem aux_sym_9431 (lin : AuxNs2186.aux_sym_556) : AuxNs2186.W.auxDef_9964 := by
  refine ⟨fun n => 9 * ((n + 1) ^ (n + 1) * (n + 1) ^ (n + 1)), fun n => AuxNs2186.W.aux_sym_5701.mono (j := 4)
    (.mul .aux_sym_373 (.mul (.pow (.aux_decl_289 .aux_decl_256) (.aux_decl_289 .aux_decl_256)) (.pow (.aux_decl_289 .aux_decl_256) (.aux_decl_289 .aux_decl_256)))), fun n k _ _ _ τ ι ν _ _ _ N hc hN δ => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (n + 1) ^ (n + 1) := ⟨_, rfl⟩
  simp only [← hY]
  have aux_sym_3129 : n + 1 ≤ Y := hY ▸ Nat.le_self_pow n.succ_ne_zero _
  have aux_sym_2778 : ∀ d e, d ≤ n → e ≤ n → (d + 1) ^ e ≤ Y := fun d e a b =>
    hY ▸ (Nat.pow_le_pow_left (Nat.succ_le_succ a) e).trans (Nat.pow_le_pow_right n.succ_pos (b.trans n.le_succ))
  have aux_sym_2926 : ∀ t, (aux_sym_6682 t N).totalDegree ≤ n ∧ ∀ α, ((aux_sym_6682 t N).coeff α).totalDegree ≤ n := fun t => mvpoly_coeff_le_lem_48.aux_sym_5461 (by
    rintro (i | i | i)
    exacts [aux_sym_8599 i, aux_sym_6769 _ (totalDegree_X i).le, aux_sym_6769 _ ((totalDegree_C _).trans_le zero_le_one)]) hN
  have ev : ∀ t a z, eval₂ (eval z) a (aux_sym_6682 t N) = eval (Sum.elim a (Sum.elim z t)) N := fun t a z => (aux_sym_2598 a z _ N).trans
    (congrArg (eval · N) (funext (by rintro (i | i | i) <;> simp)))
  have dg : ∀ t (c : MvPolynomial ι k) P, c ≠ 0 → aux_sym_6682 t N = C c * P → ∀ α ∈ P.support,
      ∑ i ∈ α.support, α i ≤ n ∧ c.totalDegree + (P.coeff α).totalDegree ≤ n := fun t c P c0 e α m => by
    have u : (aux_sym_6682 t N).coeff α = c * P.coeff α := by rw [e, coeff_C_mul]
    refine ⟨(le_totalDegree (mem_support_iff.2 (u.trans_ne (mul_ne_zero c0 (mem_support_iff.1 m))))).trans (aux_sym_2926 t).1, ?_⟩
    rw [← totalDegree_mul_of_isDomain c0 (mem_support_iff.1 m), ← u]
    exact (aux_sym_2926 t).2 α
  by_cases hδ : δ ≤ n
  swap
  · obtain ⟨M, l, T, e, h1, h2⟩ := aux_sym_23 (k := k) (ν := ν) (V := Empty) (B := 9 * (Y * Y)) (by
      have := Nat.le_mul_self Y
      simp only [Fintype.card_sum, Fintype.card_eq_zero]
      omega) (fun _ : Unit => 1) fun _ => by simp
    refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ⟨fun ⟨w, h⟩ => absurd (h ()) (by simp), fun ⟨c, c0, P, p, u⟩ => absurd ?_ hδ⟩)⟩
    exact p.2 ▸ Finset.sup_le fun α m => (Nat.le_add_left _ _).trans (dg t c P c0 u α m).2
  obtain ⟨F, f1, f2⟩ := box ι n
  obtain ⟨F', h_step_34432, h_step_10618⟩ := box ι δ
  obtain ⟨G, g1, g2⟩ := box τ n
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_373 aux_sym_3129 (a := card ν) (b := card ι) (by omega) (by omega) (f1.trans (aux_sym_2778 _ _ le_rfl (by omega)))
    (h_step_34432.trans (aux_sym_2778 _ _ hδ (by omega))) (g1.trans (aux_sym_2778 _ _ le_rfl (by omega))) hδ
  obtain ⟨M, l, T, e, h1, h2⟩ := aux_lem_62 N F F' G hN (fun β => (f2 β).1) (fun β m => ((h_step_10618 β).1 m).trans hδ) (fun β => (g2 β).1) aux_sym_8407 aux_sym_6691
  refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ?_)⟩
  have e1 : ∀ (c : F → k) (P : G → F' → k), aux_sym_6682 t N = C (aux_decl_187 F c) * aux_decl_187 G (fun α => aux_decl_187 F' (P α)) ↔
      ∀ a z, eval (Sum.elim a (Sum.elim z t)) N = aux_decl_218 F c z * aux_decl_218 G (fun α => aux_decl_218 F' (P α) z) a := fun c P => by
    have u : ∀ a z, eval₂ (eval z) a (C (aux_decl_187 F c) * aux_decl_187 G fun α => aux_decl_187 F' (P α)) = aux_decl_218 F c z * aux_decl_218 G (fun α => aux_decl_218 F' (P α) z) a := fun a z => by
      rw [eval₂_mul, eval₂_C, aux_eq_lem_10785]
      exact congrArg₂ (· * aux_decl_218 G · a) (aux_eq_lem_10785 (RingHom.id k) c z) (funext fun α => aux_eq_lem_10785 (RingHom.id k) (P α) z)
    exact ⟨fun h a z => by rw [← ev, h, u], fun h => aux_lem_10768 fun a z => by rw [ev, h, u]⟩
  have e2 : ∀ P : G → F' → k, AuxNs5902 δ (aux_decl_187 G fun α => aux_decl_187 F' (P α)) ↔ ∃ (p q : ι → k) (A : G → Fin (δ + 1) → k) (w : G → k) (ρ : Fin δ → k),
      (∀ s, ∑ α, w α * aux_decl_218 F' (P α) (fun i => p i + q i * s) = s ^ δ + ∑ j, ρ j * s ^ j.1) ∧
        ∀ s, ∑ α, (∑ j, A α j * s ^ j.1) * aux_decl_218 F' (P α) (fun i => p i + q i * s) = 1 := fun P => by
    have d : ∀ α, ((aux_decl_187 G fun α => aux_decl_187 F' (P α)).coeff α).totalDegree ≤ δ := fun α => by
      by_cases m : α ∈ G
      · exact (congrArg totalDegree (aux_sym_7160 _ ⟨α, m⟩)).trans_le (mvpoly_le_of_sum_lem_3 _ fun β => (h_step_10618 β).1)
      · simp [aux_sym_6847 _ m]
    refine (lin k ι τ δ _).trans ((and_iff_right d).trans (exists₂_congr fun p q => (aux_sym_7314 (G := G)
      (fun α m => by_contra fun u => mem_support_iff.1 m (aux_sym_6847 _ u)) (fun α m => by rw [notMem_support_iff.1 m, map_zero]) fun α =>
        (aeval_natDegree_le _ (d α) _ (n := 1) fun i => by
          rw [add_comm]
          exact Polynomial.natDegree_linear_le).trans_eq (mul_one δ)).trans ?_))
    simp only [aux_sym_1783, aux_sym_7160, aux_eq_lem_10785, RingHom.id_apply]
  constructor
  · rintro ⟨c, u, P, p, q, A, w, ρ, a, b, h⟩
    refine ⟨aux_decl_187 F c, fun z => one_ne_zero (b.symm.trans (Finset.sum_eq_zero fun β _ => ?_)), _, (e2 P).2 ⟨p, q, A, w, ρ, h⟩, (e1 c P).2 a⟩
    rw [← aux_sym_7160 c β, z]
    simp
  · rintro ⟨c, c0, P, pr, u⟩
    have P0 : P ≠ 0 := fun z => not_isUnit_zero (pr.1 0 fun α => by simp [z])
    obtain ⟨α, m⟩ := support_nonempty.2 P0
    have s1 : c.support ⊆ F := fun β b => (f2 β).2 ((le_totalDegree b).trans ((Nat.le_add_right _ _).trans (dg t c P c0 u α m).2))
    have s2 : (aux_decl_187 G fun α => aux_decl_187 F' fun β => (P.coeff α).coeff β) = P :=
      (congrArg (aux_decl_187 G) (funext fun α => coeff_eq_of_mvpoly_lem_36 fun β b => (h_step_10618 β).2 ((le_totalDegree b).trans (((lin k ι τ δ P).1 pr).1 α)))).trans
        (coeff_eq_of_mvpoly_lem_36 fun α m => (g2 α).2 (dg t c P c0 u α m).1)
    obtain ⟨β, b⟩ := support_nonempty.2 c0
    obtain ⟨p, q, A, w, ρ, h⟩ := (e2 fun α β => (P.coeff α).coeff β).1 (s2.symm ▸ pr)
    classical
    refine ⟨fun β => c.coeff β, Pi.single ⟨β, s1 b⟩ (c.coeff β)⁻¹, _, p, q, A, w, ρ, (e1 _ _).1 (by rw [s2, coeff_eq_of_mvpoly_lem_36 s1, u]), ?_, h⟩
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact inv_mul_cancel₀ (mem_support_iff.1 b)

end AuxNs2186.AuxNs540.W
