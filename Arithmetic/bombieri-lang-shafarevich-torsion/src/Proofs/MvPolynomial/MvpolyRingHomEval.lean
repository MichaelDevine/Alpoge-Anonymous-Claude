import Proofs.MvPolynomial.MvpolyComplexComputable4
import Proofs.MvPolynomial.MvpolyIdealRingHom28
set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.AuxNs1567
open MvPolynomial PrimeSpectrum Topology Set
def aux_sym_287 {α : Type} [Zero α] {m : ℕ} (y : Fin m → α) (i : ℕ) : α := if h : i < m then y ⟨i, h⟩ else 0
theorem mvpoly_eval_eq_lem_38 {K : Type} [Field K] {m : ℕ} (e : ℕ → K) (y : Fin m → K) :
    (eval₂Hom (ev e) y).comp (ev (aux_sym_3428 (fun i => C (X i)) (aux_sym_287 X) : ℕ → MvPolynomial (Fin m) (MvPolynomial ℕ ℤ))) = ev (aux_sym_3428 e (aux_sym_287 y)) := by
  rw [aux_lem_20775]
  refine congrArg ev (_root_.funext fun n => ?_)
  simp only [Function.comp_apply, aux_sym_3428, aux_sym_287]
  split_ifs
  · rw [eval₂Hom_C, aux_lem_23598]
  · rw [eval₂Hom_X']
  · rw [map_zero]
theorem aux_sym_281 (φ : AuxStruct153) : ∀ n, ∃ s, IsConstructible s ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K), φ.aux_sym_305 K n e ↔ aux_sym_283 (ev e) ∈ s := by
  induction φ with
  | add => exact fun _ => ⟨_, aux_lem_6402 (X 0 + X 1 - X 2), fun K _ _ e => show e 0 + e 1 = e 2 ↔ ev e _ = 0 by rw [map_sub, map_add, aux_lem_23598, aux_lem_23598, aux_lem_23598, sub_eq_zero]⟩
  | mul => exact fun _ => ⟨_, aux_lem_6402 (X 0 * X 1 - X 2), fun K _ _ e => show e 0 * e 1 = e 2 ↔ ev e _ = 0 by rw [map_sub, map_mul, aux_lem_23598, aux_lem_23598, aux_lem_23598, sub_eq_zero]⟩
  | one => exact fun _ => ⟨_, aux_lem_6402 (X 0 - 1), fun K _ _ e => show e 0 = 1 ↔ ev e _ = 0 by rw [map_sub, map_one, aux_lem_23598, sub_eq_zero]⟩
  | not φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    exact ⟨sᶜ, hs.compl, fun K _ _ e => not_congr (h K e)⟩
  | and φ ψ ih ih' =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    obtain ⟨s', hs', h'⟩ := ih' n
    exact ⟨s ∩ s', hs.inter hs', fun K _ _ e => and_congr (h K e) (h' K e)⟩
  | ex φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    obtain ⟨T, rfl⟩ := aux_lem_22570 hs
    obtain ⟨m, hm⟩ := aux_sym_242 T
    refine ⟨_, mvpoly_ring_hom_lem_20 (comap_of_ring_hom_lem_5 (ev (aux_sym_3428 (fun i => C (X i)) (aux_sym_287 X) : ℕ → MvPolynomial (Fin m) (MvPolynomial ℕ ℤ))) hs), fun K _ _ e => ⟨fun ⟨e', h'⟩ => ?_, ?_⟩⟩
    · refine ⟨aux_sym_283 (eval₂Hom (ev e) fun i : Fin m => e' i), ?_, ?_⟩
      · rw [mem_preimage, comap_eq_of_ring_hom_lem_9, mvpoly_eval_eq_lem_38]
        refine hm K _ _ (fun i hi => ?_) ((h K _).1 h')
        have : i / 2 < m := (Nat.div_le_self i 2).trans_lt hi
        simp only [aux_sym_3428, aux_sym_287, this, dite_true]
      · rw [comap_eq_of_ring_hom_lem_9]
        exact congrArg aux_sym_283 (RingHom.ext fun r => eval₂Hom_C _ _ r)
    · rintro ⟨q, ⟨t, ht, h1, h2⟩, hq⟩
      obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_124 (ev e) q hq h2
      exact ⟨aux_sym_287 y, (h K _).2 ⟨t, ht, fun p hp => (RingHom.congr_fun (mvpoly_eval_eq_lem_38 e y) p).symm.trans (aux_sym_2778 _ (h1 p hp)), fun z => y2 ((RingHom.congr_fun (mvpoly_eval_eq_lem_38 e y) _).trans z)⟩⟩
  | all φ ih =>
    intro n
    choose s hs h using ih
    exact ⟨_, IsConstructible.biInter (finite_Iio n.unpair.2) fun i _ => hs (Nat.pair n.unpair.1 i), fun K _ _ e =>
      (forall₂_congr fun i _ => h _ K e).trans mem_iInter₂.symm⟩
  | aux_sym_9758 f r _ _ φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih (f n)
    refine ⟨_, comap_of_ring_hom_lem_5 (ev fun i => X (r n i)) hs, fun K _ _ e => (h K _).trans ?_⟩
    rw [mem_preimage, comap_eq_of_ring_hom_lem_9, aux_lem_20775, show (ev e ∘ fun i => X (r n i)) = fun i => e (r n i) from _root_.funext fun i => aux_lem_23598 e _]

theorem aux_sym_8398 : aux_sym_4970.aux_sym_8461 := fun φ n => by
  obtain ⟨s, hs, h⟩ := aux_sym_281 φ n
  obtain ⟨T, rfl⟩ := aux_lem_22570 hs
  exact ⟨T, h⟩
end aux_sym_4970.AuxNs1567
