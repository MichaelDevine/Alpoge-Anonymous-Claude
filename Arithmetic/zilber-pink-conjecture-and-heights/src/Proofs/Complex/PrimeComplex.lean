import Proofs.General.AuxLemmas1644
import Proofs.NumberField.NumberFieldMvpolyRingHom17
import Proofs.General.AuxLemmas1684
import Proofs.Polynomial.PolyMatrixSubmonoid
import Proofs.General.AuxLemmas1470

set_option autoImplicit false
set_option exponentiation.threshold 999
noncomputable section
namespace aux_sym_4729.AuxNs5718
open aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_5162 aux_sym_4729.Y AuxNs3604
@[reducible] def aux_sym_3843 (R₀ : ℕ) : aux_sym_703 where
  F x := ack 6 (x + R₀)
  mono _ _ h := ack_mono_right 6 (Nat.add_le_add_right h _)
  le x := ack_mono_right 6 (x.le_add_right _)
  aux_sym_2446 a := ⟨(aux_sym_4729.C.AuxNs2430 · a), AuxNs6154.aux_lem_30790⟩
  aux_sym_3501 D := .aux_decl_157 fun R => aux_sym_10278.AuxNs363 D → ∃ c ≤ R, auxDef_4929 D c
  lc S D := .aux_decl_157 (AuxStruct101 S D)
  aux_sym_8942 _ _ _ := fun ⟨_, l, h⟩ => ⟨let ⟨_, _, h, _⟩ := h.env; h.2.1.trans l, aux_sym_9592 h.aux_sym_9820 l⟩
variable {R₀ R : ℕ}
theorem aux_sym_998 (j : ℕ) (h : R₀ ≤ R) : A j R₀ ≤ A j R := (ack_mono_right 6 : Monotone (ack 6)).iterate j h
theorem top {P : ℕ → Prop} (h : ∃ c ≤ R₀, P c) : letI := aux_sym_3843 R₀; aux_sym_2678 .top (aux_sym_326 1) aux_sym_10453 P :=
  letI := aux_sym_3843 R₀
  let ⟨c, a, b⟩ := h
  .intro c (b := ⟨fun R _ => (a.trans ((R₀.le_add_left R).trans (lt_ack_right 6 _).le)).trans (aux_lem_29977 (j := 1) (by decide) le_rfl)⟩) b
theorem aux_sym_265 (o : AuxNs372) (a : AuxNs4961.auxDef_150 R₀) : @aux_sym_10496 (aux_sym_3843 R₀) :=
  letI := aux_sym_3843 R₀
  { env := fun S D s => by
      obtain ⟨⟨g, c, ζ⟩, u, h⟩ := (aux_sym_671 (S := (aux_sym_9593 S D).aux_decl_400 (aux_sym_10453 D)) (k := aux_sym_326 1) (F := fun x => (aux_sym_10453 x.1).aux_decl_400 ((aux_sym_10453 x.2.1).aux_decl_400 (aux_sym_10453 x.2.2)))
        (P := fun x : AuxStruct292 D (S.C D) × ℕ × ℂ => IsAlgebraic ℚ x.2.2 ∧ ∀ (p : ℕ) [Fact p.Prime] (v : aux_sym_7836.AuxNs5604 p), x.2.1 < p → AuxNs2424.aux_sym_7783 v →
          v.σ x.2.2 = x.2.2 → ∃ e : aux_sym_6649 D (S.C D) p, e.v = v ∧ e.toAuxStruct292 = x.1) 0 (let ⟨g, c, ζ, h⟩ := aux_lem_31036 o S D s; ⟨(g, c, ζ), h⟩)
        fun R _ ⟨⟨R', l, i⟩, _⟩ => let ⟨g, ζ, u, v, w⟩ := i.env; let u := AuxNs6154.aux_lem_22901 u l
          ⟨(g, R', ζ), ⟨⟨u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, fun a => u.2.2.2.2.2.2 _ a.2⟩, l, aux_sym_9592 v l⟩, AuxNs6154.aux_lem_1861 v, w⟩).ex
      exact .intro g (b := ⟨fun R s => (u.le R s).1⟩) (.intro c (b := ⟨fun R s => (u.le R s).2.1⟩) (.intro ζ (b := ⟨fun R s => (u.le R s).2.2⟩) h))
    aux_sym_8430 := fun S D c => aux_sym_68 0 (aux_lem_29666 o S D c) fun _ _ ⟨⟨_, l, i⟩, _⟩ => (i.aux_sym_2442 c).1.imp fun _ h => ⟨h.1.trans l, h.2⟩
    aux_sym_7439 := fun D c => aux_sym_68 0 (aux_lem_14413 o D c) fun _ _ ⟨_, _, l, i⟩ => (i c).imp fun _ h => ⟨h.1.trans l, h.2⟩
    ch := top a.2.1
    hd := top a.2.2
    aux_sym_5827 := fun D C s K N g d J f => aux_sym_68 7 (aux_lem_23165 o D C s K N g d J f) fun R b ⟨c, t, u, v, w⟩ =>
      ⟨_, le_rfl, aux_sym_5827 (AuxNs4730.aux_sym_8060 aux_sym_4729.K.AuxNs366.aux_lem_6471) D C s K N g R f b c t d J u v w⟩
    gen := fun {D C} s {K N} g f ζ z => aux_lem_2540 5 (aux_sym_9049.gen (aux_lem_13425 o) g z) fun R b ⟨c, t, u, v⟩ =>
      let ⟨n, l, h⟩ := AuxNs4730.gen aux_sym_4729.K.AuxNs366.aux_decl_372 (AuxNs4730.aux_sym_8060 aux_sym_4729.K.AuxNs366.aux_lem_6471) D C s K N g R f b c t ζ u v; ⟨n, AuxNs4961.aux_sym_151 l, _, le_rfl, h⟩
    hb := fun S D s t => aux_sym_68 30 (aux_lem_11828 o S D s t) fun _ _ ⟨⟨R, l, i⟩, _⟩ => (aux_sym_9715 (aux_sym_1890 o) (aux_lem_9656 o) (aux_lem_3585 o)
      (aux_lem_11885 o) (aux_lem_6688 o) (aux_lem_27137 o) (aux_lem_33059 o) S D R s t i).imp fun _ h => ⟨h.1.trans (aux_sym_998 _ l), h.2⟩
    cn := aux_sym_8015.aux_lem_12209
    aux_sym_6407 := aux_sym_8015.aux_lem_4535 (aux_lem_12539 o) (aux_lem_10812 o) (aux_lem_32252 o) (aux_sym_8015.aux_sym_5612 (aux_lem_28048 o))
    ce := aux_sym_8015.aux_lem_9267 (aux_lem_12539 o) (aux_lem_10812 o) }
theorem aux_lem_28344 {h : ℕ} (b : aux_sym_6058 R) (e : h ≤ 99 := by decide) : letI := aux_sym_3843 R; aux_sym_8743 (aux_sym_326 h) R ≤ ack 8 R := by
  letI := aux_sym_3843 R
  have t : ∀ x, 2 ^ (x + 2) ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add, pow_add]; omega
  have a : ∀ k, aux_sym_8743 k R ≤ A (2 * k) R := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k i =>
      have := aux_le_lem_2368 k R
      have := @Nat.lt_two_pow_self (aux_sym_8743 k R)
      rw [aux_sym_8743, Function.iterate_succ_apply', mul_add, AuxNs4961.aux_eq_lem_3028, AuxNs4961.aux_eq_lem_3028]
      exact ack_mono_right 6 (le_trans (by rw [pow_add]; unfold aux_sym_8743 at *; omega) ((t _).trans (ack_le_ack (by decide) i)))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((by decide : 1 ≤ 65536).trans b)
  have c : aux_sym_326 h ≤ 2 ^ (r - 1) := ((Nat.pow_le_pow_left (show Nat.pow 10 100 ≤ 2 ^ 400 by decide) h).trans_eq (pow_mul 2 400 h).symm).trans
    (Nat.pow_le_pow_right two_pos (by unfold aux_sym_6058 at b; omega))
  have d := @Nat.lt_two_pow_self r
  have f : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right two_pos (r.sub_le 1)
  rw [ack_succ_succ 7]
  exact (a _).trans ((J.aux_le_lem_4610 6 _ _).trans (ack_mono_right 7 (le_trans (by rw [pow_add]; omega) ((t r).trans (ack_mono_left r (by decide))))))
theorem exit : auxDef_3123 := fun w S D R r₀ _ s i r2 l => by
  letI := aux_sym_3843 R
  have o : AuxNs372 := ⟨w.aux_sym_8275, w.ch⟩
  haveI := aux_sym_265 o i.abs
  have x : ((aux_sym_9593 S D).aux_decl_400 ((aux_sym_10453 D).aux_decl_400 (aux_sym_10453 r₀))).p R :=
    ⟨⟨R, le_rfl, i⟩, ⟨⟨R, le_rfl, let ⟨_, _, h, _⟩ := i.env; h.1⟩, R, le_rfl, fun c => (i.aux_sym_2442 c).2.1⟩, l⟩
  refine ⟨?_, fun t => ?_⟩
  · obtain ⟨c, h⟩ := (aux_lem_14334 o S D s r₀ r2).aux_sym_6542
    obtain ⟨c', a, h⟩ := h.aux_sym_249 x
    obtain ⟨ζ, b, h⟩ := h.aux_sym_249 x
    exact ⟨c, c', a.trans (aux_lem_28344 i.abs.1), ζ, aux_sym_9592 b (aux_lem_28344 i.abs.1), h⟩
  · obtain ⟨c, h⟩ := (aux_lem_17981 o S (aux_lem_32124 o) D s t r₀ r2).aux_sym_6542
    obtain ⟨c', a, h⟩ := h.aux_sym_249 x
    exact ⟨c, c', a.trans (aux_lem_28344 i.abs.1), h⟩
end aux_sym_4729.AuxNs5718
