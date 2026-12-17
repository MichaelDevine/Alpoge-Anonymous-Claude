import Proofs.MvPolynomial.MvpolyComplexComputableDefs
import Proofs.Complex.ComplexComputable2

set_option autoImplicit false
namespace aux_sym_4970.AuxNs5714
open aux_sym_4970.AuxStruct245 aux_sym_4970.AuxStruct245.aux_decl_845

theorem eq_of_complex_lem_369 (t u : ℕ → ℂ) (n : ℕ) : aux_sym_4646 t u (2 * n + 1) = u n := by
  have a : ¬ (2 * n + 1) % 2 = 0 := by omega
  have b : (2 * n + 1) / 2 = n := by omega
  simp only [aux_sym_4646, a, b, ite_false]
variable {Γ : AuxStruct232} {P Q : Γ.α → Prop}
theorem aux_lem_16132 (h : aux_sym_4950 Γ P) (e : ∀ a, Q a ↔ P a) : aux_sym_4950 Γ Q := h.imp fun _ h => ⟨h.1, fun a => (e a).trans (h.2 a)⟩
theorem aux_lem_25644 (h : aux_sym_4950 Γ P) : aux_sym_4950 Γ fun a => ¬ P a := let ⟨_, g, e⟩ := h; ⟨_, Γ.L.not _ g, fun a => not_congr (e a)⟩
theorem aux_lem_20236 (h : aux_sym_4950 Γ P) (h' : aux_sym_4950 Γ Q) : aux_sym_4950 Γ fun a => P a ∧ Q a :=
  let ⟨_, g, e⟩ := h; let ⟨_, g', e'⟩ := h'; ⟨_, Γ.L.and _ _ g g', fun a => and_congr (e a) (e' a)⟩
variable {ι : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] (T : aux_sym_6522 Γ ι)
include T
theorem aux_lem_29157 (P : ∀ a, ι a → Prop) (h : aux_sym_4950 (Γ.aux_sym_9982 ι) fun z => P z.1 z.2) : aux_sym_4950 Γ fun a => ∀ i, P a i := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨R, g, e⟩ := h
  refine ⟨_, Γ.L.aux_sym_4440 _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.nat _ (hm.comp computable_lem_563 computable_lem_68)) (Γ.L.not _ g))) hb, fun a => ?_⟩
  simp only [Nat.unpair_pair, (H a).2]
  exact ⟨fun h n _ ⟨⟨i, z⟩, r⟩ => r (z ▸ (e ⟨a, i⟩).1 (h i)), fun h i => (e ⟨a, i⟩).2 (not_not.1 fun r => h _ ((H a).1 i) ⟨⟨i, rfl⟩, r⟩)⟩
theorem of_complex_lem_75 (P : ∀ a, (ι a → ℂ) → Prop) (h : aux_sym_4950 (Γ.aux_sym_5049 ι) fun z => P z.1 z.2) : aux_sym_4950 Γ fun a => ∀ x, P a x := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨R, g, e⟩ := h
  refine ⟨_, Γ.L.all _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.aux_sym_4440 _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.not _ (Γ.L.nat _ (hm.comp computable_lem_563 computable_lem_68)))
    (Γ.L.not _ (Γ.L.aux_sym_9758 _ id _ Γ.L.add Primrec.id computable_lem_496)))) hb) (Γ.L.not _ g))) hb, fun a => ?_⟩
  simp only [Nat.unpair_pair, (H a).2, Function.comp_apply, eq_of_complex_lem_369, left_eq_add]
  refine ⟨fun h u z ⟨z', r⟩ => r ?_, fun h x => (e ⟨a, x⟩).2 (not_not.1 fun r => h (Function.extend cd x 0) (fun n l => Function.extend_apply' _ _ _ ?_)
    ⟨fun n _ q => q.2 (Function.extend_apply' _ _ _ q.1), r⟩)⟩
  · rw [← aux_lem_10008 (inj (T := ι a)) u fun n q => (lt_or_ge n _).elim (fun l => not_not.1 fun y => z' n l ⟨q, y⟩) (z n)]
    exact (e ⟨a, _⟩).1 (h _)
  · rintro ⟨i, rfl⟩
    exact ((H a).1 i).not_ge l
theorem subst (P : ∀ a, (ι a → ℂ) → Prop) (h : aux_sym_4950 (Γ.aux_sym_5049 ι) fun z => P z.1 z.2) (x : ∀ a, ι a → ℂ) (hx : aux_sym_3583 Γ x) : aux_sym_4950 Γ fun a => P a (x a) := by
  have T' := T
  obtain ⟨b, m, hb, hm, H⟩ := T'
  obtain ⟨R, g, e⟩ := hx
  have q : aux_sym_4950 ((Γ.aux_sym_5049 ι).aux_sym_9982 fun z => ι z.1) fun w => w.1.2 w.2 = x w.1.1 w.2 := by
    refine ⟨_, Γ.L.aux_sym_9758 _ id _ g Primrec.id (computable_lem_42 hb), fun ⟨⟨a, y⟩, i⟩ => (e ⟨⟨a, i⟩, fun _ => y i⟩).trans (iff_of_eq (congrArg (R _) (funext fun j => ?_)))⟩
    show aux_sym_4646 (Γ.arr a) (Function.extend cd (fun _ : Unit => y i) 0) j = aux_sym_4646 (Γ.arr a) (Function.extend cd y 0) (aux_sym_1009 b ((Γ.enc a).pair (cd i)) j)
    rw [aux_sym_1009, Nat.unpair_pair]
    split_ifs with h1 h2
    · simp only [aux_sym_4646, h1, ite_true]
    · rw [eq_of_complex_lem_369, inj.extend_apply]
      simp only [aux_sym_4646, h1, h2, ite_false]
      exact (inj (T := Unit)).extend_apply _ _ ()
    · rw [eq_of_complex_lem_369, Function.extend_apply' _ _ _ fun ⟨i, z⟩ => ((H a).1 i).ne z]
      simp only [aux_sym_4646, h1, ite_false]
      exact Function.extend_apply' _ _ _ fun ⟨_, z⟩ => h2 z.symm
  have s := aux_lem_29157 (Γ := Γ.aux_sym_5049 ι) (ι := fun z => ι z.1) ⟨b, m, hb, hm, fun z => H z.1⟩ (fun z i => z.2 i = x z.1 i) q
  exact aux_lem_16132 (of_complex_lem_75 T (fun a y => ¬ ((∀ i, y i = x a i) ∧ ¬ P a y)) (aux_lem_25644 (aux_lem_20236 s (aux_lem_25644 h)))) fun a =>
    ⟨fun p y r => r.2 ((funext r.1 : y = x a).symm ▸ p), fun p => not_not.1 fun r => p _ ⟨fun _ => rfl, r⟩⟩
omit T

theorem aux_sym_8004 : aux_sym_4970.AuxStruct245.auxDef_1853 := ⟨fun _ _ _ h => ⟨aux_lem_25644 h, aux_lem_20236 h⟩, fun Γ _ ⟨q, hq, e⟩ => ⟨_, Γ.L.nat q hq, e⟩,
  fun _ _ _ _ T => ⟨aux_lem_29157 T, fun P h => ⟨of_complex_lem_75 T P h, subst T P h⟩⟩⟩
end aux_sym_4970.AuxNs5714
