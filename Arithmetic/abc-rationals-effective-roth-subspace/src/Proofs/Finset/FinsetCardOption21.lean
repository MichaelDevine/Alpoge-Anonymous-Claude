module

public import Proofs.Finset.FinsetCardOption30

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5553
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s s' : ℕ} {J AuxStruct224 T T' ι : Type} [Fintype J] [Fintype AuxStruct224] [Fintype T] [Fintype T']
  {A : AuxNs4452 x w} {aux_sym_9593 : auxDef_8004 J AuxStruct224 T x w} (aux_sym_4369 : AuxStruct224 ↪ T) (em : aux_sym_7954 x ↪ Fin w) (e : (Option (aux_sym_5734 x) ⊕ aux_sym_2821 x) ⊕ T ↪ T')

lemma aux_lem_20592 (r : Bool × aux_sym_5109 x w → ι) : aux_sym_5976 (x * w) fun z : ι → F => aux_sym_7938 fun q => z (r q) := by
  simpa [aux_sym_7938] using card_lem_107 fun k : aux_sym_5109 x w => aux_sym_8141 (.aux_sym_353 (r (false, k))) (.aux_sym_353 (r (true, k))) (.aux_sym_353 (r (true, k)))
    fun a b _ => a = b

lemma card_lem_160 (hA : ∀ b, aux_sym_5976 s (A b)) (c : Bool ⊕ AuxStruct224 → ι) (u : aux_sym_604 x w → ι) (σ : AuxStruct242 x w → ι) (y : aux_sym_5109 x w → ι)
    (t : Bool × aux_sym_5109 x w → ι) : aux_sym_5976 (200 * (s + x * w + card (aux_sym_604 x w) + card (AuxStruct242 x w))) fun z : ι → F =>
      aux_decl_26 A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k)) fun k => z (t k) := by
  have : Nonempty ι := ⟨c (.inl true)⟩
  have a : ∀ b, aux_sym_5976 s fun z : ι → F => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) := fun b =>
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact .aux_sym_353 _)
  exact aux_lem_18852 (aux_eq_lem_4352 (.aux_sym_353 _) (aux_eq_lem_4352 (.aux_sym_353 _) (a _) ((a _).mul (aux_lem_20592 t)))
    ((aux_lem_26413 (card_eq_lem_35 (fun _ => .aux_sym_353 _) fun _ => .const _) (card_eq_lem_35 (fun _ => .aux_sym_353 _) fun _ => .const _)).mul (aux_lem_20592 t)))
    (by omega)

lemma card_eq_lem_149 {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    aux_sym_5976 (card Q) fun z => aux_sym_294 ((fun q => z (f q)) = g z) := by
  refine (card_lem_107 (s := 1) (p := fun q z => z (f q) = g z q) fun q => ?_).mono (by simp)
    fun z => aux_eq_lem_4920 funext_iff.symm
  rcases h q with h | ⟨a, b, h⟩ <;> simp only [h]
  exacts [aux_sym_8141 (.aux_sym_353 (f q)) (.aux_sym_353 (f q)) (.aux_sym_353 (f q)) fun a _ _ => a = 0,
    aux_sym_8141 (.aux_sym_353 (f q)) (.aux_sym_353 a) (.aux_sym_353 b) fun a b c => a = b * c]

lemma card_lem_48 (hA : ∀ b, aux_sym_5976 s (A b)) (hL : ∀ κ, aux_sym_5976 s' (aux_sym_9593 κ)) :
    aux_sym_5976 (card (Bool × aux_sym_6424 J x) + (card (Bool × aux_sym_6424 J x) +
      (card J * (200 * (s + x * w + card (aux_sym_604 x w) + card (AuxStruct242 x w))) + card (aux_sym_2821 x) * s'))) (aux_sym_2217 A aux_sym_9593) := by
  refine (card_eq_lem_149 _ ?_).mul ((card_eq_lem_149 (ι := aux_sym_1357 J AuxStruct224 T x w) (fun q => .inl (.inr (.inr q))) ?_).mul
    ((card_prod_lem_3 fun j => card_lem_160 (ι := aux_sym_1357 J AuxStruct224 T x w) hA (fun k => .inl (.inl (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inr k)))) (fun k => .inl (.inl (.inl (j, .inr k))))
      fun q => .inl (.inl (.inr (q.1, j, q.2)))).mul (card_prod_lem_3 fun κ : aux_sym_2821 x => (hL κ.2).comp ?_)))
  · rintro ⟨b, j | r⟩
    exacts [.inl fun _ => rfl, .inr ⟨_, _, fun _ => rfl⟩]
  · rintro ⟨b, j | r⟩
    exacts [.inr ⟨_, _, fun _ => rfl⟩, .inl fun _ => rfl]
  · rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact .aux_sym_353 _

lemma card_le_lem_421 (hA : ∀ b y, AuxNs6840 i (i + 1) (A b y) ∧ aux_sym_2804 D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, AuxNs6840 (i + 1) (i + 1 + 1) (aux_sym_9593 κ y) ∧ aux_sym_2804 D (aux_sym_9593 κ y) ≤ 2 ^ s') (z : aux_sym_1357 J AuxStruct224 T x w → F) :
    AuxNs6840 i (i + 2) (aux_sym_2217 A aux_sym_9593 z) ∧ aux_sym_2804 D (aux_sym_2217 A aux_sym_9593 z) ≤ 2 ^ (card J * (2 * s) + card (aux_sym_2821 x) * s') := by
  refine ⟨(AuxNs5954.aux_sym_294 _).aux_sym_2.mul ((AuxNs5954.aux_sym_294 _).aux_sym_2.mul (((card_le_lem_343 hA _ _).1.mono le_rfl (by omega)).mul
    (AuxNs6840.aux_decl_100 fun κ _ => (hL ..).1.mono (by omega) le_rfl))), ?_⟩
  rw [aux_sym_2217, mul_comm, aux_sym_7427, mul_comm (aux_sym_294 _), pow_add]
  exact aux_le_lem_1760 (aux_le_lem_1760 (aux_le_lem_1846.trans (mul_le_mul (card_le_lem_343 hA _ _).2 (card_prod_le_lem_7 fun κ => (hL ..).2)
    (aux_sym_6881 ..) (by positivity))) _) _

lemma aux_lem_3670 (q : aux_sym_733 J x × ((Bool ⊕ T') ⊕ Fin w)) : aux_sym_9419 fun z : aux_sym_1357 J AuxStruct224 T x w → F => aux_sym_74 aux_sym_4369 em e z q := by
  have : Nonempty (aux_sym_1357 J AuxStruct224 T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine aux_lem_21992 e _ ?_ q
  rintro ⟨⟨_ | r, j⟩ | κ, ((_ | _) | t) | t⟩ <;> first
    | exact .aux_sym_353 _
    | exact aux_sym_9419.aux_lem_459 (fun _ => .aux_sym_353 _) fun _ => .const _

end
end aux_sym_4249.AuxNs385.AuxNs5553
