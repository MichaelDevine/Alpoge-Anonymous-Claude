import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.Complex.ComplexLogComputable

set_option autoImplicit false
namespace AuxNs2186.AuxNs4050
open aux_sym_4970.AuxStruct245
open aux_sym_4033.aux_sym_7037.AuxNs3231 (aux_sym_6833 pm)
open AuxNs1925 (aux_decl_340 eq_of_complex_lem_95 aux_lem_9425)
def aux_sym_4500 (n s : ℕ) (t : ℕ → ℂ) (b : ℕ) : Prop := Irreducible (aux_decl_339 (aux_decl_340 0 t (Fin s → Option (Fin (n + 1))))) → aux_sym_5292 b (aux_decl_339 (aux_decl_340 0 t (Fin s → Option (Fin (n + 1)))))
def aux_sym_491 (c : ℕ) : (ℕ → ℂ) → ℕ → Prop := aux_sym_4500 c.unpair.1 c.unpair.2
theorem aux_eq_lem_3710 (n s : ℕ) : aux_sym_491 (n.pair s) = aux_sym_4500 n s := by simp only [aux_sym_491, Nat.unpair_pair]
theorem aux_sym_10730 (K : AuxStruct41) {Γ : AuxStruct232} {n : Γ.α → ℕ} (h : aux_sym_4937 Γ n) : aux_sym_6522 Γ fun a => Fin (n a) := (K.aux_sym_7902 Γ (fun _ => Unit) (fun _ => Unit) n).2.1 h
theorem aux_lem_28797 (K : AuxStruct41) (aux_sym_5923 : mvpolyComplexDef_24) (Γ : AuxStruct232) {c b : Γ.α → ℕ} (hc : aux_sym_4937 Γ c) (hb : aux_sym_4937 Γ b) : aux_sym_4950 Γ fun a => aux_sym_491 (c a) (Γ.arr a) (b a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have aux_sym_8753 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have n : aux_sym_4937 Γ fun a => (c a).unpair.1 := aux_sym_6833 u1 hc
  have s : aux_sym_4937 Γ fun a => (c a).unpair.2 := aux_sym_6833 aux_sym_8753 hc
  have n1 : aux_sym_4937 Γ fun a => (c a).unpair.1 + 1 := aux_sym_6833 (g := fun e => e + 1) Primrec.succ n
  have p := ((K.aux_sym_5331 Γ _ (aux_sym_10730 K n1)).1 _ s).2.1 _ (aux_lem_9425 K Γ 0 _)
  have a := aux_sym_5923 Γ b _ _ hb n p
  exact a
theorem aux_lem_29783 (log : aux_sym_4970.AuxStruct245.auxDef_13449) (aux_sym_6199 : aux_sym_4970.AuxStruct245.AuxStruct41) (aux_sym_2551 : aux_sym_4970.AuxStruct245.complexComputableDef_2) : AuxNs2186.auxDef_12126 := by
  intro rc aux_sym_5923
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : aux_sym_4937 (((top L).aux_sym_9982 fun _ => ℕ).aux_sym_9982 fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := aux_lem_28797 aux_sym_6199 aux_sym_5923 _ k (aux_sym_6199.mor ((top L).aux_sym_9982 fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (aux_sym_6199.bdd ((top L).aux_sym_9982 fun _ => ℕ) (fun _ => Unit) (aux_sym_6199.aux_sym_7902 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (aux_sym_6199.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => aux_sym_491 z.1.1 z.1.2 b) f
  have co : ∀ n s t, ∃ b, aux_sym_4500 n s t b := fun n s t => by
    by_contra z
    exact z ⟨0, fun h => (z ((rc n _ h).imp fun _ q _ => q)).elim⟩
  obtain ⟨G, c, h⟩ := aux_sym_2551 L (fun a M => ∃ b ≤ M, aux_sym_491 a.1 a.2 b) (fun e => e.pair e) (Primrec₂.natPair.comp Primrec.id Primrec.id) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun s n l P d i => ?_⟩
  have cs : ∀ m : ℕ, aux_sym_4937 (top L) fun _ => m := fun m => ⟨fun _ => m, Primrec.const m, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := (((aux_sym_6199.aux_sym_5331 (top L) _ (aux_sym_10730 aux_sym_6199 (cs (n + 1)))).1 _ (cs s)).1 (0, 0) P).1 d
  obtain ⟨W, aux_sym_6643⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend aux_decl_845.cd x 0 := ⟨fun _ => _, rfl⟩
  obtain ⟨b, lb, q⟩ := h s (n.pair s, fun n => W n.unpair.1 n.unpair.2) (pm l le_rfl)
  have q' : aux_sym_491 (n.pair s) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [aux_eq_lem_3710, aux_sym_4500, eq_of_complex_lem_95 W 0 x aux_sym_6643] at q'
  exact ⟨b, lb, q' i⟩
end AuxNs2186.AuxNs4050
