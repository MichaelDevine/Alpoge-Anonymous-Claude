import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.Complex.ComplexComputable4
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs1925
open aux_sym_4970.AuxStruct245
open aux_sym_4033.aux_sym_7037.AuxNs3231 (aux_sym_6833 pm)

def aux_decl_340 (k : ℕ) (t : ℕ → ℂ) (T : Type) [aux_decl_845 T] (i : T) : ℂ := t (k.pair (aux_decl_845.cd i))
def complexOptionDef (R : ℕ → ℕ → ℕ) (m C N s r : ℕ) (t : ℕ → ℂ) (n : ℕ) : Prop :=
  aux_sym_10496 m (aux_decl_340 0 t (Fin C)) (aux_decl_340 2 t (Fin N)) (aux_decl_340 3 t (Fin s ⊕ Fin r)) (aux_decl_340 4 t (Option (Fin r))) →
    AuxStruct21 R n m (aux_decl_340 0 t (Fin C)) (aux_decl_340 1 t ℕ) (aux_decl_340 2 t (Fin N)) (aux_decl_340 3 t (Fin s ⊕ Fin r)) (aux_decl_340 4 t (Option (Fin r)))
def aux_sym_10966 (R : ℕ → ℕ → ℕ) (c : ℕ) : (ℕ → ℂ) → ℕ → Prop :=
  complexOptionDef R c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2
theorem aux_eq_lem_15646 (R : ℕ → ℕ → ℕ) (m C N s r : ℕ) : aux_sym_10966 R (m.pair (C.pair (N.pair (s.pair r)))) = complexOptionDef R m C N s r := by
  simp only [aux_sym_10966, Nat.unpair_pair]
theorem eq_of_complex_lem_95 (W : ℕ → ℕ → ℂ) (k : ℕ) {T : Type} [aux_decl_845 T] (x : T → ℂ) (h : W k = Function.extend aux_decl_845.cd x 0) : aux_decl_340 k (fun n => W n.unpair.1 n.unpair.2) T = x :=
  _root_.funext fun i => by
    simp only [aux_decl_340, Nat.unpair_pair]
    rw [h]
    exact aux_decl_845.inj.extend_apply x 0 i
theorem aux_lem_9425 (K : AuxStruct41) (Γ : AuxStruct232) (k : ℕ) (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)] : aux_sym_3583 Γ fun a => aux_decl_340 k (Γ.arr a) (ι a) := by
  have i : aux_sym_4937 (Γ.aux_sym_9982 ι) fun z => aux_decl_845.cd z.2 := (K.mor Γ ι).2.2.2.1
  have j := aux_sym_6833 (g := fun e => k.pair e) (Primrec₂.natPair.comp (Primrec.const k) Primrec.id) i
  have a := K.aux_sym_8752.2.2.1 (Γ.aux_sym_9982 ι) _ j
  exact a
theorem of_computable_lem_9 (K : AuxStruct41) (aux_sym_7471 : complexComputableDef) {R : ℕ → ℕ → ℕ} (hR : Primrec₂ R) (Γ : AuxStruct232) {c n : Γ.α → ℕ} (hc : aux_sym_4937 Γ c) (hn : aux_sym_4937 Γ n) : aux_sym_4950 Γ fun a => aux_sym_10966 R (c a) (Γ.arr a) (n a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have aux_sym_8753 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have c1 := aux_sym_6833 aux_sym_8753 hc
  have c2 := aux_sym_6833 aux_sym_8753 c1
  have aux_sym_10146 := aux_sym_6833 aux_sym_8753 c2
  have a := aux_sym_7471 Γ R n _ _ _ _ _ _ _ _ _ _ hR hn (aux_sym_6833 u1 hc) (aux_sym_6833 u1 c1) (aux_sym_6833 u1 c2) (aux_sym_6833 u1 aux_sym_10146) (aux_sym_6833 aux_sym_8753 aux_sym_10146) (aux_lem_9425 K Γ 0 _) (aux_lem_9425 K Γ 1 fun _ => ℕ) (aux_lem_9425 K Γ 2 _) (aux_lem_9425 K Γ 3 _) (aux_lem_9425 K Γ 4 _)
  exact a

theorem of_log_lem_12 (log : aux_sym_4970.AuxStruct245.auxDef_13449) (aux_sym_6199 : aux_sym_4970.AuxStruct245.AuxStruct41) (aux_sym_2551 : aux_sym_4970.AuxStruct245.complexComputableDef_2) (aux_sym_7471 : AuxNs2186.complexComputableDef) : AuxNs2186.auxDef_13119 := by
  intro qc E R kl
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : aux_sym_4937 (((top L).aux_sym_9982 fun _ => ℕ).aux_sym_9982 fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := of_computable_lem_9 aux_sym_6199 aux_sym_7471 kl.1 _ k (aux_sym_6199.mor ((top L).aux_sym_9982 fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (aux_sym_6199.bdd ((top L).aux_sym_9982 fun _ => ℕ) (fun _ => Unit) (aux_sym_6199.aux_sym_7902 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (aux_sym_6199.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => aux_sym_10966 R z.1.1 z.1.2 b) f
  have p : ∀ {v : ℕ → ℕ}, Primrec v → Primrec fun e : ℕ => e.pair (v e) := fun h => Primrec₂.natPair.comp Primrec.id h
  have co : ∀ m C N s r t, ∃ n, complexOptionDef R m C N s r t n := fun m C N s r t => by
    by_contra z
    exact z ⟨0, fun h => (z ((qc E R kl m C N s r _ (aux_decl_340 1 t ℕ) _ _ _ h).imp fun n q _ => q)).elim⟩
  obtain ⟨G, c, h⟩ := aux_sym_2551 L (fun a M => ∃ b ≤ M, aux_sym_10966 R a.1 a.2 b) (fun e => e.pair (e.pair (e.pair (e.pair e)))) (p (p (p (p Primrec.id)))) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ _ _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun σ m C N s r κ e ξ η v hy l => ?_⟩
  have l' : m + C + N + s + r ≤ σ := l
  obtain ⟨W, aux_sym_6643, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend aux_decl_845.cd κ 0 ∧ W 1 = Function.extend aux_decl_845.cd e 0 ∧ W 2 = Function.extend aux_decl_845.cd ξ 0 ∧
      W 3 = Function.extend aux_decl_845.cd η 0 ∧ W 4 = Function.extend aux_decl_845.cd v 0 :=
    ⟨fun j => [Function.extend aux_decl_845.cd κ 0, Function.extend aux_decl_845.cd e 0, Function.extend aux_decl_845.cd ξ 0, Function.extend aux_decl_845.cd η 0, Function.extend aux_decl_845.cd v 0].getD j 0,
      rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, lb, q⟩ := h σ (m.pair (C.pair (N.pair (s.pair r))), fun n => W n.unpair.1 n.unpair.2)
    (pm (by omega) (pm (by omega) (pm (by omega) (pm (by omega) (by omega)))))
  have q' : aux_sym_10966 R (m.pair (C.pair (N.pair (s.pair r)))) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [aux_eq_lem_15646, complexOptionDef, eq_of_complex_lem_95 W 0 κ aux_sym_6643, eq_of_complex_lem_95 W 1 e aux_sym_3055, eq_of_complex_lem_95 W 2 ξ aux_sym_2416, eq_of_complex_lem_95 W 3 η aux_sym_9490, eq_of_complex_lem_95 W 4 v aux_sym_4648] at q'
  exact ⟨b, lb, q' hy⟩

end AuxNs2186.AuxNs1925
