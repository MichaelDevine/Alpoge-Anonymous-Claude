import Proofs.MvPolynomial.MvpolyMatrixDet50
set_option autoImplicit false

noncomputable section
open aux_sym_4970.AuxStruct245
namespace aux_sym_4033.aux_sym_7037
namespace AuxNs3231
def aux_sym_6666 (n d N : ℕ) (t : ℕ → ℂ) (i : aux_sym_6119 n d N) : ℂ := t (aux_decl_845.cd i)
def Q (E : ℕ → ℕ) (n d N : ℕ) (t : ℕ → ℂ) (b : ℕ) : Prop := 3 ≤ d → AuxNs3220 (aux_sym_6666 n d N t) → mvpolyMatrixCoeffDef_4 (E b) b (aux_decl_791 (aux_sym_6666 n d N t)) (aux_sym_6666 n d N t)
theorem aux_sym_6833 {Γ : AuxStruct232} {k : Γ.α → ℕ} {g : ℕ → ℕ} (hg : Primrec g) (h : aux_sym_4937 Γ k) : aux_sym_4937 Γ fun a => g (k a) := h.elim fun f h => ⟨fun e => g (f e), hg.comp h.1, fun a => congrArg g (h.2 a)⟩
theorem pm {a b a' b' : ℕ} (h : a ≤ a') (k : b ≤ b') : a.pair b ≤ a'.pair b' :=
  (h.eq_or_lt.elim (fun e => (congrArg (Nat.pair · b) e).le) fun l => (Nat.pair_lt_pair_left b l).le).trans (k.eq_or_lt.elim (fun e => (congrArg a'.pair e).le) fun l => (Nat.pair_lt_pair_right a' l).le)
theorem aux_sym_6762 (K : AuxStruct41) (m : auxDef_11555) (aux_sym_1319 : complexDef_573) (aux_sym_5926 : mvpolyComplexDef_20) {E : ℕ → ℕ} (hE : Primrec E) (Γ : AuxStruct232) {n d N b : Γ.α → ℕ} (hn : aux_sym_4937 Γ n) (hd : aux_sym_4937 Γ d) (hN : aux_sym_4937 Γ N) (hb : aux_sym_4937 Γ b) :
    aux_sym_4950 Γ fun a => Q E (n a) (d a) (N a) (Γ.arr a) (b a) := by
  have i := (K.mor Γ fun a => aux_sym_6119 (n a) (d a) (N a)).2.2.2.1
  have v := K.aux_sym_8752.2.2.1 (Γ.aux_sym_9982 fun a => aux_sym_6119 (n a) (d a) (N a)) (fun z => aux_decl_845.cd z.2) i
  obtain ⟨t, p, u⟩ := aux_sym_1319 Γ n d N (fun a => aux_sym_6666 (n a) (d a) (N a) (Γ.arr a)) hn hd hN v
  have f := aux_sym_5926 Γ (fun a => aux_sym_6119 (n a) (d a) (N a)) t (fun a => E (b a)) b n (fun a => aux_sym_6666 (n a) (d a) (N a) (Γ.arr a)) _ (aux_sym_6833 hE hb) hb hn v p
  have l := K.aux_sym_8004.2.1 Γ _ ((K.num.1 Γ (fun _ => 3) d (aux_sym_6833 (Primrec.const 3) hd) hd).2.2.2 _ Primrec.nat_le)
  exact (m.1 Γ _ _ l (m.1 Γ _ _ u f).2).2
end AuxNs3231
open AuxNs3231 in
theorem aux_lem_16685 : auxDef_13449 → AuxStruct41 → complexComputableDef_2 → auxDef_11555 → complexDef_573 → mvpolyComplexDef_20 → AuxNs416 → AuxNs255 := by
  rintro ⟨L⟩ K s m aux_sym_1319 aux_sym_5926 co E hE
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have aux_sym_8753 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have k : aux_sym_4937 (((top L).aux_sym_9982 fun _ => ℕ).aux_sym_9982 fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := aux_sym_6762 K m aux_sym_1319 aux_sym_5926 hE _ (aux_sym_6833 u1 k) (aux_sym_6833 u1 (aux_sym_6833 aux_sym_8753 k)) (aux_sym_6833 aux_sym_8753 (aux_sym_6833 aux_sym_8753 k)) (K.mor ((top L).aux_sym_9982 fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (K.bdd ((top L).aux_sym_9982 fun _ => ℕ) (fun _ => Unit) (K.aux_sym_7902 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (K.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => Q E z.1.1.unpair.1 z.1.1.unpair.2.unpair.1 z.1.1.unpair.2.unpair.2 z.1.2 b) f
  obtain ⟨G, c, h⟩ := s L (fun a M => ∃ b ≤ M, Q E a.1.unpair.1 a.1.unpair.2.unpair.1 a.1.unpair.2.unpair.2 a.2 b) (fun k => k.pair (k.pair k))
    (Primrec₂.natPair.comp Primrec.id (Primrec₂.natPair.comp Primrec.id Primrec.id)) g fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, by
      by_contra z
      exact z ⟨0, 0, le_rfl, fun d3 nu => (z ((co _ _ _ _ d3 nu).exists.imp fun b q => ⟨b, le_rfl, fun _ _ => q _⟩)).elim⟩⟩
  refine ⟨G, c, fun σ n l1 d aux_sym_1247 N aux_sym_2187 y d3 nu => ?_⟩
  obtain ⟨b, l, q⟩ := h σ (n.pair (d.pair N), Function.extend aux_decl_845.cd y 0) (pm l1 (pm aux_sym_1247 aux_sym_2187))
  simp only [Nat.unpair_pair] at q
  rw [Q, show aux_sym_6666 n d N (Function.extend aux_decl_845.cd y 0) = y from funext fun i => aux_decl_845.inj.extend_apply y 0 i] at q
  exact ⟨b, l, q d3 nu⟩
end aux_sym_4033.aux_sym_7037
