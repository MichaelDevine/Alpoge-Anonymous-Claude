import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom3
import Proofs.MvPolynomial.MvpolyComplexComputableIff
import Proofs.Complex.ComplexLogComputable
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs2015
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4033.aux_sym_7037.AuxNs6673 AuxNs2186.AuxNs1925
open aux_sym_4033.aux_sym_7037 (auxDef_11332 aux_sym_9507)
open aux_sym_4033.aux_sym_7037.AuxNs3231 (aux_sym_6833 pm)
def aux_sym_2033 {s r : ℕ} (n : ℕ) (y : Fin n → ℂ) (u v : Fin s ⊕ Fin r → ℂ) : Prop :=
  (∃ a : Fin n → ℂ, (∀ l, aux_sym_9507 n y (a l)) ∧ ∀ o, auxDef_11332 n (Sum.elim a u) (v o) ∧ auxDef_11332 n (Sum.elim a v) (u o)) ∧ (u = v ∨ ∃ P, aux_sym_2554 n y P ∧ eval u P = 0 ∧ eval v P ≠ 0)
def aux_sym_6704 {N s r : ℕ} (n m C : ℕ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) (f : ℕ → Option (Fin r) → ℂ) (i : ℕ) : Prop :=
  ¬ aux_sym_10496 m (aux_sym_139 C e i) ξ (η i) (f i) ∨ (∃ A ≠ 0, aux_sym_2554 n (pre e n) A ∧ eval (fun l => f i (some l) / f i none) A = 0) ∨ (∃ o, aux_sym_5800 n (pre e n) (η i) m (f i o)) ∨
    ∃ j ≤ n, j ≠ i ∧ aux_sym_2033 n (pre e n) (η i) (η j)
section
variable {Γ : AuxStruct232} {n m C N s r i : Γ.α → ℕ} {e : Γ.α → ℕ → ℂ} {ξ : ∀ a, Fin (N a) → ℂ} {η : ∀ a, ℕ → Fin (s a) ⊕ Fin (r a) → ℂ} {f : ∀ a, ℕ → Option (Fin (r a)) → ℂ} (K : aux_sym_4970.AuxStruct245.AuxStruct41)
include K
theorem of_complex_lem_607 {y : ∀ a, Fin (n a) → ℂ} {u v : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ} (hn : aux_sym_4937 Γ n) (hs : aux_sym_4937 Γ s) (hr : aux_sym_4937 Γ r) (hy : aux_sym_3583 Γ y) (hu : aux_sym_3583 Γ u) (aux_sym_6589 : aux_sym_3583 Γ v) :
    aux_sym_4950 Γ fun a => aux_sym_2033 (n a) (y a) (u a) (v a) := by
  have aux_sym_821 := aux_lem_29191 K hn
  have ye := aux_sym_10448 K (aux_lem_29191 K hs) (aux_lem_29191 K hr)
  have a1 := aux_sym_8402 K aux_sym_821 (Φ := fun a c => (∀ l, aux_sym_9507 (n a) (y a) (c l)) ∧ ∀ o, auxDef_11332 (n a) (Sum.elim c (u a)) (v a o) ∧ auxDef_11332 (n a) (Sum.elim c (v a)) (u a o)) fun Δ σ μ c hc => by
    have n₁ := aux_sym_4826 K μ hn
    have t₁ := aux_decl_309 K μ aux_sym_821
    have t₂ := aux_decl_309 K μ ye
    have y₁ := aux_sym_5049 K μ hy
    have u₁ := aux_sym_5049 K μ hu
    have v₁ := aux_sym_5049 K μ aux_sym_6589
    have aux_sym_8407 := aux_lem_27358 K t₁ t₁ n₁ y₁ hc
    have aux_sym_6691 := aux_lem_31870 K (aux_sym_10448 K t₁ t₂) t₂ n₁ (aux_sym_241 K t₁ hc u₁) v₁
    have aux_sym_5404 := aux_lem_31870 K (aux_sym_10448 K t₁ t₂) t₂ n₁ (aux_sym_241 K t₁ hc v₁) u₁
    have b := aux_sym_5420 K aux_sym_8407 (aux_sym_5420 K aux_sym_6691 aux_sym_5404)
    exact aux_decl_314 b fun _ => and_congr_right' forall_and.symm
  have a2 := aux_sym_4032 K ye hu aux_sym_6589
  have a3 := exists_of_mvpoly_complex_lem K aux_sym_821 ye hn hy (Φ := fun a P => eval (u a) P = 0 ∧ eval (v a) P ≠ 0) fun Δ σ μ P hP => by
    have t₂ := aux_decl_309 K μ ye
    have u₁ := aux_sym_5049 K μ hu
    have v₁ := aux_sym_5049 K μ aux_sym_6589
    have b := aux_sym_5420 K (aux_sym_3795 K (aux_sym_8985 K t₂ hP u₁)) (aux_sym_6 K (aux_sym_3795 K (aux_sym_8985 K t₂ hP v₁)))
    exact b
  have a := aux_sym_5420 K a1 (aux_lem_1255 K a2 a3)
  exact a
theorem aux_lem_11834 (he : aux_sym_3583 Γ e) (hi : aux_sym_4937 Γ i) : aux_sym_3583 Γ fun a => aux_sym_139 (C a) (e a) (i a) :=
  aux_lem_19627 K (x := fun a => aux_sym_139 (C a) (e a) (i a)) fun Δ σ μ l hl => by
    have l' : aux_sym_4937 Δ fun z => (l z).1 := (aux_iff_lem_1897 K (n := fun z => C (σ z))).1 hl
    have p := aux_lem_10151 K (aux_sym_4826 K μ hi) l'
    have a := aux_sym_415 K μ he p
    exact a
variable (hn : aux_sym_4937 Γ n) (hm : aux_sym_4937 Γ m) (hC : aux_sym_4937 Γ C) (hN : aux_sym_4937 Γ N) (hs : aux_sym_4937 Γ s) (hr : aux_sym_4937 Γ r) (he : aux_sym_3583 Γ e) (hξ : aux_sym_3583 Γ ξ) (hη : aux_sym_9930 Γ η) (hf : aux_sym_9930 Γ f)
include hn hm hC hN hs hr he hξ hη hf
theorem aux_lem_2371 (hi : aux_sym_4937 Γ i) : aux_sym_4950 Γ fun a => aux_sym_6704 (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) (i a) := by
  have t := aux_lem_29191 K hn
  have y := aux_lem_20667 K (n := n) he
  have u := of_complex_lem_195 K hη hi
  have g := of_complex_lem_195 K hf hi
  have a0 := aux_sym_6 K (aux_sym_8175 K hm hC hN hs hr (aux_lem_11834 K he hi) hξ u g)
  have a1 := eval_ne_zero_lem_20 K t hn y hr g
  have a2 := aux_exists_lem_28 K t hn y hm hs hr u g
  have a3 := aux_lem_4264 K hn (Φ := fun a j => j ≠ i a ∧ aux_sym_2033 (n a) (pre (e a) (n a)) (η a (i a)) (η a j)) fun Δ σ μ j hj => by
    have i₁ := aux_sym_4826 K μ hi
    have y₁ := aux_sym_5049 K μ y
    have u₁ := aux_sym_5049 K μ u
    have η₁ := of_complex_lem_812 K μ hη
    have v₁ := of_complex_lem_195 K η₁ hj
    have aux_sym_8407 := aux_sym_6 K (aux_eq_lem_3000 K hj i₁)
    have aux_sym_6691 := of_complex_lem_607 K (aux_sym_4826 K μ hn) (aux_sym_4826 K μ hs) (aux_sym_4826 K μ hr) y₁ u₁ v₁
    have b := aux_sym_5420 K aux_sym_8407 aux_sym_6691
    exact b
  have a := aux_lem_1255 K a0 (aux_lem_1255 K a1 (aux_lem_1255 K a2 a3))
  exact a
theorem aux_lem_13623 : aux_sym_4950 Γ fun a => complexOptionEvalDef (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) := by
  have a := aux_lem_4264 K hn (Φ := fun a i => aux_sym_6704 (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) i) fun Δ σ μ i hi => by
    have e₁ := aux_sym_5049 K μ he
    have ξ₁ := aux_sym_5049 K μ hξ
    have η₁ := of_complex_lem_812 K μ hη
    have f₁ := of_complex_lem_812 K μ hf
    have b := aux_lem_2371 K (aux_sym_4826 K μ hn) (aux_sym_4826 K μ hm) (aux_sym_4826 K μ hC) (aux_sym_4826 K μ hN) (aux_sym_4826 K μ hs) (aux_sym_4826 K μ hr) e₁ ξ₁ η₁ f₁ hi
    exact b
  exact a
end
def aux_sym_10233 (m C N s r : ℕ) (t : ℕ → ℂ) (n : ℕ) : Prop :=
  complexOptionEvalDef n m C (aux_decl_340 0 t ℕ) (aux_decl_340 1 t (Fin N)) (Function.curry (aux_decl_340 2 t (ℕ × (Fin s ⊕ Fin r)))) (Function.curry (aux_decl_340 3 t (ℕ × Option (Fin r))))
def Sc (c : ℕ) : (ℕ → ℂ) → ℕ → Prop :=
  aux_sym_10233 c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2
theorem aux_eq_lem_6816 (m C N s r : ℕ) : Sc (m.pair (C.pair (N.pair (s.pair r)))) = aux_sym_10233 m C N s r := by
  simp only [Sc, Nat.unpair_pair]
theorem aux_lem_9636 (K : AuxStruct41) (Γ : AuxStruct232) {n m C N s r : Γ.α → ℕ} (hn : aux_sym_4937 Γ n) (hm : aux_sym_4937 Γ m) (hC : aux_sym_4937 Γ C) (hN : aux_sym_4937 Γ N) (hs : aux_sym_4937 Γ s) (hr : aux_sym_4937 Γ r) :
    aux_sym_4950 Γ fun a => aux_sym_10233 (m a) (C a) (N a) (s a) (r a) (Γ.arr a) (n a) := by
  have v2 : aux_sym_9930 Γ fun a => Function.curry (aux_decl_340 2 (Γ.arr a) (ℕ × (Fin (s a) ⊕ Fin (r a)))) := aux_lem_9425 K Γ 2 fun a => ℕ × (Fin (s a) ⊕ Fin (r a))
  have v3 : aux_sym_9930 Γ fun a => Function.curry (aux_decl_340 3 (Γ.arr a) (ℕ × Option (Fin (r a)))) := aux_lem_9425 K Γ 3 fun a => ℕ × Option (Fin (r a))
  have a := aux_lem_13623 K hn hm hC hN hs hr (aux_lem_9425 K Γ 0 fun _ => ℕ) (aux_lem_9425 K Γ 1 fun a => Fin (N a)) v2 v3
  exact a
theorem aux_lem_25310 (K : AuxStruct41) (Γ : AuxStruct232) {c n : Γ.α → ℕ} (hc : aux_sym_4937 Γ c) (hn : aux_sym_4937 Γ n) : aux_sym_4950 Γ fun a => Sc (c a) (Γ.arr a) (n a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have aux_sym_8753 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have c1 := aux_sym_6833 aux_sym_8753 hc
  have c2 := aux_sym_6833 aux_sym_8753 c1
  have aux_sym_10146 := aux_sym_6833 aux_sym_8753 c2
  have a := aux_lem_9636 K Γ hn (aux_sym_6833 u1 hc) (aux_sym_6833 u1 c1) (aux_sym_6833 u1 c2) (aux_sym_6833 u1 aux_sym_10146) (aux_sym_6833 aux_sym_8753 aux_sym_10146)
  exact a
theorem of_log_lem_40 (log : aux_sym_4970.AuxStruct245.auxDef_13449) (aux_sym_6199 : aux_sym_4970.AuxStruct245.AuxStruct41) (aux_sym_2551 : aux_sym_4970.AuxStruct245.complexComputableDef_2) : AuxNs2186.auxDef_12340 := by
  intro aux_sym_8367
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : aux_sym_4937 (((top L).aux_sym_9982 fun _ => ℕ).aux_sym_9982 fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := aux_lem_25310 aux_sym_6199 _ k (aux_sym_6199.mor ((top L).aux_sym_9982 fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (aux_sym_6199.bdd ((top L).aux_sym_9982 fun _ => ℕ) (fun _ => Unit) (aux_sym_6199.aux_sym_7902 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (aux_sym_6199.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => Sc z.1.1 z.1.2 b) f
  have p : ∀ {v : ℕ → ℕ}, Primrec v → Primrec fun e : ℕ => e.pair (v e) := fun h => Primrec₂.natPair.comp Primrec.id h
  have co : ∀ m C N s r t, ∃ n, aux_sym_10233 m C N s r t n := fun m C N s r t => aux_sym_8367 m C N s r _ _ _ _
  obtain ⟨G, c, h⟩ := aux_sym_2551 L (fun a M => ∃ b ≤ M, Sc a.1 a.2 b) (fun e => e.pair (e.pair (e.pair (e.pair e)))) (p (p (p (p Primrec.id)))) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ _ _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun σ m C N s r e ξ η v l => ?_⟩
  have l' : m + C + N + s + r ≤ σ := l
  obtain ⟨W, aux_sym_6643, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend aux_decl_845.cd e 0 ∧ W 1 = Function.extend aux_decl_845.cd ξ 0 ∧ W 2 = Function.extend aux_decl_845.cd (Function.uncurry η) 0 ∧
      W 3 = Function.extend aux_decl_845.cd (Function.uncurry v) 0 :=
    ⟨fun j => [Function.extend aux_decl_845.cd e 0, Function.extend aux_decl_845.cd ξ 0, Function.extend aux_decl_845.cd (Function.uncurry η) 0, Function.extend aux_decl_845.cd (Function.uncurry v) 0].getD j 0,
      rfl, rfl, rfl, rfl⟩
  obtain ⟨b, lb, q⟩ := h σ (m.pair (C.pair (N.pair (s.pair r))), fun n => W n.unpair.1 n.unpair.2)
    (pm (by omega) (pm (by omega) (pm (by omega) (pm (by omega) (by omega)))))
  have q' : Sc (m.pair (C.pair (N.pair (s.pair r)))) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [aux_eq_lem_6816, aux_sym_10233, eq_of_complex_lem_95 W 0 e aux_sym_6643, eq_of_complex_lem_95 W 1 ξ aux_sym_3055, eq_of_complex_lem_95 W 2 _ aux_sym_2416, eq_of_complex_lem_95 W 3 _ aux_sym_9490, Function.curry_uncurry, Function.curry_uncurry] at q'
  exact ⟨b, lb, q'⟩
end AuxNs2186.AuxNs2015
