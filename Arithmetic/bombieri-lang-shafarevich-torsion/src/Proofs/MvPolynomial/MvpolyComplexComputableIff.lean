import Proofs.MvPolynomial.MvpolyMatrixDet120
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace AuxNs2186.AuxNs1925
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4033.aux_sym_7037.AuxNs6673
open aux_sym_4033.aux_sym_7037 (auxDef_11332 aux_sym_9507 aux_sym_311 AuxNs153 AuxNs2555 aux_sym_211 aux_sym_7269)

theorem aux_iff_lem_6 {σ : Type} (A : MvPolynomial σ ℂ) : (¬ ∀ x, eval x A = 0) ↔ A ≠ 0 :=
  not_congr ⟨fun h => MvPolynomial.funext fun x => (h x).trans (map_zero _).symm, fun h x => by rw [h, map_zero]⟩

variable {Γ : AuxStruct232} {n m C N s r u : Γ.α → ℕ} {κ : ∀ a, Fin (C a) → ℂ} {e : Γ.α → ℕ → ℂ} {ξ : ∀ a, Fin (N a) → ℂ} {η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ}
  {f : ∀ a, Option (Fin (r a)) → ℂ} (K : aux_sym_4970.AuxStruct245.AuxStruct41)
include K
theorem aux_lem_10151 (h : aux_sym_4937 Γ n) (h' : aux_sym_4937 Γ u) : aux_sym_4937 Γ fun a => (n a).pair (u a) := (K.num.1 Γ n u h h').1 Nat.pair Primrec₂.natPair
theorem aux_lt_lem_1062 (hn : aux_sym_4937 Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i, aux_sym_4937 Δ i → aux_sym_4950 Δ fun z => Φ (σ z) (i z)) : aux_sym_4950 Γ fun a => ∀ i < n a, Φ a i := by
  refine aux_decl_314 (aux_sym_6 K (aux_lem_4264 K hn (Φ := fun a i => i + 1 ≤ n a ∧ ¬ Φ a i) fun Δ σ μ i hi => ?_))
    fun _ => ⟨fun H i l => by_contra fun z => H ⟨i, l.le, l, z⟩, fun H ⟨i, _, l, z⟩ => z (H i l)⟩
  have n₁ := aux_sym_4826 K μ hn
  have a1 := le K (aux_lem_19778 hi) n₁
  have a2 := aux_sym_6 K (h Δ σ μ i hi)
  exact (aux_sym_5420 K a1 a2 :)
theorem aux_lem_20667 (he : aux_sym_3583 Γ e) : aux_sym_3583 Γ fun a => pre (e a) (n a) :=
  aux_lem_19627 K (x := fun a => pre (e a) (n a)) fun Δ σ μ i hi => by
    have i' : aux_sym_4937 Δ fun z => (i z).1 := (aux_iff_lem_1897 K (n := fun z => n (σ z))).1 hi
    have a := aux_sym_415 K (ι := fun _ => ℕ) μ he i'
    exact a
theorem aux_lem_25779 (hC : aux_sym_4937 Γ C) (hκ : aux_sym_3583 Γ κ) (he : aux_sym_3583 Γ e) (hu : aux_sym_4937 Γ u) : aux_sym_3583 Γ fun a => aux_sym_283 (N a) (κ a) (e a) (u a) := by
  have y := aux_lem_29191 K hC
  refine aux_lem_19627 K (x := fun a => aux_sym_283 (N a) (κ a) (e a) (u a)) fun Δ σ μ j hj => ?_
  have y₁ := aux_decl_309 K μ y
  have j' : aux_sym_4937 Δ fun z => (j z).1 := (aux_iff_lem_1897 K (n := fun z => N (σ z))).1 hj
  have u₁ := aux_sym_4826 K μ hu
  have w := aux_lem_10151 K u₁ j'
  refine aux_lem_21897 K y₁ (Φ := fun z l => κ (σ z) l * e (σ z) (((u (σ z)).pair (j z)).pair l)) fun Θ θ μ' l hl => ?_
  have M := aux_decl_406 K μ μ'
  have l' : aux_sym_4937 Θ fun z => (l z).1 := (aux_iff_lem_1897 K (n := fun z => C (σ (θ z)))).1 hl
  have w₂ := aux_sym_4826 K μ' w
  have w₃ := aux_lem_10151 K w₂ l'
  have aux_sym_8407 := aux_sym_415 K M hκ hl
  have aux_sym_6691 := aux_sym_415 K (ι := fun _ => ℕ) M he w₃
  exact (aux_sym_8062 K aux_sym_8407 aux_sym_6691 :)
theorem aux_sym_8175 (hm : aux_sym_4937 Γ m) (hC : aux_sym_4937 Γ C) (hN : aux_sym_4937 Γ N) (hs : aux_sym_4937 Γ s) (hr : aux_sym_4937 Γ r) (hκ : aux_sym_3583 Γ κ) (hξ : aux_sym_3583 Γ ξ) (hη : aux_sym_3583 Γ η) (hf : aux_sym_3583 Γ f) :
    aux_sym_4950 Γ fun a => aux_sym_10496 (m a) (κ a) (ξ a) (η a) (f a) := by
  have aux_sym_5144 := aux_lem_29191 K hC
  have aux_sym_6884 := aux_lem_29191 K hN
  have yr := aux_lem_29191 K hr
  have ye := aux_sym_10448 K (aux_lem_29191 K hs) yr
  have a1 := aux_sym_6 K (aux_sym_3795 K (aux_lem_27635 K hf (option_lem_21 K (Γ := Γ) (ι := fun a => Fin (r a)))))
  have a2 := aux_lem_27358 K (aux_sym_10448 K aux_sym_5144 yr) ye hC (aux_sym_241 K aux_sym_5144 hκ (aux_sym_379 K hη)) hη
  have a3 := aux_lem_31870 K (aux_sym_10448 K aux_sym_5144 aux_sym_6884) ye hC (aux_sym_241 K aux_sym_5144 hκ hξ) hη
  have aux_sym_6438 := aux_lem_31870 K (aux_sym_10448 K aux_sym_5144 ye) (option_lem_11 K yr) hC (aux_sym_241 K aux_sym_5144 hκ hη) hf
  have aux_sym_6135 := aux_decl_314 (aux_sym_5420 K a2 a3) fun _ => forall_and.symm
  have a := aux_sym_5420 K (aux_lt_lem_1022 K hr) (aux_sym_5420 K (aux_lt_lem_1022 K hm) (aux_sym_5420 K a1 (aux_sym_5420 K aux_sym_6135 aux_sym_6438)))
  exact a
theorem ne_zero_of_computable_lem {R : ℕ → ℕ → ℕ} (hR : Primrec₂ R) (hn : aux_sym_4937 Γ n) (he : aux_sym_3583 Γ e) : aux_sym_4950 Γ fun a => ∃ b ≤ n a, R (n a) b ≠ 0 ∧ aux_sym_5109 (R (n a) b - 1) b (n a) (pre (e a) (n a)) := by
  have y := aux_lem_29191 K hn
  have p := aux_lem_20667 K (n := n) he
  refine aux_lem_4264 K hn fun Δ σ μ b hb => ?_
  have y₁ := aux_decl_309 K μ y
  have n₁ := aux_sym_4826 K μ hn
  have p₁ := aux_sym_5049 K μ p
  have v : aux_sym_4937 Δ fun z => R (n (σ z)) (b z) := (K.num.1 Δ _ _ n₁ hb).1 R hR
  have w : aux_sym_4937 Δ fun z => R (n (σ z)) (b z) - 1 := (K.num.1 Δ _ _ v (aux_sym_2745 1)).1 _ Primrec.nat_sub
  have a1 := aux_sym_6 K (aux_eq_lem_3000 K (ι := fun _ => ℕ) v (aux_sym_2745 0))
  have a2 := of_complex_lem_740 K y₁ w hb n₁ p₁
  exact (aux_sym_5420 K a1 a2 :)
section
variable {ι : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι) (hn : aux_sym_4937 Γ n) {y : ∀ a, ι a → ℂ} (hy : aux_sym_3583 Γ y)
include t hn hy
theorem eval_ne_zero_lem_20 (hr : aux_sym_4937 Γ r) (hf : aux_sym_3583 Γ f) : aux_sym_4950 Γ fun a => ∃ A ≠ 0, aux_sym_2554 (n a) (y a) A ∧ eval (fun i => f a (some i) / f a none) A = 0 := by
  have yr := aux_lem_29191 K hr
  have d := aux_lem_27635 K hf (option_lem_21 K (Γ := Γ) (ι := fun a => Fin (r a)))
  have v : aux_sym_3583 Γ fun a (i : Fin (r a)) => f a (some i) / f a none :=
    aux_lem_19627 K (x := fun a (i : Fin (r a)) => f a (some i) / f a none) fun Δ σ μ i hi => by
      have j := aux_lem_28650 K hi
      have aux_sym_8407 := aux_sym_415 K μ hf j
      have aux_sym_6691 := aux_decl_176 K μ d
      exact (aux_lem_1981 K aux_sym_8407 aux_sym_6691 :)
  refine aux_decl_314 (exists_of_mvpoly_complex_lem K t yr hn hy (Φ := fun a A => (¬ ∀ x, eval x A = 0) ∧ eval (fun i => f a (some i) / f a none) A = 0) fun Δ σ μ A hA => ?_)
    fun _ => exists_congr fun A => ⟨fun h => ⟨(aux_iff_lem_6 A).1 h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, (aux_iff_lem_6 A).2 h.1, h.2.2⟩⟩
  have y₁ := aux_decl_309 K μ yr
  have v₁ := aux_sym_5049 K μ v
  have a1 : aux_sym_4950 Δ fun z => ∀ x, eval x (A z) = 0 :=
    aux_lem_8766 K y₁ (Φ := fun z x => eval x (A z) = 0) fun Θ θ μ' x hx => by
      have y₂ := aux_decl_309 K μ' y₁
      have A₂ := aux_sym_10818 K μ' hA
      have b := aux_sym_8985 K y₂ A₂ hx
      exact (aux_sym_3795 K b :)
  have a2 := aux_sym_3795 K (aux_sym_8985 K y₁ hA v₁)
  exact (aux_sym_5420 K (aux_sym_6 K a1) a2 :)
theorem aux_exists_lem_28 (hm : aux_sym_4937 Γ m) (hs : aux_sym_4937 Γ s) (hr : aux_sym_4937 Γ r) (hη : aux_sym_3583 Γ η) (hf : aux_sym_3583 Γ f) : aux_sym_4950 Γ fun a => ∃ o, aux_sym_5800 (n a) (y a) (η a) (m a) (f a o) := by
  have yo := option_lem_11 K (aux_lem_29191 K hr)
  refine aux_decl_477 K yo (Φ := fun a o => aux_sym_5800 (n a) (y a) (η a) (m a) (f a o)) fun Δ σ μ o ho => ?_
  have t₁ := aux_decl_309 K μ t
  have n₁ := aux_sym_4826 K μ hn
  have m₁ := aux_sym_4826 K μ hm
  have s₁ := aux_sym_4826 K μ hs
  have r₁ := aux_sym_4826 K μ hr
  have y₁ := aux_sym_5049 K μ hy
  have η₁ := aux_sym_5049 K μ hη
  have f₁ := aux_sym_415 K μ hf ho
  have a := aux_lem_11037 K t₁ n₁ m₁ s₁ r₁ y₁ η₁ f₁
  exact a
theorem eval_ne_zero_lem_14 (hC : aux_sym_4937 Γ C) (hN : aux_sym_4937 Γ N) (hκ : aux_sym_3583 Γ κ) (he : aux_sym_3583 Γ e) (hξ : aux_sym_3583 Γ ξ) : aux_sym_4950 Γ fun a => ∃ P, aux_sym_2554 (n a) (y a) P ∧
    ((eval (ξ a) P = 0 ∧ ∃ i ≤ n a, eval (aux_sym_283 (N a) (κ a) (e a) i) P ≠ 0) ∨ eval (ξ a) P ≠ 0 ∧ ∀ i < (N a + 2) ^ (n a + 1), eval (aux_sym_283 (N a) (κ a) (e a) i) P = 0) := by
  have aux_sym_6884 := aux_lem_29191 K hN
  have b : aux_sym_4937 Γ fun a => (N a + 2) ^ (n a + 1) := (aux_lem_30180 K (aux_sym_6656 K hN (aux_sym_2745 2)) (aux_lem_19778 hn) :)
  refine exists_of_mvpoly_complex_lem K t aux_sym_6884 hn hy fun Δ σ μ P hP => ?_
  have y₁ := aux_decl_309 K μ aux_sym_6884
  have n₁ := aux_sym_4826 K μ hn
  have b₁ := aux_sym_4826 K μ b
  have ξ₁ := aux_sym_5049 K μ hξ
  have a1 := aux_sym_3795 K (aux_sym_8985 K y₁ hP ξ₁)
  have w : ∀ Θ θ, aux_sym_328 Δ Θ θ → ∀ i, aux_sym_4937 Θ i → aux_sym_4950 Θ fun z => eval (aux_sym_283 (N (σ (θ z))) (κ (σ (θ z))) (e (σ (θ z))) (i z)) (P (θ z)) = 0 := fun Θ θ μ' i hi => by
    have M := aux_decl_406 K μ μ'
    have y₂ := aux_decl_309 K M aux_sym_6884
    have C₂ := aux_sym_4826 K M hC
    have κ₂ := aux_sym_5049 K M hκ
    have e₂ := aux_sym_5049 K (ι := fun _ => ℕ) M he
    have P₂ := aux_sym_10818 K μ' hP
    have x := aux_lem_25779 K (N := fun z => N (σ (θ z))) C₂ κ₂ e₂ hi
    have v := aux_sym_8985 K y₂ P₂ x
    exact (aux_sym_3795 K v :)
  have a2 := aux_lem_4264 K n₁ (Φ := fun z i => eval (aux_sym_283 (N (σ z)) (κ (σ z)) (e (σ z)) i) (P z) ≠ 0) fun Θ θ μ' i hi => aux_sym_6 K (w Θ θ μ' i hi)
  have a3 := aux_lt_lem_1062 K b₁ (Φ := fun z i => eval (aux_sym_283 (N (σ z)) (κ (σ z)) (e (σ z)) i) (P z) = 0) w
  have a := aux_lem_1255 K (aux_sym_5420 K a1 a2) (aux_sym_5420 K (aux_sym_6 K a1) a3)
  exact a
end
end AuxNs2186.AuxNs1925

open aux_sym_4033.aux_sym_7037.AuxNs6673 AuxNs2186.AuxNs1925 in
theorem AuxNs2186.AuxNs1925.aux_sym_7471 (aux_sym_6199 : aux_sym_4970.AuxStruct245.AuxStruct41) : AuxNs2186.complexComputableDef := by
  intro Γ R n m C N s r κ e ξ η f hR hn hm hC hN hs hr hκ he hξ hη hf
  have aux_sym_5144 := aux_lem_29191 aux_sym_6199 hC
  have t := aux_sym_10448 aux_sym_6199 aux_sym_5144 (aux_lem_29191 aux_sym_6199 hn)
  have y := aux_sym_241 aux_sym_6199 aux_sym_5144 hκ (aux_lem_20667 aux_sym_6199 (n := n) he)
  have a0 := aux_sym_8175 aux_sym_6199 hm hC hN hs hr hκ hξ hη hf
  have a1 := eval_ne_zero_lem_20 aux_sym_6199 t hn y hr hf
  have a2 := aux_exists_lem_28 aux_sym_6199 t hn y hm hs hr hη hf
  have a3 := eval_ne_zero_lem_14 aux_sym_6199 t hn y hC hN hκ he hξ
  have aux_sym_6438 := ne_zero_of_computable_lem aux_sym_6199 hR hn he
  have a := aux_decl_375 aux_sym_6199 a0 (aux_lem_1255 aux_sym_6199 a1 (aux_lem_1255 aux_sym_6199 a2 (aux_lem_1255 aux_sym_6199 a3 aux_sym_6438)))
  exact a
