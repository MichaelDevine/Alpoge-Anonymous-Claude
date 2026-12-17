import Proofs.MvPolynomial.MvpolyMatrixRingHom25
import Proofs.MvPolynomial.MvpolyComplexComputable2
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace aux_sym_4033.aux_sym_7037.AuxNs6673
open MvPolynomial aux_sym_4970.AuxStruct245
variable {Γ Δ : AuxStruct232} {σ : Δ.α → Γ.α} {ι : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] {n b : Γ.α → ℕ} {F G : Γ.α → ℂ} {x y : ∀ a, ι a → ℂ}
def aux_sym_8101 (Γ : AuxStruct232) {ι : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] (c : ∀ a, ι a → ℤ) : Prop := aux_sym_3583 Γ fun a i => (c a i : ℂ)
def aux_sym_5771 (Γ : AuxStruct232) {ι : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] (P : ∀ a, MvPolynomial (ι a) ℤ) : Prop := aux_sym_3715 Γ fun a => aux_sym_7755 (P a)
theorem aux_lem_26654 (h : aux_sym_2464 Γ F) (e : ∀ a, F a = G a) : aux_sym_2464 Γ G := (_root_.funext e : F = G) ▸ h
theorem of_mvpoly_complex_lem_41 {A B : ∀ a, MvPolynomial (ι a) ℂ} (h : aux_sym_3715 Γ A) (e : ∀ a, A a = B a) : aux_sym_3715 Γ B := (_root_.funext e : A = B) ▸ h
variable (K : aux_sym_4970.AuxStruct245.AuxStruct41)
include K
theorem aux_decl_677 (h : aux_sym_2464 Γ F) (h' : aux_sym_2464 Γ G) : aux_sym_2464 Γ fun a => F a + G a := (K.aux_sym_8752.1 Γ F G h h').2.1
theorem complex_lem_218 : aux_sym_2464 Γ fun _ => (1 : ℂ) := aux_lem_26654 (K.aux_sym_8752.2.1 Γ (fun _ => 1) (aux_sym_7769 (1 : ℤ))) fun _ => Int.cast_one
theorem aux_eq_lem_3000 {i j : ∀ a, ι a} (h : AuxStruct54 Γ i) (h' : AuxStruct54 Γ j) : aux_sym_4950 Γ fun a => i a = j a :=
  K.aux_sym_8004.2.1 Γ _ (((K.aux_sym_7902 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).2.2.2.1 j h')
theorem option_lem_21 : AuxStruct54 Γ fun a => (none : Option (ι a)) := (K.aux_sym_7902 Γ ι ι fun _ => 0).2.2.2.2.2.2.2
theorem aux_lem_28650 {i : ∀ a, ι a} (h : AuxStruct54 Γ i) : AuxStruct54 Γ fun a => some (i a) := ((K.aux_sym_7902 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).1
theorem complex_lem_278 {i : ∀ a, ι a} (h : AuxStruct54 Γ i) (h' : aux_sym_4937 Γ n) : aux_sym_2464 Γ fun a => ((aux_sym_9322 (n a) (i a) : ℤ) : ℂ) :=
  K.aux_sym_8752.2.1 Γ _ (((K.aux_sym_7902 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).2.2.2.2 n h')
theorem aux_lem_20062 (h' : aux_sym_4937 Γ n) : aux_sym_8101 Γ fun a (i : ι a) => aux_sym_9322 (n a) i :=
  aux_lem_19627 K (x := fun a (i : ι a) => ((aux_sym_9322 (n a) i : ℤ) : ℂ)) fun _ _ m _ hi => (complex_lem_278 K hi (aux_sym_4826 K m h') :)
theorem of_mvpoly_lem_357 (m : aux_sym_328 Γ Δ σ) {P : ∀ a, MvPolynomial (ι a) ℤ} (h : aux_sym_5771 Γ P) : aux_sym_5771 Δ fun c => P (σ c) := by
  unfold aux_sym_5771 at h ⊢
  exact (aux_sym_10818 K m h :)
variable [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι)
include t
theorem aux_sym_9798 (hn : aux_sym_4937 Γ n) {Φ : ∀ a, (ι a → ℤ) → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ c : ∀ b, ι (σ b) → ℤ, aux_sym_8101 Δ c → aux_sym_4950 Δ fun b => Φ (σ b) (c b)) :
    aux_sym_4950 Γ fun a => ∃ c : ι a → ℤ, (∀ i, (c i).natAbs ≤ n a) ∧ Φ a c := by
  have d := aux_lem_31704 K (Γ := Γ) (ι := fun _ => ℕ)
  have z := aux_lem_20062 K (Γ := Γ.aux_sym_9982 fun _ => ℕ) (ι := fun z => ι z.1) d
  have f := h (Γ.aux_sym_9982 fun _ => ℕ) Sigma.fst (aux_sym_3 K) _ z
  exact (K.bdd Γ ι t n hn).2 Φ f
theorem of_complex_option_lem (hn : aux_sym_4937 Γ n) {c : ∀ a, (Fin (n a) → Option (ι a)) → ℂ} (h : aux_sym_3583 Γ c) : aux_sym_3715 Γ fun a => aux_decl_339 (c a) := ((K.aux_sym_5331 Γ ι t).1 n hn).2.1 c h
theorem of_option_lem_44 (hn : aux_sym_4937 Γ n) {c : ∀ a, (Fin (n a) → Option (ι a)) → ℤ} (h : aux_sym_8101 Γ c) : aux_sym_5771 Γ fun a => aux_decl_54 (c a) :=
  of_mvpoly_complex_lem_41 (of_complex_option_lem K t hn (c := fun a w => (c a w : ℂ)) h) fun a => complex_eq_of_option_lem_2 (c a)
theorem aux_lem_32387 (hb : aux_sym_4937 Γ b) {Φ : ∀ a, MvPolynomial (ι a) ℤ → Prop}
    (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ P : ∀ c, MvPolynomial (ι (σ c)) ℤ, aux_sym_5771 Δ P → aux_sym_4950 Δ fun c => Φ (σ c) (P c)) : aux_sym_4950 Γ fun a => ∃ P, aux_sym_7815 (b a) P ∧ Φ a P := by
  have y := aux_lem_26799 K (option_lem_11 K t) hb
  refine aux_decl_314 (aux_sym_9798 K y hb (Φ := fun a c => Φ a (aux_decl_54 c)) fun Δ σ m c hc => ?_) fun a => aux_iff_lem_1261 (Φ a)
  have t' := aux_decl_309 K m t
  have b' := aux_sym_4826 K m hb
  have p := of_option_lem_44 K t' b' hc
  exact h Δ σ m _ p
theorem aux_sym_8985 {A : ∀ a, MvPolynomial (ι a) ℂ} (h : aux_sym_3715 Γ A) (hx : aux_sym_3583 Γ x) : aux_sym_2464 Γ fun a => eval (x a) (A a) :=
  (K.aux_sym_8752.2.2.2 Γ ι t x hx).2.2.2.2.1 (fun a y => eval y (A a)) h.2
theorem aux_lem_4350 {A : ∀ a, MvPolynomial (ι a) ℂ} (h : aux_sym_3715 Γ A) {i : ∀ a, ι a} (hi : AuxStruct54 Γ i) : aux_sym_3715 Γ fun a => pderiv (i a) (A a) := ((K.aux_sym_5331 Γ ι t).2 A h).1 i hi
theorem aeval_of_mvpoly_lem_91 {P : ∀ a, MvPolynomial (ι a) ℤ} (h : aux_sym_5771 Γ P) (hx : aux_sym_3583 Γ x) : aux_sym_2464 Γ fun a => aeval (x a) (P a) :=
  aux_lem_26654 (aux_sym_8985 K t (A := fun a => aux_sym_7755 (P a)) h hx) fun a => aeval_eval_eq_of_mvpoly_lem_16 (x a) (P a)
theorem mvpoly_lem_65 {P : ∀ a, MvPolynomial (ι a) ℤ} (h : aux_sym_5771 Γ P) {i : ∀ a, ι a} (hi : AuxStruct54 Γ i) : aux_sym_5771 Γ fun a => pderiv (i a) (P a) :=
  of_mvpoly_complex_lem_41 (aux_lem_4350 K t (A := fun a => aux_sym_7755 (P a)) h hi) fun a => mvpoly_eq_lem_70 (i a) (P a)
theorem coeff_eq_of_mvpoly_complex_lem_2 {A : ∀ a, MvPolynomial (ι a) ℂ} (h : aux_sym_3715 Γ A) (h' : aux_sym_2464 Γ F) : aux_sym_4950 Γ fun a => ∃ m, (A a).coeff m = F a := by
  have s := ((K.aux_sym_5331 Γ ι t).2 A h).2.1
  have v : aux_sym_3583 Γ fun a (_ : Unit) => F a := (aux_decl_176 K (aux_sym_3 K (Γ := Γ) (ι := fun _ => Unit)) h' :)
  exact (aux_sym_5495 K (aux_decl_215 K) s v :)
theorem option_lem_22 (h : aux_sym_2464 Γ F) (hx : aux_sym_3583 Γ x) : aux_sym_3583 Γ fun a (o : Option (ι a)) => o.elim (F a) (x a) := by
  classical
  have v : aux_sym_3583 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := (K.aux_sym_8752.2.2.2 Γ ι t x hx).2.2.1
  refine aux_lem_19627 K (x := fun a (o : Option (ι a)) => o.elim (F a) (x a)) fun Δ σ m o ho => ?_
  have a1 := aux_decl_176 K m h
  have a2 := aux_sym_415 K m v ho
  have a3 := aux_eq_lem_3000 K ho (option_lem_21 K (Γ := Δ) (ι := fun c => ι (σ c)))
  refine aux_lem_26654 ((K.aux_sym_8752.1 Δ _ _ a1 a2).2.2.2.2.2 _ a3) fun c => ?_
  show (if o c = none then F (σ c) else (o c).elim 1 (x (σ c))) = (o c).elim (F (σ c)) (x (σ c))
  cases o c <;> simp

theorem aux_decl_595 (hb : aux_sym_4937 Γ b) (hy : aux_sym_3583 Γ y) (h : aux_sym_2464 Γ F) : aux_sym_4950 Γ fun a => Val (b a) (y a) (F a) :=
  aux_lem_32387 K t hb (Φ := fun a P => aeval (y a) P = F a) fun Δ σ m P hP => by
    have t' := aux_decl_309 K m t
    have y' := aux_sym_5049 K m hy
    have a1 := aeval_of_mvpoly_lem_91 K t' hP y'
    have a2 := aux_decl_176 K m h
    exact (aux_eq_lem_7934 K a1 a2 :)
theorem aux_lem_20696 (hb : aux_sym_4937 Γ b) (hy : aux_sym_3583 Γ y) (h : aux_sym_2464 Γ F) : aux_sym_4950 Γ fun a => auxDef_11332 (b a) (y a) (F a) :=
  exists_of_complex_lem_28 K (Φ := fun a s => s ≠ 0 ∧ Val (b a) (y a) s ∧ Val (b a) (y a) (s * F a)) fun Δ σ m s hs => by
    have t' := aux_decl_309 K m t
    have b' := aux_sym_4826 K m hb
    have y' := aux_sym_5049 K m hy
    have f := aux_sym_8062 K hs (aux_decl_176 K m h)
    have a := aux_sym_5420 K (aux_sym_6 K (aux_sym_3795 K hs)) (aux_sym_5420 K (aux_decl_595 K t' b' y' hs) (aux_decl_595 K t' b' y' f))
    exact a
theorem aux_sym_4306 (hb : aux_sym_4937 Γ b) (hy : aux_sym_3583 Γ y) (h : aux_sym_2464 Γ F) : aux_sym_4950 Γ fun a => aux_sym_9507 (b a) (y a) (F a) :=
  aux_sym_8402 K (aux_lem_29191 K hb) (Φ := fun a c => c ≠ 0 ∧ (∀ k, Val (b a) (y a) (c k)) ∧ ∑ k, c k * F a ^ (k : ℕ) = 0) fun Δ σ m c hc => by
    have b' := aux_sym_4826 K m hb
    have f := aux_lem_29191 K b'
    have a1 := aux_sym_6 K (aux_eq_zero_lem_514 K f hc)
    have a2 : aux_sym_4950 Δ fun z => ∀ k, Val (b (σ z)) (y (σ z)) (c z k) :=
      aux_lem_13968 K f (Φ := fun z k => Val (b (σ z)) (y (σ z)) (c z k)) fun Θ τ m' k hk => by
        have M := aux_decl_406 K m m'
        have t₂ := aux_decl_309 K M t
        have b₂ := aux_sym_4826 K M hb
        have y₂ := aux_sym_5049 K M hy
        have c₂ := aux_sym_415 K m' hc hk
        exact (aux_decl_595 K t₂ b₂ y₂ c₂ :)
    have a3 : aux_sym_2464 Δ fun z => ∑ k, c z k * F (σ z) ^ (k : ℕ) :=
      aux_lem_21897 K f (Φ := fun z k => c z k * F (σ z) ^ (k : ℕ)) fun Θ τ m' k hk => by
        have M := aux_decl_406 K m m'
        have c₂ := aux_sym_415 K m' hc hk
        have k' : aux_sym_4937 Θ fun z => (k z).1 := (aux_iff_lem_1897 K (n := fun z => b (σ (τ z)))).1 hk
        have f₂ := aux_decl_176 K M h
        exact (aux_sym_8062 K c₂ (aux_lem_27928 K f₂ k') :)
    have a := aux_sym_5420 K a1 (aux_sym_5420 K a2 (aux_sym_3795 K a3))
    exact a
theorem aux_lem_18743 (hb : aux_sym_4937 Γ b) (hy : aux_sym_3583 Γ y) : aux_sym_4950 Γ fun a => aux_sym_311 (b a) (y a) := by
  refine aux_decl_314 (aux_sym_6 K (aux_lem_32387 K t hb (Φ := fun a P => aeval (y a) P = 0 ∧ ¬ ∀ x : ι a → ℂ, aeval x P = 0) fun Δ σ m P hP => ?_)) fun a => aux_iff_lem_780 (b a) (y a)
  have t' := aux_decl_309 K m t
  have y' := aux_sym_5049 K m hy
  have a1 := aux_sym_3795 K (aeval_of_mvpoly_lem_91 K t' hP y')
  have a2 : aux_sym_4950 Δ fun z => ∀ x : ι (σ z) → ℂ, aeval x (P z) = 0 :=
    aux_lem_8766 K t' (Φ := fun z x => aeval x (P z) = 0) fun Θ τ m' x hx => by
      have t₂ := aux_decl_309 K m' t'
      have P₂ := of_mvpoly_lem_357 K m' hP
      exact (aux_sym_3795 K (aeval_of_mvpoly_lem_91 K t₂ P₂ hx) :)
  exact (aux_sym_5420 K a1 (aux_sym_6 K a2) :)
theorem aux_lem_24363 (hb : aux_sym_4937 Γ b) (hy : aux_sym_3583 Γ y) (h : aux_sym_2464 Γ F) (hx : aux_sym_3583 Γ x) : aux_sym_4950 Γ fun a => AuxNs153 (b a) (y a) (F a) (x a) := by
  have o := option_lem_11 K t
  have e := option_lem_22 K t h hy
  obtain ⟨z, hz, aux_sym_3994⟩ : ∃ z : ∀ a, Option (ι a) → ℂ, aux_sym_3583 Γ z ∧ ∀ a, z a = fun o : Option (ι a) => o.elim (F a) (y a) := ⟨_, e, fun _ => rfl⟩
  refine aux_decl_314 (aux_lem_32387 K o hb (Φ := fun a R => aeval (z a) R = 0 ∧ aeval (z a) (pderiv none R) ≠ 0 ∧
    ∀ i, aeval (z a) (pderiv (some i) R) + x a i * aeval (z a) (pderiv none R) = 0) fun Δ σ m R hR => ?_) fun a => by rw [aux_sym_3994]; exact Iff.rfl
  have t' := aux_decl_309 K m t
  have o' := option_lem_11 K t'
  have z' := aux_sym_5049 K m hz
  have a1 := aux_sym_3795 K (aeval_of_mvpoly_lem_91 K o' hR z')
  have d := aeval_of_mvpoly_lem_91 K o' (mvpoly_lem_65 K o' hR (option_lem_21 K (Γ := Δ) (ι := fun c => ι (σ c)))) z'
  have a3 : aux_sym_4950 Δ fun c => ∀ i, aeval (z (σ c)) (pderiv (some i) (R c)) + x (σ c) i * aeval (z (σ c)) (pderiv none (R c)) = 0 :=
    aux_lem_13968 K t' (Φ := fun c i => aeval (z (σ c)) (pderiv (some i) (R c)) + x (σ c) i * aeval (z (σ c)) (pderiv none (R c)) = 0) fun Θ τ m' i hi => by
      have M := aux_decl_406 K m m'
      have o₂ := aux_decl_309 K M o
      have z₂ := aux_sym_5049 K M hz
      have R₂ := of_mvpoly_lem_357 K m' hR
      have s := aux_lem_28650 K hi
      have aux_sym_8407 := aeval_of_mvpoly_lem_91 K o₂ (mvpoly_lem_65 K o₂ R₂ s) z₂
      have aux_sym_6691 := aux_sym_415 K M hx hi
      have aux_sym_5404 := aux_decl_176 K m' d
      exact (aux_sym_3795 K (aux_decl_677 K aux_sym_8407 (aux_sym_8062 K aux_sym_6691 aux_sym_5404)) :)
  have a := aux_sym_5420 K a1 (aux_sym_5420 K (aux_sym_6 K (aux_sym_3795 K d)) a3)
  exact a
end aux_sym_4033.aux_sym_7037.AuxNs6673

namespace aux_sym_4033.aux_sym_7037.AuxNs6673
open MvPolynomial aux_sym_4970.AuxStruct245
variable (K : aux_sym_4970.AuxStruct245.AuxStruct41) {Γ : AuxStruct232} {n : Γ.α → ℕ} (hn : aux_sym_4937 Γ n)
include K hn

theorem of_complex_lem_881 {d N : Γ.α → ℕ} (hd : aux_sym_4937 Γ d) {y : ∀ a, aux_sym_6119 (n a) (d a) (N a) → ℂ} (hy : aux_sym_3583 Γ y) : aux_sym_3715 Γ fun a => aux_decl_791 (y a) := by
  refine ⟨⟨d, hd, fun a => mvpoly_le_of_complex_lem_11 (y a)⟩, ?_⟩
  have m := aux_sym_192 K (Γ := Γ) (ι := fun a => Fin (n a))
  have f := aux_decl_309 K m (aux_lem_29191 K hn)
  have d' := aux_sym_4826 K m hd
  have c := aux_sym_5049 K m (aux_sym_2124 K hy)
  have x := aux_sym_4028 K (Γ := Γ) (ι := fun a => Fin (n a))
  have a := sum_prod_of_complex_lem_5 K f d' x c
  exact aux_lem_26654 a fun z => eval_sum_eq_of_complex_lem_6 (y z.1) z.2

theorem of_complex_lem_340 {d N : Γ.α → ℕ} (hd : aux_sym_4937 Γ d) (hN : aux_sym_4937 Γ N) {y : ∀ a, aux_sym_6119 (n a) (d a) (N a) → ℂ} (hy : aux_sym_3583 Γ y) : aux_sym_4950 Γ fun a => AuxNs3220 (y a) := by
  have f := aux_lem_29191 K hn
  have p := of_complex_lem_881 K hn hd hy
  have r := aux_sym_379 K hy
  refine aux_decl_314 (aux_lem_13968 K f (Φ := fun a i => ∀ x : Fin (n a) → ℂ, x i ^ N a = ∑ j, eval x (aux_decl_339 fun w => y a (.inr ((i, j), w))) * eval x (pderiv j (aux_decl_791 (y a))))
    fun Δ σ m i hi => ?_) fun a => mvpoly_complex_iff_lem_17 (y a)
  have f₁ := aux_decl_309 K m f
  refine aux_lem_8766 K f₁ (Φ := fun c x => x (i c) ^ N (σ c) = ∑ j, eval x (aux_decl_339 fun w => y (σ c) (.inr ((i c, j), w))) * eval x (pderiv j (aux_decl_791 (y (σ c)))))
    fun Θ τ m' x hx => ?_
  have M := aux_decl_406 K m m'
  have f₂ := aux_decl_309 K M f
  have i₂ := aux_lem_16437 K m' hi
  have N₂ := aux_sym_4826 K M hN
  have a1 := aux_lem_27928 K (aux_lem_27635 K hx i₂) N₂
  have a2 : aux_sym_2464 Θ fun c => ∑ j, eval (x c) (aux_decl_339 fun w => y (σ (τ c)) (.inr ((i (τ c), j), w))) * eval (x c) (pderiv j (aux_decl_791 (y (σ (τ c))))) :=
    aux_lem_21897 K f₂ (Φ := fun c j => eval (x c) (aux_decl_339 fun w => y (σ (τ c)) (.inr ((i (τ c), j), w))) * eval (x c) (pderiv j (aux_decl_791 (y (σ (τ c))))))
      fun Λ ρ m'' j hj => by
        have M' := aux_decl_406 K M m''
        have f₃ := aux_decl_309 K M' f
        have N₃ := aux_sym_4826 K M' hN
        have x₃ := aux_sym_5049 K m'' hx
        have i₃ := aux_lem_16437 K m'' i₂
        have r₃ := aux_sym_5049 K M' r
        have p₃ := aux_sym_10818 K M' p
        have q := aux_decl_71 K i₃ hj
        have c := of_complex_lem_626 K r₃ q
        have aux_sym_8407 := aux_sym_8985 K f₃ (of_complex_option_lem K f₃ N₃ c) x₃
        have aux_sym_6691 := aux_sym_8985 K f₃ (aux_lem_4350 K f₃ p₃ hj) x₃
        exact (aux_sym_8062 K aux_sym_8407 aux_sym_6691 :)
  exact (aux_eq_lem_7934 K a1 a2 :)

theorem matrix_of_mvpoly_complex_lem {g : ∀ a, Fin (n a) → Fin (n a) → ℂ} (hg : aux_sym_9930 Γ g) {F : ∀ a, MvPolynomial (Fin (n a)) ℂ} (hF : aux_sym_3715 Γ F) :
    aux_sym_3715 Γ fun a => subst (Matrix.of (g a)) (F a) := by
  have f := aux_lem_29191 K hn
  obtain ⟨N, hN, h⟩ := hF.1
  refine ⟨⟨N, hN, fun a => (mvpoly_le_of_matrix_complex_lem_3 _ _).trans (h a)⟩, ?_⟩
  have m := aux_sym_192 K (Γ := Γ) (ι := fun a => Fin (n a))
  have f₁ := aux_decl_309 K m f
  have g₁ := of_complex_lem_812 K m hg
  have F₁ := aux_sym_10818 K m hF
  have x := aux_sym_4028 K (Γ := Γ) (ι := fun a => Fin (n a))
  have v : aux_sym_3583 (Γ.aux_sym_5049 fun a => Fin (n a)) fun z (i : Fin (n z.1)) => ∑ j, g z.1 i j * z.2 j :=
    aux_lem_19627 K (Γ := Γ.aux_sym_5049 fun a => Fin (n a)) (x := fun z (i : Fin (n z.1)) => ∑ j, g z.1 i j * z.2 j) fun Δ σ m' i hi => by
      have f₂ := aux_decl_309 K m' f₁
      have r := of_complex_lem_195 K (of_complex_lem_812 K m' g₁) hi
      have x₂ := aux_sym_5049 K m' x
      refine aux_lem_21897 K f₂ (Φ := fun c j => g (σ c).1 (i c) j * (σ c).2 j) fun Θ τ m'' j hj => ?_
      have aux_sym_8407 := aux_sym_415 K m'' r hj
      have aux_sym_6691 := aux_sym_415 K m'' x₂ hj
      exact (aux_sym_8062 K aux_sym_8407 aux_sym_6691 :)
  have a := aux_sym_8985 K f₁ F₁ v
  exact aux_lem_26654 a fun z => matrix_eval_eq_of_mvpoly_lem (g z.1) (F z.1) z.2

theorem aux_sym_9643 {g g' : ∀ a, Fin (n a) → Fin (n a) → ℂ} (hg : aux_sym_9930 Γ g) (hg' : aux_sym_9930 Γ g') :
    aux_sym_4950 Γ fun a => ∀ i k, (i = k → ∑ j, g a i j * g' a j k = 1) ∧ (¬ i = k → ∑ j, g a i j * g' a j k = 0) := by
  have f := aux_lem_29191 K hn
  refine aux_lem_13968 K f (Φ := fun a i => ∀ k, (i = k → ∑ j, g a i j * g' a j k = 1) ∧ (¬ i = k → ∑ j, g a i j * g' a j k = 0)) fun Δ σ m i hi => ?_
  have f₁ := aux_decl_309 K m f
  refine aux_lem_13968 K f₁ (Φ := fun c k => (i c = k → ∑ j, g (σ c) (i c) j * g' (σ c) j k = 1) ∧ (¬ i c = k → ∑ j, g (σ c) (i c) j * g' (σ c) j k = 0))
    fun Θ τ m' k hk => ?_
  have M := aux_decl_406 K m m'
  have f₂ := aux_decl_309 K M f
  have i₂ := aux_lem_16437 K m' hi
  have e := aux_eq_lem_3000 K i₂ hk
  have s : aux_sym_2464 Θ fun c => ∑ j, g (σ (τ c)) (i (τ c)) j * g' (σ (τ c)) j (k c) :=
    aux_lem_21897 K f₂ (Φ := fun c j => g (σ (τ c)) (i (τ c)) j * g' (σ (τ c)) j (k c)) fun Λ ρ m'' j hj => by
      have M' := aux_decl_406 K M m''
      have g₃ := of_complex_lem_812 K M' hg
      have g₄ := of_complex_lem_812 K M' hg'
      have i₃ := aux_lem_16437 K m'' i₂
      have k₃ := aux_lem_16437 K m'' hk
      have aux_sym_8407 := aux_lem_27635 K (of_complex_lem_195 K g₃ i₃) hj
      have aux_sym_6691 := aux_lem_27635 K (of_complex_lem_195 K g₄ hj) k₃
      exact (aux_sym_8062 K aux_sym_8407 aux_sym_6691 :)
  have a := aux_sym_5420 K (aux_decl_375 K e (aux_eq_lem_7934 K s (complex_lem_218 K))) (aux_decl_375 K (aux_sym_6 K e) (aux_sym_3795 K s))
  exact a

theorem matrix_complex_eq_of_mvpoly_lem_6 {ι : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι) {b p : Γ.α → ℕ} (hb : aux_sym_4937 Γ b) (hp : aux_sym_4937 Γ p) {y : ∀ a, ι a → ℂ} (hy : aux_sym_3583 Γ y)
    {u : ∀ a, Fin (p a) → ℂ} (hu : aux_sym_3583 Γ u) {F : ∀ a, MvPolynomial (Fin (n a)) ℂ} (hF : aux_sym_3715 Γ F) :
    aux_sym_4950 Γ fun a => ∃ g g' : Matrix (Fin (n a)) (Fin (n a)) ℂ, g * g' = 1 ∧ (∀ i j, aux_sym_9507 (b a) (y a) (g i j)) ∧ ∀ α, aux_sym_9507 (b a) (u a) ((subst g (F a)).coeff α) := by
  have f := aux_lem_29191 K hn
  refine aux_decl_314 (aux_lem_33366 K f f (Φ := fun a g => ∃ g' : Fin (n a) → Fin (n a) → ℂ, (∀ i k, (i = k → ∑ j, g i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g i j * g' j k = 0)) ∧
    (∀ i j, aux_sym_9507 (b a) (y a) (g i j)) ∧ ∀ v, (∃ m, (subst (Matrix.of g) (F a)).coeff m = v) → aux_sym_9507 (b a) (u a) v) fun Δ σ m g hg => ?_)
    fun a => aux_iff_lem_696 (b a) (F a) (y a) (u a)
  have f₁ := aux_decl_309 K m f
  have n₁ := aux_sym_4826 K m hn
  have F₁ := aux_sym_10818 K m hF
  have s := matrix_of_mvpoly_complex_lem K n₁ hg F₁
  have a2 : aux_sym_4950 Δ fun c => ∀ i j, aux_sym_9507 (b (σ c)) (y (σ c)) (g c i j) :=
    aux_lem_13968 K f₁ (Φ := fun c i => ∀ j, aux_sym_9507 (b (σ c)) (y (σ c)) (g c i j)) fun Θ τ m' i hi => by
      have M := aux_decl_406 K m m'
      have f₂ := aux_decl_309 K M f
      have r := of_complex_lem_195 K (of_complex_lem_812 K m' hg) hi
      refine aux_lem_13968 K f₂ (Φ := fun c j => aux_sym_9507 (b (σ (τ c))) (y (σ (τ c))) (g (τ c) (i c) j)) fun Λ ρ m'' j hj => ?_
      have M' := aux_decl_406 K M m''
      have t₃ := aux_decl_309 K M' t
      have b₃ := aux_sym_4826 K M' hb
      have y₃ := aux_sym_5049 K M' hy
      have v := aux_sym_415 K m'' r hj
      exact (aux_sym_4306 K t₃ b₃ y₃ v :)
  have a3 : aux_sym_4950 Δ fun c => ∀ v, (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → aux_sym_9507 (b (σ c)) (u (σ c)) v :=
    aux_lem_8131 K (Φ := fun c v => (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → aux_sym_9507 (b (σ c)) (u (σ c)) v) fun Θ τ m' v aux_sym_6589 => by
      have M := aux_decl_406 K m m'
      have f₂ := aux_decl_309 K M f
      have s₂ := aux_sym_10818 K m' s
      have p₂ := aux_decl_309 K M (aux_lem_29191 K hp)
      have b₂ := aux_sym_4826 K M hb
      have aux_sym_2424 := aux_sym_5049 K M hu
      have aux_sym_8407 := coeff_eq_of_mvpoly_complex_lem_2 K f₂ s₂ aux_sym_6589
      have aux_sym_6691 := aux_sym_4306 K p₂ b₂ aux_sym_2424 aux_sym_6589
      exact (aux_decl_375 K aux_sym_8407 aux_sym_6691 :)
  have aux_sym_6438 := aux_sym_5420 K a2 a3
  refine aux_lem_33366 K f₁ f₁ (Φ := fun c g' => (∀ i k, (i = k → ∑ j, g c i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g c i j * g' j k = 0)) ∧
    (∀ i j, aux_sym_9507 (b (σ c)) (y (σ c)) (g c i j)) ∧ ∀ v, (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → aux_sym_9507 (b (σ c)) (u (σ c)) v) fun Θ τ m' g' hg' => ?_
  have n₂ := aux_sym_4826 K m' n₁
  have g₂ := of_complex_lem_812 K m' hg
  have aux_sym_8407 := aux_sym_9643 K n₂ g₂ hg'
  have aux_sym_6691 := aux_sym_6762 K m' aux_sym_6438
  exact (aux_sym_5420 K aux_sym_8407 aux_sym_6691 :)
end aux_sym_4033.aux_sym_7037.AuxNs6673

namespace aux_sym_4033.aux_sym_7037.AuxNs6673
open MvPolynomial aux_sym_4970.AuxStruct245
theorem aux_sym_1323 (K : aux_sym_4970.AuxStruct245.AuxStruct41) : complexDef_230 := fun _ _ _ _ t _ _ _ hb hy h => ⟨aux_decl_595 K t hb hy h, aux_lem_20696 K t hb hy h, aux_sym_4306 K t hb hy h⟩
theorem aux_sym_1492 (K : aux_sym_4970.AuxStruct245.AuxStruct41) : complexDef_58 := fun _ _ _ _ t _ _ hb hy => ⟨aux_lem_18743 K t hb hy, fun _ _ h hx => aux_lem_24363 K t hb hy h hx⟩
theorem aux_sym_4065 (K : aux_sym_4970.AuxStruct245.AuxStruct41) : complexDef_573 := by
  intro Γ n d N y hn hd hN hy
  have f := aux_lem_29191 K hn
  have a := aux_sym_10448 K (aux_lem_26799 K f hd) (aux_sym_8804 K (aux_sym_8804 K f f) (aux_lem_26799 K (option_lem_11 K f) hN))
  exact ⟨a, of_complex_lem_881 K hn hd hy, of_complex_lem_340 K hn hd hN hy⟩
theorem aux_sym_3922 (K : aux_sym_4970.AuxStruct245.AuxStruct41) (fr : complexDef_478) : mvpolyComplexDef_20 := by
  intro Γ ι _ _ t E b n y F hE hb hn hy hF
  unfold mvpolyMatrixCoeffDef_4
  refine aux_lem_4264 K hb fun Δ σ m p hp => ?_
  have f := aux_lem_29191 K hp
  refine aux_sym_8402 K f fun Θ τ m' u hu => ?_
  have M := aux_decl_406 K m m'
  have t₂ := aux_decl_309 K M t
  have E₂ := aux_sym_4826 K M hE
  have b₂ := aux_sym_4826 K M hb
  have n₂ := aux_sym_4826 K M hn
  have p₂ := aux_sym_4826 K m' hp
  have y₂ := aux_sym_5049 K M hy
  have F₂ := aux_sym_10818 K M hF
  have a1 := fr Θ _ t₂ _ _ _ _ u E₂ b₂ p₂ y₂ hu
  have a2 := matrix_complex_eq_of_mvpoly_lem_6 K n₂ t₂ b₂ p₂ y₂ hu F₂
  exact (aux_sym_5420 K a1 a2 :)
end aux_sym_4033.aux_sym_7037.AuxNs6673
