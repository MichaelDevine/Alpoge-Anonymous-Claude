import Proofs.MvPolynomial.MvpolyComplexOption4
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace AuxNs2186.AuxNs1925
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4033.aux_sym_7037.AuxNs6673
open aux_sym_4033.aux_sym_7037 (auxDef_11332 aux_sym_9507 aux_sym_311 AuxNs153 AuxNs2555 aux_sym_211 aux_sym_7269)

section aux_sym_4681
variable {ι : Type} [Fintype ι] {s r : ℕ} (n : ℕ) (y : ι → ℂ) (η : Fin s ⊕ Fin r → ℂ) (m : ℕ) (f : ℂ) (a : Fin n → ℂ) (η' q : Option (Fin r) → ℂ)
def aux_sym_7320 (A B : MvPolynomial (Option (Fin r)) ℂ) (i : Fin r) (v : Fin r → Fin r → ℂ) : Prop := q (some i) = 0 ∧
  (∀ j, ∃ v', AuxNs153 n (Sum.elim a (η' ∘ some)) (η (.inr j)) (Sum.elim v' (v · j))) ∧ eval η' B = η' (some i) * eval η' A * f * (Matrix.of v).det ^ m
def aux_sym_3199 : Prop := (∀ l, aux_sym_9507 n y (a l)) ∧ (∀ o, aux_sym_9507 n y (q o)) ∧ (∀ o, auxDef_11332 n (Sum.elim a η) (η' o)) ∧ (∀ o, auxDef_11332 n (Sum.elim a η') (η o)) ∧
  (∃ χ, aux_sym_2554 n y χ ∧ Irreducible χ ∧ eval η' χ = 0 ∧ eval q χ = 0 ∧ eval q (pderiv none χ) ≠ 0) ∧
  ∃ A, aux_sym_2554 n y A ∧ ∃ B, aux_sym_2554 n y B ∧ eval q B ≠ 0 ∧ ∃ i v, aux_sym_7320 n η m f a η' q A B i v
theorem aux_iff_lem_388 : (∃ a η' q, aux_sym_3199 n y η m f a η' q) ↔ aux_sym_5800 n y η m f :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    ⟨fun ⟨h1, h2, h3, h4, ⟨χ, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544⟩, A, aux_sym_10311, B, aux_sym_519, h5, i, v, aux_sym_10106⟩ => ⟨χ, A, B, i, v, h1, fun o => ⟨h2 o, h3 o⟩, h4, c1, aux_sym_10311, aux_sym_519, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, h5, aux_sym_10106⟩,
      fun ⟨χ, A, B, i, v, h1, h2, h4, c1, aux_sym_10311, aux_sym_519, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, h5, aux_sym_10106⟩ =>
        ⟨h1, fun o => (h2 o).1, fun o => (h2 o).2, h4, ⟨χ, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544⟩, A, aux_sym_10311, B, aux_sym_519, h5, i, v, aux_sym_10106⟩⟩
end aux_sym_4681

structure aux_sym_7644 (Γ : AuxStruct232) (n m s r : Γ.α → ℕ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) (f : Γ.α → ℂ) (c : ∀ a, Fin (n a) → ℂ) (η' q : ∀ a, Option (Fin (r a)) → ℂ) : Prop where
  hn : aux_sym_4937 Γ n
  hm : aux_sym_4937 Γ m
  hs : aux_sym_4937 Γ s
  hr : aux_sym_4937 Γ r
  hη : aux_sym_3583 Γ η
  hf : aux_sym_2464 Γ f
  hc : aux_sym_3583 Γ c
  aux_sym_600 : aux_sym_3583 Γ η'
  hq : aux_sym_3583 Γ q

variable {Γ : AuxStruct232} {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] {n m s r : Γ.α → ℕ} {y : ∀ a, ι a → ℂ}
  {η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ} {f : Γ.α → ℂ} {c : ∀ a, Fin (n a) → ℂ} {η' q : ∀ a, Option (Fin (r a)) → ℂ} (K : aux_sym_4970.AuxStruct245.AuxStruct41)
include K
theorem exists_of_mvpoly_complex_lem (t : aux_sym_6522 Γ ι) (t' : aux_sym_6522 Γ κ) (hn : aux_sym_4937 Γ n) (hy : aux_sym_3583 Γ y) {Φ : ∀ a, MvPolynomial (κ a) ℂ → Prop}
    (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ P : ∀ z, MvPolynomial (κ (σ z)) ℂ, aux_sym_3715 Δ P → aux_sym_4950 Δ fun z => Φ (σ z) (P z)) : aux_sym_4950 Γ fun a => ∃ P, aux_sym_2554 (n a) (y a) P ∧ Φ a P := by
  have w := aux_lem_26799 K (option_lem_11 K t') hn
  refine aux_decl_314 (aux_sym_8402 K w (Φ := fun a x => (∀ l, aux_sym_9507 (n a) (y a) (x l)) ∧ Φ a (aux_decl_339 x)) fun Δ σ μ x hx => ?_)
    fun _ => ⟨fun ⟨x, h1, h2⟩ => ⟨_, ⟨x, h1, rfl⟩, h2⟩, fun ⟨_, ⟨x, h1, e⟩, h2⟩ => ⟨x, h1, e ▸ h2⟩⟩
  have t₁ := aux_decl_309 K μ t
  have t₂ := aux_decl_309 K μ t'
  have w₁ := aux_decl_309 K μ w
  have n₁ := aux_sym_4826 K μ hn
  have y₁ := aux_sym_5049 K μ hy
  have a1 := aux_lem_27358 K t₁ w₁ n₁ y₁ hx
  have p := of_complex_option_lem K t₂ n₁ hx
  have a2 := h Δ σ μ _ p
  exact (aux_sym_5420 K a1 a2 :)

variable (D : aux_sym_7644 Γ n m s r η f c η' q)
include D
theorem aux_lem_9924 {Δ : AuxStruct232} {σ : Δ.α → Γ.α} (μ : aux_sym_328 Γ Δ σ) : aux_sym_7644 Δ (fun z => n (σ z)) (fun z => m (σ z)) (fun z => s (σ z)) (fun z => r (σ z)) (fun z => η (σ z))
    (fun z => f (σ z)) (fun z => c (σ z)) (fun z => η' (σ z)) fun z => q (σ z) :=
  ⟨(aux_sym_4826 K μ D.hn :), (aux_sym_4826 K μ D.hm :), (aux_sym_4826 K μ D.hs :), (aux_sym_4826 K μ D.hr :), (aux_sym_5049 K μ D.hη :), (aux_decl_176 K μ D.hf :), (aux_sym_5049 K μ D.hc :), (aux_sym_5049 K μ D.aux_sym_600 :), (aux_sym_5049 K μ D.hq :)⟩
theorem of_mvpoly_complex_lem_82 {A B : ∀ a, MvPolynomial (Option (Fin (r a))) ℂ} (hA : aux_sym_3715 Γ A) (hB : aux_sym_3715 Γ B) {i : ∀ a, Fin (r a)} (hi : AuxStruct54 Γ i) {v : ∀ a, Fin (r a) → Fin (r a) → ℂ} (aux_sym_6589 : aux_sym_9930 Γ v) :
    aux_sym_4950 Γ fun a => aux_sym_7320 (n a) (η a) (m a) (f a) (c a) (η' a) (q a) (A a) (B a) (i a) (v a) := by
  have yr := aux_lem_29191 K D.hr
  have aux_sym_821 := aux_lem_29191 K D.hn
  have yo := option_lem_11 K yr
  have aux_sym_7479 := aux_sym_10448 K aux_sym_821 yr
  have aux_sym_2891 := aux_lem_28650 K hi
  have a1 := aux_sym_3795 K (aux_lem_27635 K D.hq aux_sym_2891)
  have z := aux_sym_241 K aux_sym_821 D.hc (of_complex_option_lem_7 K D.aux_sym_600)
  have e := aux_sym_379 K D.hη
  have hv' : aux_sym_3583 Γ fun a (p : Fin (r a) × Fin (r a)) => v a p.1 p.2 := aux_sym_6589
  have a2 : aux_sym_4950 Γ fun a => ∀ j, ∃ v', AuxNs153 (n a) (Sum.elim (c a) (η' a ∘ some)) (η a (.inr j)) (Sum.elim v' (v a · j)) :=
    aux_lem_13968 K yr (Φ := fun a j => ∃ v', AuxNs153 (n a) (Sum.elim (c a) (η' a ∘ some)) (η a (.inr j)) (Sum.elim v' (v a · j))) fun Δ σ μ j hj => by
      have n₁ := aux_decl_309 K μ aux_sym_821
      refine aux_sym_8402 K n₁ (Φ := fun w v' => AuxNs153 (n (σ w)) (Sum.elim (c (σ w)) (η' (σ w) ∘ some)) (η (σ w) (.inr (j w))) (Sum.elim v' (v (σ w) · (j w)))) fun Θ θ μ' v' hx => ?_
      have M := aux_decl_406 K μ μ'
      have s₂ := aux_decl_309 K M aux_sym_7479
      have y₂ := aux_decl_309 K M aux_sym_821
      have n₂ := aux_sym_4826 K M D.hn
      have z₂ := aux_sym_5049 K M z
      have j₂ := aux_lem_16437 K μ' hj
      have e₂ := aux_sym_415 K M e j₂
      have v₂ := aux_sym_5049 K M hv'
      have v₃ := of_complex_lem_231 K v₂ j₂
      have h_step_5194 := aux_sym_241 K y₂ hx v₃
      have a := aux_lem_24363 K s₂ n₂ z₂ e₂ h_step_5194
      exact a
  have d := (aux_sym_4033.aux_sym_7037.aux_lem_28782 K).2.2.2 Γ r (fun a p => v a p.1 p.2) D.hr hv'
  have a3 := aux_eq_lem_7934 K (aux_sym_8985 K yo hB D.aux_sym_600) (aux_sym_8062 K (aux_sym_8062 K (aux_sym_8062 K (aux_lem_27635 K D.aux_sym_600 aux_sym_2891) (aux_sym_8985 K yo hA D.aux_sym_600)) D.hf) (aux_lem_27928 K d D.hm))
  have a := aux_sym_5420 K a1 (aux_sym_5420 K a2 a3)
  exact a
theorem exists_of_mvpoly_complex_lem_4 {A B : ∀ a, MvPolynomial (Option (Fin (r a))) ℂ} (hA : aux_sym_3715 Γ A) (hB : aux_sym_3715 Γ B) :
    aux_sym_4950 Γ fun a => ∃ i v, aux_sym_7320 (n a) (η a) (m a) (f a) (c a) (η' a) (q a) (A a) (B a) i v := by
  have yr := aux_lem_29191 K D.hr
  refine aux_decl_477 K yr fun Δ σ μ i hi => ?_
  have y₁ := aux_decl_309 K μ yr
  refine aux_lem_33366 K y₁ y₁ fun Θ θ μ' v aux_sym_6589 => ?_
  have M := aux_decl_406 K μ μ'
  have D' := aux_lem_9924 K D M
  have A' := aux_sym_10818 K M hA
  have B' := aux_sym_10818 K M hB
  have i' := aux_lem_16437 K μ' hi
  have a := of_mvpoly_complex_lem_82 K D' A' B' i' aux_sym_6589
  exact a
theorem aux_lem_5200 (t : aux_sym_6522 Γ ι) (hy : aux_sym_3583 Γ y) : aux_sym_4950 Γ fun a => aux_sym_3199 (n a) (y a) (η a) (m a) (f a) (c a) (η' a) (q a) := by
  have yr := aux_lem_29191 K D.hr
  have aux_sym_821 := aux_lem_29191 K D.hn
  have yo := option_lem_11 K yr
  have ye := aux_sym_10448 K (aux_lem_29191 K D.hs) yr
  have a1 := aux_lem_27358 K t aux_sym_821 D.hn hy D.hc
  have a2 := aux_lem_27358 K t yo D.hn hy D.hq
  have a3 := aux_lem_31870 K (aux_sym_10448 K aux_sym_821 ye) yo D.hn (aux_sym_241 K aux_sym_821 D.hc D.hη) D.aux_sym_600
  have aux_sym_6438 := aux_lem_31870 K (aux_sym_10448 K aux_sym_821 yo) ye D.hn (aux_sym_241 K aux_sym_821 D.hc D.aux_sym_600) D.hη
  have aux_sym_6135 := exists_of_mvpoly_complex_lem K t yo D.hn hy (Φ := fun a χ => Irreducible χ ∧ eval (η' a) χ = 0 ∧ eval (q a) χ = 0 ∧ eval (q a) (pderiv none χ) ≠ 0) fun Δ σ μ χ hχ => by
    have D' := aux_lem_9924 K D μ
    have o := aux_decl_309 K μ yo
    have aux_sym_8407 := ((K.aux_sym_5331 Δ _ o).2 χ hχ).2.2
    have aux_sym_6691 := aux_sym_3795 K (aux_sym_8985 K o hχ D'.aux_sym_600)
    have aux_sym_5404 := aux_sym_3795 K (aux_sym_8985 K o hχ D'.hq)
    have d := aux_lem_4350 K o hχ (option_lem_21 K (Γ := Δ) (ι := fun z => Fin (r (σ z))))
    have aux_sym_9087 := aux_sym_6 K (aux_sym_3795 K (aux_sym_8985 K o d D'.hq))
    have a := aux_sym_5420 K aux_sym_8407 (aux_sym_5420 K aux_sym_6691 (aux_sym_5420 K aux_sym_5404 aux_sym_9087))
    exact a
  have aux_sym_1912 := exists_of_mvpoly_complex_lem K t yo D.hn hy (Φ := fun a A => ∃ B, aux_sym_2554 (n a) (y a) B ∧ eval (q a) B ≠ 0 ∧ ∃ i v, aux_sym_7320 (n a) (η a) (m a) (f a) (c a) (η' a) (q a) A B i v) fun Δ σ μ A hA => by
    have t₁ := aux_decl_309 K μ t
    have o₁ := aux_decl_309 K μ yo
    have n₁ := aux_sym_4826 K μ D.hn
    have y₁ := aux_sym_5049 K μ hy
    have a := exists_of_mvpoly_complex_lem K t₁ o₁ n₁ y₁ (Φ := fun z B => eval (q (σ z)) B ≠ 0 ∧
      ∃ i v, aux_sym_7320 (n (σ z)) (η (σ z)) (m (σ z)) (f (σ z)) (c (σ z)) (η' (σ z)) (q (σ z)) (A z) B i v) fun Θ θ μ' B hB => by
      have M := aux_decl_406 K μ μ'
      have D' := aux_lem_9924 K D M
      have o := aux_decl_309 K M yo
      have A' := aux_sym_10818 K μ' hA
      have aux_sym_8407 := aux_sym_6 K (aux_sym_3795 K (aux_sym_8985 K o hB D'.hq))
      have aux_sym_6691 := exists_of_mvpoly_complex_lem_4 K D' A' hB
      have a := aux_sym_5420 K aux_sym_8407 aux_sym_6691
      exact a
    exact a
  have a := aux_sym_5420 K a1 (aux_sym_5420 K a2 (aux_sym_5420 K a3 (aux_sym_5420 K aux_sym_6438 (aux_sym_5420 K aux_sym_6135 aux_sym_1912))))
  exact a
omit D in
theorem aux_lem_11037 (t : aux_sym_6522 Γ ι) (hn : aux_sym_4937 Γ n) (hm : aux_sym_4937 Γ m) (hs : aux_sym_4937 Γ s) (hr : aux_sym_4937 Γ r) (hy : aux_sym_3583 Γ y) (hη : aux_sym_3583 Γ η) (hf : aux_sym_2464 Γ f) :
    aux_sym_4950 Γ fun a => aux_sym_5800 (n a) (y a) (η a) (m a) (f a) := by
  have aux_sym_821 := aux_lem_29191 K hn
  have yo := option_lem_11 K (aux_lem_29191 K hr)
  refine aux_decl_314 ?_ fun a => aux_iff_lem_388 (n a) (y a) (η a) (m a) (f a)
  refine aux_sym_8402 K aux_sym_821 fun Δ₁ σ₁ m₁ c hc => ?_
  have o₁ := aux_decl_309 K m₁ yo
  refine aux_sym_8402 K o₁ fun Δ₂ σ₂ m₂ η' aux_sym_600 => ?_
  have o₂ := aux_decl_309 K m₂ o₁
  refine aux_sym_8402 K o₂ fun Δ σ m₃ q hq => ?_
  have M₂ := aux_decl_406 K m₂ m₃
  have M := aux_decl_406 K m₁ M₂
  have t' := aux_decl_309 K M t
  have y' := aux_sym_5049 K M hy
  have D : aux_sym_7644 Δ (fun z => n (σ₁ (σ₂ (σ z)))) (fun z => m (σ₁ (σ₂ (σ z)))) (fun z => s (σ₁ (σ₂ (σ z)))) (fun z => r (σ₁ (σ₂ (σ z)))) (fun z => η (σ₁ (σ₂ (σ z))))
      (fun z => f (σ₁ (σ₂ (σ z)))) (fun z => c (σ₂ (σ z))) (fun z => η' (σ z)) q :=
    ⟨(aux_sym_4826 K M hn :), (aux_sym_4826 K M hm :), (aux_sym_4826 K M hs :), (aux_sym_4826 K M hr :), (aux_sym_5049 K M hη :), (aux_decl_176 K M hf :), (aux_sym_5049 K M₂ hc :), (aux_sym_5049 K m₃ aux_sym_600 :), hq⟩
  have a := aux_lem_5200 K D t' y'
  exact a
end AuxNs2186.AuxNs1925

theorem AuxNs2186.AuxNs1925.aux_lem_28900 (aux_sym_6199 : aux_sym_4970.AuxStruct245.AuxStruct41) : AuxNs2186.complexDef_249 := fun _ _ _ _ t _ _ _ _ _ _ _ hn hm hs hr hy hη hf => AuxNs2186.AuxNs1925.aux_lem_11037 aux_sym_6199 t hn hm hs hr hy hη hf
