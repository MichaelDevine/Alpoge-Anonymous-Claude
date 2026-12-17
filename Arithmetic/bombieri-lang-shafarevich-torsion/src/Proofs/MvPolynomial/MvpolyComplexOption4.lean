import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.MvPolynomial.MvpolyMatrixComplex56
import Proofs.Matrix.MatrixDetComplex3
import Proofs.Complex.ComplexSum2
import Proofs.Complex.ComplexOption
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace AuxNs2186.AuxNs1925
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4033.aux_sym_7037.AuxNs6673
open aux_sym_4033.aux_sym_7037 (auxDef_11332 aux_sym_9507 aux_sym_311 AuxNs153 AuxNs2555 aux_sym_211 aux_sym_7269)

def AuxNs459 {p c : ℕ} (b m : ℕ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ) (v : Fin c → Fin p → Fin p → ℂ) : Prop :=
  (∀ j, aux_sym_211 (u j) (v j) ≠ 0 ∧ ∀ i, AuxNs153 b τ (u j i) fun a => v j a i) ∧ AuxNs2555 b (fun _ : Unit => (0 : ℂ)) (fun j => aux_sym_7269 (aux_sym_211 (u j) (v j) ^ m / f) τ (u j) 1) fun _ _ => 0
def AuxNs382 {ι : Type} [Fintype ι] {p c : ℕ} (E b n m : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ) : Prop :=
  aux_sym_9593 E b m τ u f ∧ auxDef_11332 n y f ∧ ∀ i, auxDef_11332 n y (τ i) ∧ ∀ j, auxDef_11332 n y (u j i)
theorem aux_iff_lem_389 {ι : Type} [Fintype ι] (E b n : ℕ) (y : ι → ℂ) :
    (∃ m ≤ b, ∃ p ≤ b, ∃ c ≤ b, ∃ (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ), AuxNs382 E b n m y τ u f) ↔ aux_sym_5109 E b n y :=
  ⟨fun ⟨m, _, p, _, c, _, h⟩ => ⟨m, p, c, h⟩, fun ⟨m, p, c, τ, u, f, h⟩ => ⟨m, h.1.2.2.2.1, p, h.1.2.1, c, h.1.2.2.1, τ, u, f, h⟩⟩

variable {Γ : AuxStruct232} {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] {E b n m p c : Γ.α → ℕ} {f g : Γ.α → ℂ} (K : aux_sym_4970.AuxStruct245.AuxStruct41)
include K
theorem complex_lem_178 : aux_sym_2464 Γ fun _ => (0 : ℂ) := aux_lem_26654 (K.aux_sym_8752.2.1 Γ (fun _ => 0) (aux_sym_7769 (0 : ℤ))) fun _ => Int.cast_zero
theorem complex_lem_248 : aux_sym_3583 Γ fun a (_ : ι a) => (0 : ℂ) := complex_lem_178 K
theorem aux_lem_1981 (hf : aux_sym_2464 Γ f) (hg : aux_sym_2464 Γ g) : aux_sym_2464 Γ fun a => f a / g a := aux_sym_4033.aux_sym_7037.aux_sym_3210.aux_sym_3308 (aux_sym_4033.aux_sym_7037.aux_lem_28782 K) hf hg
theorem aux_lt_lem_1022 (h : aux_sym_4937 Γ n) : aux_sym_4950 Γ fun a => 0 < n a := aux_decl_314 (le K (aux_sym_2745 1) h) fun _ => Nat.succ_le_iff
theorem of_complex_lem_231 {x : ∀ a, ι a × κ a → ℂ} (h : aux_sym_3583 Γ x) {j : ∀ a, κ a} (hj : AuxStruct54 Γ j) : aux_sym_3583 Γ fun a l => x a (l, j a) :=
  aux_lem_19627 K (x := fun a l => x a (l, j a)) fun Δ σ μ l hl => by
    have j' := aux_lem_16437 K μ hj
    have q := aux_decl_71 K hl j'
    exact (aux_sym_415 K μ h q :)
theorem of_complex_option_lem_7 {x : ∀ a, Option (ι a) → ℂ} (h : aux_sym_3583 Γ x) : aux_sym_3583 Γ fun a => x a ∘ some :=
  aux_lem_19627 K (x := fun a => x a ∘ some) fun Δ σ μ l hl => by
    have q := aux_lem_28650 K hl
    have a := aux_sym_415 K μ h q
    exact a
theorem of_complex_lem_749 (hp : aux_sym_4937 Γ p) {u : ∀ a, Fin (p a) → ℂ} (hu : aux_sym_3583 Γ u) {x : ∀ a, Fin (p a) × Fin (p a) → ℂ} (hx : aux_sym_3583 Γ x) : aux_sym_2464 Γ fun a => aux_sym_211 (u a) fun l i => x a (l, i) :=
  aux_sym_4033.aux_sym_7037.aux_sym_3210.aux_lem_4930 K (aux_sym_4033.aux_sym_7037.aux_lem_28782 K) (v := fun a l i => x a (l, i)) hp hu hx
section
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] (t : aux_sym_6522 Γ ι) (t' : aux_sym_6522 Γ κ) (hn : aux_sym_4937 Γ n) {y : ∀ a, ι a → ℂ} (hy : aux_sym_3583 Γ y) {x : ∀ a, κ a → ℂ} (hx : aux_sym_3583 Γ x)
include t t' hn hy hx
theorem aux_lem_27358 : aux_sym_4950 Γ fun a => ∀ w, aux_sym_9507 (n a) (y a) (x a w) :=
  aux_lem_13968 K t' (Φ := fun a w => aux_sym_9507 (n a) (y a) (x a w)) fun Δ σ μ w hw => by
    have t₁ := aux_decl_309 K μ t
    have n₁ := aux_sym_4826 K μ hn
    have y₁ := aux_sym_5049 K μ hy
    have v := aux_sym_415 K μ hx hw
    exact (aux_sym_4306 K t₁ n₁ y₁ v :)
theorem aux_lem_31870 : aux_sym_4950 Γ fun a => ∀ w, auxDef_11332 (n a) (y a) (x a w) :=
  aux_lem_13968 K t' (Φ := fun a w => auxDef_11332 (n a) (y a) (x a w)) fun Δ σ μ w hw => by
    have t₁ := aux_decl_309 K μ t
    have n₁ := aux_sym_4826 K μ hn
    have y₁ := aux_sym_5049 K μ hy
    have v := aux_sym_415 K μ hx hw
    exact (aux_lem_20696 K t₁ n₁ y₁ v :)
end

section
variable (hb : aux_sym_4937 Γ b) (hm : aux_sym_4937 Γ m) (hp : aux_sym_4937 Γ p) (hc : aux_sym_4937 Γ c) {τ : ∀ a, Fin (p a) → ℂ} (hτ : aux_sym_3583 Γ τ) {u : ∀ a, Fin (c a) → Fin (p a) → ℂ} (hu : aux_sym_9930 Γ u) (hf : aux_sym_2464 Γ f)
include hb hm hp hc hτ hu hf
theorem of_complex_lem_873 {x : ∀ a, Fin (c a) → Fin (p a) × Fin (p a) → ℂ} (hx : aux_sym_9930 Γ x) : aux_sym_4950 Γ fun a => AuxNs459 (b a) (m a) (τ a) (u a) (f a) fun j l i => x a j (l, i) := by
  have yp := aux_lem_29191 K hp
  have aux_sym_3429 := aux_lem_29191 K hc
  have J : aux_sym_3583 Γ fun a j => aux_sym_211 (u a j) fun l i => x a j (l, i) :=
    aux_lem_19627 K (x := fun a j => aux_sym_211 (u a j) fun l i => x a j (l, i)) fun Δ σ μ j hj => by
      have p₁ := aux_sym_4826 K μ hp
      have u₁ := of_complex_lem_195 K (of_complex_lem_812 K μ hu) hj
      have x₁ := of_complex_lem_195 K (of_complex_lem_812 K μ hx) hj
      exact (of_complex_lem_749 K p₁ u₁ x₁ :)
  have a1 : aux_sym_4950 Γ fun a => ∀ j, (aux_sym_211 (u a j) fun l i => x a j (l, i)) ≠ 0 ∧ ∀ i, AuxNs153 (b a) (τ a) (u a j i) fun l => x a j (l, i) :=
    aux_lem_13968 K aux_sym_3429 (Φ := fun a j => (aux_sym_211 (u a j) fun l i => x a j (l, i)) ≠ 0 ∧ ∀ i, AuxNs153 (b a) (τ a) (u a j i) fun l => x a j (l, i)) fun Δ σ μ j hj => by
      have p₁ := aux_decl_309 K μ yp
      have u₁ := of_complex_lem_195 K (of_complex_lem_812 K μ hu) hj
      have x₁ := of_complex_lem_195 K (of_complex_lem_812 K μ hx) hj
      have aux_sym_8407 := aux_sym_6 K (aux_sym_3795 K (aux_sym_415 K μ J hj))
      have aux_sym_6691 : aux_sym_4950 Δ fun z => ∀ i, AuxNs153 (b (σ z)) (τ (σ z)) (u (σ z) (j z) i) fun l => x (σ z) (j z) (l, i) :=
        aux_lem_13968 K p₁ (Φ := fun z i => AuxNs153 (b (σ z)) (τ (σ z)) (u (σ z) (j z) i) fun l => x (σ z) (j z) (l, i)) fun Θ θ μ' i hi => by
          have M := aux_decl_406 K μ μ'
          have p₂ := aux_decl_309 K M yp
          have b₂ := aux_sym_4826 K M hb
          have τ₂ := aux_sym_5049 K M hτ
          have aux_sym_2424 := aux_sym_415 K μ' u₁ hi
          have x₂ := aux_sym_5049 K μ' x₁
          have x₃ := of_complex_lem_231 K x₂ hi
          exact (aux_lem_24363 K p₂ b₂ τ₂ aux_sym_2424 x₃ :)
      exact (aux_sym_5420 K aux_sym_8407 aux_sym_6691 :)
  have yb := aux_sym_10448 K (option_lem_11 K yp) (option_lem_11 K (aux_sym_10448 K yp yp))
  have B : aux_sym_3583 Γ fun a (q : Fin (c a) × (Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)))) =>
      aux_sym_7269 ((aux_sym_211 (u a q.1) fun l i => x a q.1 (l, i)) ^ m a / f a) (τ a) (u a q.1) 1 q.2 :=
    aux_lem_19627 K (x := fun a (q : Fin (c a) × (Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)))) =>
      aux_sym_7269 ((aux_sym_211 (u a q.1) fun l i => x a q.1 (l, i)) ^ m a / f a) (τ a) (u a q.1) 1 q.2) fun Δ σ μ q hq => by
      have d := (aux_iff_lem_1555 K).1 hq
      have p₁ := aux_sym_4826 K μ hp
      have m₁ := aux_sym_4826 K μ hm
      have f₁ := aux_decl_176 K μ hf
      have τ₁ := aux_sym_5049 K μ hτ
      have u₁ := of_complex_lem_195 K (of_complex_lem_812 K μ hu) d.1
      have j₁ := aux_sym_415 K μ J d.1
      have s := aux_lem_1981 K (aux_lem_27928 K j₁ m₁) f₁
      have w := aux_sym_4033.aux_sym_7037.aux_sym_3210.aux_sym_8675 K (aux_sym_4033.aux_sym_7037.aux_lem_28782 K) p₁ s τ₁ u₁ (complex_lem_218 K)
      have a := aux_lem_27635 K w d.2
      exact a
  have a2 := aux_sym_4033.aux_sym_7037.aux_lem_1491 K (aux_sym_4033.aux_sym_7037.aux_lem_28782 K) (aux_sym_1323 K) Γ (fun _ => Unit) (aux_decl_215 K) (fun a => Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a))) b c (fun _ _ => 0)
    (fun a j => aux_sym_7269 ((aux_sym_211 (u a j) fun l i => x a j (l, i)) ^ m a / f a) (τ a) (u a j) 1) (fun _ _ _ => 0) yb hb hc (complex_lem_178 K) B (complex_lem_178 K)
  have a := aux_sym_5420 K a1 a2
  exact a
theorem aux_lem_15030 (hE : aux_sym_4937 Γ E) : aux_sym_4950 Γ fun a => aux_sym_9593 (E a) (b a) (m a) (τ a) (u a) (f a) := by
  have yp := aux_lem_29191 K hp
  have aux_sym_3429 := aux_lem_29191 K hc
  have a1 : aux_sym_4950 Γ fun a => ∀ i, τ a i ≠ 0 := aux_lem_13968 K yp (Φ := fun a i => τ a i ≠ 0) fun Δ σ μ i hi => (aux_sym_6 K (aux_sym_3795 K (aux_sym_415 K μ hτ hi)) :)
  have a2 : aux_sym_4950 Γ fun a => ∃ v, AuxNs459 (b a) (m a) (τ a) (u a) (f a) v := by
    refine aux_decl_314 (aux_lem_33366 K (aux_sym_8804 K yp yp) aux_sym_3429 (Φ := fun a x => AuxNs459 (b a) (m a) (τ a) (u a) (f a) fun j l i => x j (l, i)) fun Δ σ μ x hx => ?_)
      fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨v, h⟩ => ⟨fun j q => v j q.1 q.2, h⟩⟩
    have b₁ := aux_sym_4826 K μ hb
    have m₁ := aux_sym_4826 K μ hm
    have p₁ := aux_sym_4826 K μ hp
    have c₁ := aux_sym_4826 K μ hc
    have τ₁ := aux_sym_5049 K μ hτ
    have u₁ := of_complex_lem_812 K μ hu
    have f₁ := aux_decl_176 K μ hf
    have a := of_complex_lem_873 K b₁ m₁ p₁ c₁ τ₁ u₁ f₁ hx
    exact a
  have a := aux_sym_5420 K (aux_lt_lem_1022 K hp) (aux_sym_5420 K (le K hp hb) (aux_sym_5420 K (le K hc hb) (aux_sym_5420 K (le K hm hb) (aux_sym_5420 K (aux_lem_18743 K yp hE hτ) (aux_sym_5420 K (aux_sym_6 K (aux_sym_3795 K hf)) (aux_sym_5420 K a1 a2))))))
  exact a
theorem of_complex_lem_372 [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι) (hE : aux_sym_4937 Γ E) (hn : aux_sym_4937 Γ n) {y : ∀ a, ι a → ℂ} (hy : aux_sym_3583 Γ y) :
    aux_sym_4950 Γ fun a => AuxNs382 (E a) (b a) (n a) (m a) (y a) (τ a) (u a) (f a) := by
  have yp := aux_lem_29191 K hp
  have h_step_37182 := aux_sym_8804 K (aux_lem_29191 K hc) yp
  have a1 := aux_lem_15030 K hb hm hp hc hτ hu hf hE
  have a2 := aux_lem_20696 K t hn hy hf
  have a3 := aux_lem_31870 K t yp hn hy hτ
  have aux_sym_6438 := aux_lem_31870 K t h_step_37182 hn hy (x := fun a q => u a q.1 q.2) hu
  exact aux_decl_314 (aux_sym_5420 K a1 (aux_sym_5420 K a2 (aux_sym_5420 K a3 aux_sym_6438))) fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h i => ⟨h.1 i, fun j => h.2 (j, i)⟩, fun h => ⟨fun i => (h i).1, fun q => (h q.2).2 q.1⟩⟩
end

theorem of_complex_lem_740 [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι) (hE : aux_sym_4937 Γ E) (hb : aux_sym_4937 Γ b) (hn : aux_sym_4937 Γ n) {y : ∀ a, ι a → ℂ} (hy : aux_sym_3583 Γ y) :
    aux_sym_4950 Γ fun a => aux_sym_5109 (E a) (b a) (n a) (y a) := by
  refine aux_decl_314 ?_ fun a => aux_iff_lem_389 (E a) (b a) (n a) (y a)
  refine aux_lem_4264 K hb fun Δ₁ σ₁ m₁ m hm => ?_
  have b₁ := aux_sym_4826 K m₁ hb
  refine aux_lem_4264 K b₁ fun Δ₂ σ₂ m₂ p hp => ?_
  have b₂ := aux_sym_4826 K m₂ b₁
  refine aux_lem_4264 K b₂ fun h_step_20584 σ₃ m₃ c hc => ?_
  have p₃ := aux_sym_4826 K m₃ hp
  have y₃ := aux_lem_29191 K p₃
  refine aux_sym_8402 K y₃ fun h_step_22031 σ₄ m₄ τ hτ => ?_
  have y₄ := aux_decl_309 K m₄ y₃
  have c₄ := aux_decl_309 K m₄ (aux_lem_29191 K hc)
  refine aux_lem_33366 K y₄ c₄ fun h_step_5173 σ₅ h_step_46514 u hu => ?_
  refine exists_of_complex_lem_28 K fun Δ σ h_step_18031 f hf => ?_
  have M₅ := aux_decl_406 K h_step_46514 h_step_18031
  have M₄ := aux_decl_406 K m₄ M₅
  have M₃ := aux_decl_406 K m₃ M₄
  have M₂ := aux_decl_406 K m₂ M₃
  have M := aux_decl_406 K m₁ M₂
  have b' := aux_sym_4826 K M hb
  have m' := aux_sym_4826 K M₂ hm
  have p' := aux_sym_4826 K M₃ hp
  have c' := aux_sym_4826 K M₄ hc
  have τ' := aux_sym_5049 K M₅ hτ
  have u' := of_complex_lem_812 K h_step_18031 hu
  have t' := aux_decl_309 K M t
  have E' := aux_sym_4826 K M hE
  have n' := aux_sym_4826 K M hn
  have y' := aux_sym_5049 K M hy
  have a := of_complex_lem_372 K b' m' p' c' τ' u' hf t' E' n' y'
  exact a
end AuxNs2186.AuxNs1925

theorem AuxNs2186.AuxNs1925.aux_sym_8816 (aux_sym_6199 : aux_sym_4970.AuxStruct245.AuxStruct41) : AuxNs2186.auxDef_12068 := fun _ _ _ _ t _ _ _ _ hE hb hn hy => AuxNs2186.AuxNs1925.of_complex_lem_740 aux_sym_6199 t hE hb hn hy
