module

public import Proofs.Topology.ZmodFilterLog
public import Proofs.Finset.FinsetCardCoeffEq
import Proofs.ZMod.ZmodFinsetCard9

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [V : Val]
variable {ι κ I : Type} {s s' α α' T D lo hi x : ℕ}

lemma aux_sym_1505.aux_sym_9458 (f : aux_sym_1505) (hV : V.AuxNs149 D lo hi) (v) : aux_sym_2804 D (f.ev v) ≤ 2 := by
  rcases f with f | c
  · exact (AuxNs5954.coe _).aux_sym_9458.trans one_le_two
  · simp only [aux_sym_1505.ev, Sum.elim_inr]
    split_ifs
    exacts [aux_lem_17029 ((hV _).2.2 _), by simp]
lemma aux_sym_1505.aux_sym_2 (f : aux_sym_1505) (hV : V.AuxNs149 D lo hi) (v) : AuxNs6840 lo hi (f.ev v) := by
  rcases f with f | c
  · exact (AuxNs5954.coe _).aux_sym_2
  · simp only [aux_sym_1505.ev, Sum.elim_inr]
    split_ifs
    exacts [aux_lem_16100 _ (hV _).1 (hV _).2.1, AuxNs5954.aux_sym_62.aux_sym_2]

lemma aux_sym_5976.aux_sym_9458 {Φ : (ι → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) (hV : V.AuxNs149 D lo hi) (x) : aux_sym_2804 D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have term : ∀ a : A → F, aux_sym_2804 D (∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)) ≤ 2 ^ s := fun a =>
    calc _ ≤ _ := prod_le_of_finset_lem_17 ..
      _ ≤ ∏ _c : C, (2 : ℝ) := prod_le_prod₀ (fun _ _ => aux_sym_6881 ..) fun c _ => (rel c).aux_sym_9458 hV _
      _ ≤ 2 ^ s := by rw [prod_const, card_univ]; exact pow_le_pow_right₀ one_le_two h2
  rw [h3]
  calc _ ≤ _ := sum_le_of_finset_lem_74 ..
    _ ≤ ∑ _a : A → F, (2 : ℝ) ^ s := sum_le_sum fun a _ => term a
    _ = 2 ^ card A * 2 ^ s := by simp
    _ ≤ 2 ^ s * 2 ^ s := by gcongr; exact one_le_two
    _ = _ := by rw [← pow_add, two_mul]
lemma aux_sym_5976.aux_sym_2 {Φ : (ι → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) (hV : V.AuxNs149 D lo hi) (x) : AuxNs6840 lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, h3⟩ := h
  rw [h3]
  exact AuxNs6840.aux_sym_39 fun a _ => AuxNs6840.aux_decl_100 fun c _ => (rel c).aux_sym_2 hV _
omit V in
lemma Val.aux_lem_3301 : Val.aux_sym_209.AuxNs149 D lo hi := fun t => t.elim

lemma card_eq_lem_179 [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F}
    (ha : ∀ j, aux_sym_9419 (a · j)) (ho : ∀ i, aux_sym_9419 (o · i)) :
    aux_sym_5976 (1000 * (card J + w + 1)) fun x => aux_sym_294 (aux_sym_8261 (o x) = wt (a x)) :=
  aux_lem_18852 (AuxNs32.aux_decl_297 ha ho) (by omega)
lemma card_sum_eq_lem_19 [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, aux_sym_9419 (a · j i)) (ho : ∀ i, aux_sym_9419 (o · i)) :
    aux_sym_5976 (1000 * (card J * (v + 1) + w + 1)) fun x => aux_sym_294 (aux_sym_8261 (o x) = ∑ j, aux_sym_8261 (a x j)) :=
  aux_lem_18852 (AuxNs32.card_sum_eq_lem_28 ha ho) (by omega)
lemma card_sum_le_lem_45 {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, aux_sym_9419 (a · j)) (σ : ℕ)
    (aux_sym_5952 : card J ≤ 2 ^ T) : AuxNs5964 (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : zmodDef T → ι → F =>
      aux_sym_294 (∑ g, wt (a (x g)) ≤ σ) := aux_sym_267.mono (AuxNs32.aux_sym_3816 ha σ aux_sym_5952) (by omega)
lemma aux_lt_lem_559 [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, aux_sym_9419 (a · i))
    (ho : ∀ i, aux_sym_9419 (o · i)) : aux_sym_5976 (1000 * (n + w + 1)) fun x => aux_sym_294 (∀ j, o x j = aux_sym_294 (j.1 < aux_sym_8261 (a x))) :=
  aux_lem_18852 (AuxNs32.aux_sym_3432 ha ho) (by omega)

namespace aux_sym_4497
variable {Φ Ψ : I → (zmodDef T → ι → F) → aux_sym_7418}
lemma aux_decl_157 {Θ : (zmodDef T → ι → F) → aux_sym_7418} (h : AuxNs5964 s Θ) : aux_sym_4497 s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, 0, by simp, aux_sym_267.comp (f := fun x i => x (.inr i)) h fun _ => .aux_sym_353 _, fun _ _ => rfl⟩
lemma aux_decl_367 {f : (ι → F) → aux_sym_7418} (h : aux_sym_5976 s f) : aux_sym_4497 s 0 fun (_ : I) (x : zmodDef T → ι → F) => ∏ g, f (x g) := aux_decl_157 (aux_sym_267.loc h)
lemma mono (h : aux_sym_4497 s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : aux_sym_4497 s' α' Ψ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := h
  ⟨D, i, Θ, d, p.trans b, aux_sym_267.mono q a, fun i x => (r i x).trans (e i x)⟩
lemma aux_sym_425 {I' : Type} (h : aux_sym_4497 s α Φ) (r : I' → I) : aux_sym_4497 s α fun i => Φ (r i) :=
  let ⟨D, i, Θ, d, p, q, e⟩ := h
  ⟨D, i, Θ, fun i => d (r i), p, q, fun i => e (r i)⟩
lemma comp (h : aux_sym_4497 s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, aux_sym_9419 (f · i)) :
    aux_sym_4497 s α fun i x => Φ i fun g => f (x g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, aux_sym_267.comp (f := fun x => Sum.elim (fun i => x (.inl i)) (f fun i => x (.inr i))) q
    (by rintro (i | i); exacts [.aux_sym_353 _, (hf i).aux_sym_9758 _]), fun _ _ => by exact r _ _⟩
lemma aux_sym_9758 (h : aux_sym_4497 s α Φ) (r : ι → κ) : aux_sym_4497 s α fun i x => Φ i fun g j => x g (r j) := h.comp _ fun _ => .aux_sym_353 _
lemma mul (h : aux_sym_4497 s α Φ) (h' : aux_sym_4497 s' α' Ψ) : aux_sym_4497 (s + s') (α + α') fun i x => Φ i x * Ψ i x :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  let ⟨D', _, _, d', p', q', r'⟩ := h'
  ⟨D ⊕ D', inferInstance, _, fun i g => Sum.elim (d i g) (d' i g), by simp; omega, aux_sym_267.mul
    (aux_sym_267.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) fun i => x (.inr i)) q
      (by rintro (_ | _) <;> exact .aux_sym_353 _))
    (aux_sym_267.comp (f := fun x => Sum.elim (fun i => x (.inl (.inr i))) fun i => x (.inr i)) q'
      (by rintro (_ | _) <;> exact .aux_sym_353 _)),
    fun i x => by exact congrArg₂ (· * ·) (r i x) (r' i x)⟩
lemma aux_decl_100 {J : Type} [Fintype J] {Φ : J → I → (zmodDef T → ι → F) → aux_sym_7418} (h : ∀ j, aux_sym_4497 s α (Φ j)) :
    aux_sym_4497 (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key : ∀ S : Finset J, aux_sym_4497 (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact (aux_decl_367 (s := 0) aux_lem_2250).mono (by simp) (by simp) fun _ _ => by simp
    | insert j S hj ih =>
      exact ((h j).mul ih).mono (by rw [card_insert_of_notMem hj]; linarith)
        (by rw [card_insert_of_notMem hj]; linarith) fun _ _ => by rw [prod_insert hj]
  exact key univ
lemma aux_sym_39 [Fintype κ] {Φ : I → (zmodDef T → ι ⊕ κ → F) → aux_sym_7418} (h : aux_sym_4497 s α Φ) :
    aux_sym_4497 (card κ + s) α fun i x => ∑ b : zmodDef T → κ → F, Φ i fun g => Sum.elim (x g) (b g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, aux_sym_267.sum (aux_sym_267.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) (Sum.elim
    (fun i => x (.inl (.inr i))) fun i => x (.inr i))) q (by rintro (_ | _ | _) <;> exact .aux_sym_353 _)),
    fun _ _ => sum_congr rfl fun _ _ => by exact r _ _⟩
lemma aux_sym_6069 [Fintype κ] {Φ : I → (zmodDef T → ι ⊕ κ → F) → aux_sym_7418} (h : aux_sym_4497 s α Φ) (c : I → zmodDef T → κ → F) :
    aux_sym_4497 s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  ⟨D ⊕ κ, inferInstance, _, fun i g => Sum.elim (d i g) (c i g), by simpa,
    aux_sym_267.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i)))
      (Sum.elim (fun i => x (.inr i)) fun i => x (.inl (.inr i)))) q (by rintro (_ | _ | _) <;> exact .aux_sym_353 _),
    fun _ _ => by exact r _ _⟩
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @aux_sym_4497 V _ _ _ s α Φ) : @aux_sym_4497 V' _ _ _ s α Φ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := H
  ⟨D, i, Θ, d, p, @AuxNs5964.lift' V _ _ _ V V' h Θ q, r⟩
lemma aux_decl_189 [Fintype κ] (aux_sym_8380 : 10 ^ 8 ≤ T) {f : I → (zmodDef T × κ → F) → aux_sym_7418} (h : ∀ i, auxDef_9346 (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    aux_sym_4497 (x * T ^ 4) (x * T ^ 2) fun i (y : zmodDef T → κ → F) => f i fun p => y p.1 p.2 := by
  obtain ⟨D, i, Θ, a, b, c⟩ := aux_lem_26045 κ T x (T + 2)
    (by have := @Nat.lt_two_pow_self T; rw [pow_add]; omega) (by omega)
  choose d hd using fun i => c (f i) (h i)
  refine ⟨D, i, Θ, d, a.trans ?_, aux_sym_267.mono b ?_, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T), Nat.mul_le_mul_left (x * T) aux_sym_8380]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T ^ 3), Nat.mul_le_mul_left (x * T ^ 3) aux_sym_8380]
lemma aux_sym_262 [Fintype κ] (aux_sym_8380 : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ] {Φ : I → (zmodDef T → ι ⊕ κ → F) → aux_sym_7418} (H : aux_sym_4497 s α Φ)
    (r : μ → ι) (G : I → (zmodDef T × μ → F) → zmodDef T × κ → F) (h : ∀ i, aux_sym_6047 (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : aux_sym_4497 (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) :=
  (((aux_decl_189 aux_sym_8380 (fun i => @aux_lem_20789 Val.aux_sym_209 _ _ _ _ (h i) (Equiv.prodSumDistrib _ μ κ).symm) (by simpa) h2).aux_sym_9758
    (Sum.map r id)).mul H).aux_sym_39.mono (by omega) le_rfl fun i y =>
    (sum_congr rfl fun b _ => congrArg (· * _) (aux_eq_lem_4920 (by simp [funext_iff]))).trans
      (sum_eq_lem_921 (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) _)
end aux_sym_4497

end
end aux_sym_4249.AuxNs385
