module

public import Proofs.Topology.ZmodFilterLog5
public import Proofs.Finset.FinsetCardCoeffEq2
import Proofs.ZMod.ZmodFinsetCard34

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
  rcases f with f | c <;> simp only [aux_sym_1505.ev, Sum.elim_inl, Sum.elim_inr]
  · exact (AuxNs5954.coe _).aux_sym_9458.trans one_le_two
  · split_ifs
    exacts [aux_lem_17029 ((hV c.1).2.2 _), by norm_num]
lemma aux_sym_1505.aux_sym_2 (f : aux_sym_1505) (hV : V.AuxNs149 D lo hi) (v) : AuxNs6840 lo hi (f.ev v) := by
  rcases f with f | c <;> simp only [aux_sym_1505.ev, Sum.elim_inl, Sum.elim_inr]
  · exact (AuxNs5954.coe _).aux_sym_2
  · split_ifs
    exacts [aux_lem_16100 _ (hV c.1).1 (hV c.1).2.1, AuxNs5954.aux_sym_62.aux_sym_2]

lemma aux_sym_5976.aux_sym_9458 {Φ : (ι → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) (hV : V.AuxNs149 D lo hi) (x) :
    aux_sym_2804 D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := h
  rw [e]
  calc _ ≤ ∑ _a : A → F, ∏ _c : C, (2 : ℝ) := (sum_le_of_finset_lem_74 _ _).trans <| sum_le_sum fun a _ =>
        (prod_le_of_finset_lem_17 _ _).trans <|
          prod_le_prod₀ (fun c _ => aux_sym_6881 _ _) fun c _ => (rel c).aux_sym_9458 hV _
    _ = 2 ^ (card A + card C) := by simp [Fintype.card_fun, ZMod.card, pow_add]
    _ ≤ 2 ^ (2 * s) := pow_le_pow_right₀ one_le_two (by omega)
lemma aux_sym_5976.aux_sym_2 {Φ : (ι → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) (hV : V.AuxNs149 D lo hi) (x) : AuxNs6840 lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, e⟩ := h
  rw [e]
  exact AuxNs6840.aux_sym_39 fun a _ => AuxNs6840.aux_decl_100 fun c _ => (rel c).aux_sym_2 hV _
omit V in
lemma Val.aux_lem_3301 : Val.aux_sym_209.AuxNs149 D lo hi :=
  fun t => t.elim

lemma card_eq_lem_179 [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F}
    {o : (ι → F) → Fin w → F}
    (ha : ∀ j, aux_sym_9419 (a · j)) (ho : ∀ i, aux_sym_9419 (o · i)) :
    aux_sym_5976 (1000 * (card J + w + 1)) fun x => aux_sym_294 (aux_sym_8261 (o x) = wt (a x)) :=
  aux_lem_18852 (AuxNs32.aux_decl_297 ha ho) (by omega)
lemma card_sum_eq_lem_19 [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, aux_sym_9419 (a · j i)) (ho : ∀ i, aux_sym_9419 (o · i)) :
    aux_sym_5976 (1000 * (card J * (v + 1) + w + 1)) fun x => aux_sym_294 (aux_sym_8261 (o x) = ∑ j, aux_sym_8261 (a x j)) :=
  aux_lem_18852 (AuxNs32.card_sum_eq_lem_28 ha ho) (by generalize card J * (v + 1) = m; omega)
lemma card_sum_le_lem_45 {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, aux_sym_9419 (a · j)) (σ : ℕ)
    (aux_sym_5952 : card J ≤ 2 ^ T) : AuxNs5964 (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : zmodDef T → ι → F =>
      aux_sym_294 (∑ g, wt (a (x g)) ≤ σ) :=
  aux_lem_11290 (AuxNs32.aux_sym_3816 ha σ aux_sym_5952) (by generalize card J + (T + 1) ^ 2 = m; omega) fun _ => rfl
lemma aux_lt_lem_559 [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F}
    (ha : ∀ i, aux_sym_9419 (a · i)) (ho : ∀ i, aux_sym_9419 (o · i)) :
    aux_sym_5976 (1000 * (n + w + 1)) fun x => aux_sym_294 (∀ j, o x j = aux_sym_294 (j.1 < aux_sym_8261 (a x))) :=
  aux_lem_18852 (AuxNs32.aux_sym_3432 ha ho) (by omega)

namespace aux_sym_4497
variable {Φ Ψ : I → (zmodDef T → ι → F) → aux_sym_7418}
lemma aux_decl_157 {Θ : (zmodDef T → ι → F) → aux_sym_7418} (h : AuxNs5964 s Θ) : aux_sym_4497 s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, fun _ _ => Empty.elim, by simp,
    aux_lem_22940 (f := (· ∘ Sum.inr)) h fun i => aux_sym_9419.aux_sym_353 (Sum.inr i), fun _ _ => rfl⟩
lemma aux_decl_367 {f : (ι → F) → aux_sym_7418} (h : aux_sym_5976 s f) :
    aux_sym_4497 s 0 fun (_ : I) (x : zmodDef T → ι → F) => ∏ g, f (x g) :=
  aux_decl_157 (aux_lem_11290 (aux_lem_20457 (aux_lem_20789 h fun i => ((0 : zmodDef T), i))) le_rfl fun x => by simp)
lemma mono (h : aux_sym_4497 s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : aux_sym_4497 s' α' Ψ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  exact ⟨D, _, Θ, d, hD.trans b, aux_lem_11290 hΘ a fun _ => rfl, fun i x => Eq.trans (r i x) (e i x)⟩
lemma aux_sym_425 {I' : Type} (h : aux_sym_4497 s α Φ) (r : I' → I) : aux_sym_4497 s α fun i => Φ (r i) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := h
  exact ⟨D, _, Θ, fun i => d (r i), hD, hΘ, fun i => e (r i)⟩
lemma comp (h : aux_sym_4497 s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, aux_sym_9419 (f · i)) :
    aux_sym_4497 s α fun i x => Φ i fun g => f (x g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, aux_lem_22940 (f := fun z => Sum.elim (z ∘ Sum.inl) (f (z ∘ Sum.inr))) hΘ ?_,
    fun i x => r _ _⟩
  rintro (c | i)
  exacts [aux_sym_9419.aux_sym_353 (Sum.inl c), (hf i).aux_sym_9758 Sum.inr]
lemma aux_sym_9758 (h : aux_sym_4497 s α Φ) (r : ι → κ) : aux_sym_4497 s α fun i x => Φ i fun g j => x g (r j) :=
  h.comp (fun z j => z (r j)) fun j => aux_sym_9419.aux_sym_353 (r j)
lemma mul (h : aux_sym_4497 s α Φ) (h' : aux_sym_4497 s' α' Ψ) : aux_sym_4497 (s + s') (α + α') fun i x => Φ i x * Ψ i x := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  obtain ⟨D', _, aux_sym_2771, d', hD', h_step_42604, r'⟩ := h'
  refine ⟨D ⊕ D', _, _, fun i g => Sum.elim (d i g) (d' i g), by rw [Fintype.card_sum]; omega,
    aux_lem_7235 (aux_lem_22940 (f := fun z => Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr)) hΘ ?_)
      (aux_lem_22940 (f := fun z => Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr)) h_step_42604 ?_),
    fun i x => congrArg₂ (· * ·) (r i x) (r' i x)⟩
  all_goals rintro (c | j) <;> exact aux_sym_9419.aux_sym_353 _
lemma aux_decl_100 {J : Type} [Fintype J] {Φ : J → I → (zmodDef T → ι → F) → aux_sym_7418} (h : ∀ j, aux_sym_4497 s α (Φ j)) :
    aux_sym_4497 (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key (S : Finset J) : aux_sym_4497 (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := by
    induction S using Finset.induction_on with
    | empty => exact (aux_decl_367 (aux_lem_2250 (s := 0))).mono (by simp) (by simp) fun _ _ => by simp
    | @insert a S ha ih =>
      exact ((h a).mul ih).mono (by simp [ha, add_mul, add_comm]) (by simp [ha, add_mul, add_comm])
        fun i x => (prod_insert (f := (Φ · i x)) ha).symm
  simpa using key univ
lemma aux_sym_39 [Fintype κ] {Φ : I → (zmodDef T → ι ⊕ κ → F) → aux_sym_7418} (h : aux_sym_4497 s α Φ) :
    aux_sym_4497 (card κ + s) α fun i x => ∑ b : zmodDef T → κ → F, Φ i fun g => Sum.elim (x g) (b g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, sum_lem_71 (aux_lem_22940 (f := fun z =>
    Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr))) hΘ ?_),
    fun i x => sum_congr rfl fun b _ => r i _⟩
  rintro (c | i | k) <;> exact aux_sym_9419.aux_sym_353 _
lemma aux_sym_6069 [Fintype κ] {Φ : I → (zmodDef T → ι ⊕ κ → F) → aux_sym_7418} (h : aux_sym_4497 s α Φ) (c : I → zmodDef T → κ → F) :
    aux_sym_4497 s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D ⊕ κ, _, _, fun i g => Sum.elim (d i g) (c i g), by rw [Fintype.card_sum]; omega,
    aux_lem_22940 (f := fun z =>
      Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl ∘ Sum.inr))) hΘ ?_,
    fun i x => r i _⟩
  rintro (a | i | k) <;> exact aux_sym_9419.aux_sym_353 _
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @aux_sym_4497 V _ _ _ s α Φ) : @aux_sym_4497 V' _ _ _ s α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := H
  exact ⟨D, _, Θ, d, hD, AuxNs5964.lift' h hΘ, r⟩
lemma aux_decl_189 [Fintype κ] (aux_sym_8380 : 10 ^ 8 ≤ T) {f : I → (zmodDef T × κ → F) → aux_sym_7418}
    (h : ∀ i, auxDef_9346 (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    aux_sym_4497 (x * T ^ 4) (x * T ^ 2) fun i (y : zmodDef T → κ → F) => f i fun p => y p.1 p.2 := by
  have T1 : 100000000 ≤ T := by simpa using aux_sym_8380
  have := T.lt_two_pow_self
  obtain ⟨D, _, Θ, hD, hΘ, hU⟩ :=
    aux_lem_26045 κ T x (T + 2) (by rw [pow_succ, pow_succ]; omega) (by omega)
  choose d hd using fun i => hU (f i) (h i)
  refine ⟨D, _, Θ, d, hD.trans ?_, aux_lem_11290 hΘ ?_ fun _ => rfl, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ x * T ^ 2 := by nlinarith [Nat.mul_le_mul_left (x * T) (show 600 ≤ T by omega)]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ x * T ^ 4 := by nlinarith [Nat.mul_le_mul_left (x * T ^ 3) (show 54000000 ≤ T by omega)]
lemma aux_sym_262 [Fintype κ] (aux_sym_8380 : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ]
    {Φ : I → (zmodDef T → ι ⊕ κ → F) → aux_sym_7418} (H : aux_sym_4497 s α Φ)
    (r : μ → ι) (G : I → (zmodDef T × μ → F) → zmodDef T × κ → F) (h : ∀ i, aux_sym_6047 (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : aux_sym_4497 (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) := by
  have hp := aux_decl_189 (κ := μ ⊕ κ) aux_sym_8380
    (fun i => aux_lem_20789 (V₀ := Val.aux_sym_209) (h i) (Equiv.prodSumDistrib _ _ _).symm)
    (by simpa using h1) h2
  refine (((hp.aux_sym_9758 (Sum.map r id)).mul H).aux_sym_39).mono (Nat.add_le_add_right (by omega) _) le_rfl
    fun i y => (sum_congr rfl fun b _ => ?_).trans (sum_eq_lem_921
      (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) fun b => Φ i fun g => Sum.elim (y g) (b g))
  try dsimp only
  congr 1
  exact aux_eq_lem_4920 ⟨fun e => by ext g k; exact congrFun e (g, k), by rintro rfl; rfl⟩
end aux_sym_4497

end
end aux_sym_4249.AuxNs385
