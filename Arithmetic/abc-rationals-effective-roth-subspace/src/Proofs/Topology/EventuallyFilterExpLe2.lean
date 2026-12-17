module

public import Proofs.Scheme.SchemeFilterFinsetLe
import Proofs.Topology.EventuallyFilterExp
import Proofs.Topology.EventuallyFilterExp2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem AuxNs451.aux_lem_24432 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : AuxStruct18 V, F.val (aux_sym_2072 S id) ≤ F.val (aux_sym_2072 T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      AuxNs451 (aux_sym_9569 n S) (aux_sym_6806 (finset_aux (A := Fin J) univ) (aux_sym_9569 n T)) :=
  AuxNs289.eventually_filter_le_lem_56 h0 h hη

namespace AuxStruct18
variable {P : Type} (F : AuxStruct18 P)

theorem sum_le_lem_36 {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : AuxStruct18 (P ⊕ Z), G.aux_sym_254 Sum.inl = F ∧
      ∀ x : AuxNs835 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.aux_sym_254 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  exacts [AuxNs289.le_of_sum_lem_6 F σ hw1, AuxNs289.le_of_sum_lem_30 F σ hw hw1]

theorem aux_decl_448 (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧ F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (aux_sym_2072 T m) ≤ (1 - r) * F.val (aux_sym_2072 T y) + r * F.val (aux_sym_2072 T y') := by
  obtain ⟨G, hG, hle⟩ := F.sum_le_lem_36 (Z := V) (fun b : Bool => cond b r (1 - r))
    (fun b => by cases b <;> simp [hr.1, hr.2]) (by simp) fun b => cond b y' y
  have aux_sym_6193 : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← hG, aux_eq_lem_2930]
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := div_le_div_of_nonneg_right (hle (aux_sym_2072 (finset_aux (A := Bool) univ) ![a, b])) (Real.log_nonneg one_le_two)
    rw [Fintype.sum_bool, add_div, mul_div_assoc, mul_div_assoc] at this
    rw [← F.aux_eq_lem_2930, ← F.aux_eq_lem_2930]
    exact this
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h₁ : G.d (.inl (y v)) (.inr v) ≤ r * F.d (y v) (y' v) := by simpa [F.aux_sym_5506] using hd (.inl (y v)) (.inr v)
    have h₂ : G.d (.inr v) (.inl (y' v)) ≤ (1 - r) * F.d (y v) (y' v) := by
      simpa [F.aux_sym_5506] using hd (.inr v) (.inl (y' v))
    have aux_sym_9805 := G.aux_le_lem_7654 (.inl (y v)) (.inr v) (.inl (y' v))
    rw [aux_sym_6193] at aux_sym_9805
    have cn := G.aux_decl_458 (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr (by rw [aux_sym_6193]; linarith)
      (by rw [aux_sym_6193]; linarith) (.inl (m v))
    rw [aux_sym_6193, aux_sym_6193, aux_sym_6193, (h v).1, F.aux_sym_336 (y' v), (h v).2] at cn
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have aux_sym_4717 := G.log_card_le_lem_20 T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  have aux_sym_1515 := hle (aux_sym_2072 T Sum.inr)
  rw [Fintype.sum_bool] at aux_sym_1515
  simp only [Function.comp, hz, mul_zero, sum_const_zero, add_zero] at aux_sym_4717
  calc F.val (aux_sym_2072 T m) = G.val (aux_sym_2072 T (Sum.inl ∘ m)) := by rw [← hG]; rfl
    _ ≤ G.val (aux_sym_2072 T Sum.inr) := aux_sym_4717
    _ ≤ r * F.val (aux_sym_2072 T y') + (1 - r) * F.val (aux_sym_2072 T y) := aux_sym_1515
    _ = _ := add_comm ..

end AuxStruct18

end aux_sym_4249
