import Proofs.NumberField.NumberFieldMvpolyMatrix127
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero14
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero15
import Proofs.MvPolynomial.MvpolyPolyIdeal51

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.U.aux_sym_3730
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (AuxNs3849)
open aux_sym_2832.aux_sym_7288 (ht aux_sym_7418)
open AuxNs1671.R (aux_sym_360)
open NumberField aux_sym_6671.H.AuxNs6496 Height Module

abbrev AuxNs51 (O : ValuationSubring ℂ) : Prop := ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
theorem aux_sym_303 {O : ValuationSubring ℂ} {N : ℕ} (h : ¬ O.valuation (N : ℂ) < 1) : O.valuation (N : ℂ) = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O N)) (not_lt.1 h)
theorem aux_sym_5049 {k : AuxStruct297} {O O' : ValuationSubring ℂ} (h : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) {N : ℕ}
    (e : O.valuation (N : ℂ) = 1) : O'.valuation (N : ℂ) = 1 := by
  have := (aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem O (algebraMap k ℂ) (N : k) 1).2 (by simpa using e)
  rw [← h, aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem] at this
  simpa using this
def aux_sym_9861 (k : AuxStruct297) (x : k) (A : ℕ) : aux_sym_360 := fun O =>
  ∃ π : k, O.valuation (π : ℂ) < 1 ∧ O.valuation (x : ℂ) ≤ O.valuation (π : ℂ) ^ A
def aux_sym_5258 (η : ℝ) (x : ℂ) : Prop := ∀ (k : AuxStruct297) [NumberField k] (a : k), (a : ℂ) = x → logHeight₁ a ≤ finrank ℚ k * η
section
variable {k : AuxStruct297} [NumberField k]
theorem aux_sym_295 : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
theorem aux_lem_11278 {P Q : aux_sym_360} {t t' : ℝ} (h : aux_sym_7418 k P t) (i : ∀ O, Q O → P O) (le : t ≤ t') : aux_sym_7418 k Q t' := fun S hS =>
  (h S fun v aux_sym_6589 => (hS v aux_sym_6589).imp fun O x => ⟨i O x.1, x.2⟩).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
theorem aux_lem_28700 (wt : aux_sym_2832.aux_sym_7288.aux_sym_10314) {Q : aux_sym_360} (h : ∀ O, ¬ Q O) : aux_sym_7418 k Q 0 :=
  (wt k).1 Empty ∅ (·.elim) (·.elim) Q (·.elim) fun O _ q => (h O q).elim
theorem complex_lt_lem_16 (wt : aux_sym_2832.aux_sym_7288.aux_sym_10314) {N : ℕ} (h : 0 < N) : aux_sym_7418 k (fun O => O.valuation (N : ℂ) < 1) N :=
  aux_lem_11278 ((wt k).2.1 N h) (fun _ => id) (Real.log_le_self N.cast_nonneg)
theorem aux_sym_7269 (wt : aux_sym_2832.aux_sym_7288.aux_sym_10314) {k' : AuxStruct297} [NumberField k'] {x : k'} {A e : ℕ} {H : ℝ} (le : k ≤ k') (r : finrank ℚ k' ≤ e * finrank ℚ k)
    (aux_sym_2105 : 0 < A) (x0 : x ≠ 0) (h : logHeight₁ x ≤ finrank ℚ k' * H) : aux_sym_7418 k (aux_sym_9861 k' x A) (e * H / A) :=
  aux_lem_11278 (((wt k).2.2.2 k' _ _ e le).2 r ((wt k').2.2.1 x A x0 aux_sym_2105)) (fun _ => id) (by
    have := (div_le_iff₀' aux_sym_295).2 h
    rw [mul_div_assoc]; gcongr)
variable (k) in
def AuxStruct21 (W : aux_sym_360 → Prop) (n : ℕ) (b : ℝ) (𝒬 : aux_sym_360) : Prop :=
  ∃ ℱ : Finset aux_sym_360, ℱ.card ≤ n ∧ aux_sym_7418 k (fun O => 𝒬 O ∧ ∀ s ∈ ℱ, ¬ s O) b ∧ ∀ s ∈ ℱ, W s
namespace AuxStruct21
variable {W W' : aux_sym_360 → Prop} {n n' : ℕ} {b b' : ℝ} {𝒬 : aux_sym_360}
theorem aux_sym_62 (wt : aux_sym_2832.aux_sym_7288.aux_sym_10314) (h : W 𝒬) : AuxStruct21 k W 1 0 𝒬 :=
  ⟨{𝒬}, by simp, aux_lem_28700 wt fun O a => a.2 _ (Finset.mem_singleton_self _) a.1, by simpa⟩
theorem mono (h : AuxStruct21 k W n b 𝒬) (w : ∀ s, W s → W' s) (e : n ≤ n') (f : b ≤ b') : AuxStruct21 k W' n' b' 𝒬 :=
  let ⟨F, x, y, z⟩ := h; ⟨F, x.trans e, aux_lem_11278 y (fun _ => id) f, fun s a => w s (z s a)⟩
theorem aux_lem_9 (wt : aux_sym_2832.aux_sym_7288.aux_sym_10314) {ι : Type} [Fintype ι] (R : ι → aux_sym_360) (aux_sym_3389 : 0 ≤ b) (h : ∀ O, AuxNs51 O → 𝒬 O → ∃ i, R i O)
    (o : ∀ i, (∃ O, R i O) → AuxStruct21 k W n b (R i)) : AuxStruct21 k W (Fintype.card ι * n) (Fintype.card ι * b) 𝒬 := by
  classical
  choose F x y z using fun i => show AuxStruct21 k W n b (R i) from (em _).elim (o i) fun e =>
    ⟨∅, Nat.zero_le _, aux_lem_11278 (aux_lem_28700 wt (not_exists.1 e)) (fun _ a => a.1) aux_sym_3389, by simp⟩
  exact ⟨Finset.univ.biUnion F, Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => x i).trans (by simp)),
    aux_lem_11278 ((wt k).1 ι Finset.univ _ (fun _ => b) _ (fun i _ => y i) fun O p a => (h O p a.1).imp fun i d => ⟨Finset.mem_univ i, d,
      fun s c => a.2 s (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, c⟩)⟩) (fun _ => id) (by simp),
    fun s a => let ⟨i, _, c⟩ := Finset.mem_biUnion.1 a; z i s c⟩
theorem aux_lem_284 (wt : aux_sym_2832.aux_sym_7288.aux_sym_10314) {R : aux_sym_360} (o : aux_sym_7418 k R b) (o' : AuxStruct21 k W n b' fun O => 𝒬 O ∧ ¬ R O) : AuxStruct21 k W n (b + b') 𝒬 :=
  let ⟨F, x, y, z⟩ := o'
  ⟨F, x, aux_lem_11278 ((wt k).1 Bool Finset.univ (cond · R fun O => (𝒬 O ∧ ¬ R O) ∧ ∀ s ∈ F, ¬ s O) (cond · b b')
    (fun O => 𝒬 O ∧ ∀ s ∈ F, ¬ s O) (fun t _ => by cases t; exacts [y, o]) fun O _ a => (em (R O)).elim
      (fun r => ⟨true, Finset.mem_univ _, r⟩) fun r => ⟨false, Finset.mem_univ _, ⟨a.1, r⟩, a.2⟩) (fun _ => id) (by simp), z⟩
end AuxStruct21

theorem aux_sym_4184 (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) (x : k) : aux_sym_2832.aux_sym_7288.complexDef_631 ![(x : ℂ), 1] = logHeight₁ x / finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
    fun i => by fin_cases i <;> simp, by rw [div_mul_cancel₀ _ aux_sym_295.ne', logHeight₁_eq_logHeight]⟩).1
theorem aux_lem_28744 (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) {κ : Type} [Fintype κ] (ξ : κ → k) (i : κ) (σ : ℂ ≃+* ℂ) : aux_sym_5258 (ht ξ) (σ (ξ i)) := fun k' _ a e => by
  have := (h0.1 _ ![(ξ i : ℂ), 1]).2.2.1 σ
  rw [show (fun j => σ (![(ξ i : ℂ), 1] j)) = ![(a : ℂ), 1] from funext fun j => by fin_cases j <;> simp [e], aux_sym_4184 h0, aux_sym_4184 h0] at this
  exact (div_le_iff₀' aux_sym_295).1 (this.trans_le (div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun i => logHeight₁ (ξ i))
    (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)) aux_sym_295.le))
theorem aux_le_lem_5075 {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _) aux_sym_295.le
theorem aux_sym_2116 {m : ℕ} {y : Fin m → k} {H b : ℝ} (h : ∀ i, logHeight₁ (y i) ≤ H) (e : m * H ≤ finrank ℚ k * b) : ht y ≤ b :=
  (div_le_iff₀' aux_sym_295).2 ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by simpa using e))
theorem aux_sym_1264 {H : ℝ} (d : (finrank ℚ k : ℝ) ≤ H) (x y : k) : logHeight₁ (x + y) ≤ logHeight₁ x + logHeight₁ y + H := by
  have a := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at a
  have := mul_le_of_le_one_right (aux_sym_295 (k := k)).le (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
  linarith
theorem aux_lem_25636 {H : ℝ} (d : (finrank ℚ k : ℝ) ≤ H) (b : k) (n : ℕ) : ∀ c : ℕ → k, (∀ i ≤ n, logHeight₁ (c i) ≤ H) →
    logHeight₁ (∑ i ∈ Finset.range (n + 1), c i * b ^ i) ≤ n * logHeight₁ b + (2 * n + 1) * H := by
  induction n with
  | zero => intro c h; simpa using h 0 le_rfl
  | succ n ih =>
    intro c h
    have := ih (fun i => c (i + 1)) fun i a => h _ (Nat.succ_le_succ a)
    simp only [Finset.sum_range_succ' _ (n + 1), pow_zero, mul_one, pow_succ b, ← mul_assoc, ← Finset.sum_mul]
    generalize ∑ i ∈ Finset.range (n + 1), c (i + 1) * b ^ i = S at this ⊢
    push_cast
    linarith [aux_sym_1264 d (S * b) (c 0), logHeight₁_mul_le S b, h 0 (Nat.zero_le _)]
end
def aux_sym_4990 (κ : Type) : Subring (MvPolynomial κ ℤ) where
  carrier := {f | ∃ g : ℕ, ∀ (k : AuxStruct297) [NumberField k] (u : κ → k) (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) →
    logHeight₁ (aeval u f) ≤ g * H}
  mul_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g', fun k _ u H d h => by
    rw [map_mul, Nat.cast_add, add_mul]; exact (logHeight₁_mul_le _ _).trans (add_le_add (a k u H d h) (b k u H d h))⟩
  one_mem' := ⟨0, fun k _ u H d h => by simp⟩
  add_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g' + 1, fun k _ u H d h => by
    rw [map_add]; push_cast; exact (aux_sym_1264 d _ _).trans (by linarith [a k u H d h, b k u H d h])⟩
  zero_mem' := ⟨0, fun k _ u H d h => by simp⟩
  neg_mem' := fun ⟨g, a⟩ => ⟨g, fun k _ u H d h => by rw [map_neg, logHeight₁_neg]; exact a k u H d h⟩
theorem aux_sym_10215 {κ : Type} (f : MvPolynomial κ ℤ) : f ∈ aux_sym_4990 κ := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [eq_intCast]; exact intCast_mem _ a
  | add p q a b => exact add_mem a b
  | mul_X p i a => exact mul_mem a ⟨1, fun k _ u H d h => by simpa using h i⟩
theorem aux_sym_1417 {κ : Type} {q : Polynomial (MvPolynomial κ ℤ)} (hq : q.Monic) : ∃ g : ℕ, ∀ (k : AuxStruct297) [NumberField k] (u : κ → k) (b : k)
    (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) → q.eval₂ (aux_sym_1037 u) b = 0 → logHeight₁ b ≤ g * H := by
  choose g hg using fun i => aux_sym_10215 (q.coeff i)
  obtain ⟨G, hG⟩ : ∃ G, ∀ i < q.natDegree, g i ≤ G :=
    ⟨(Finset.range q.natDegree).sup g, fun i a => Finset.le_sup (Finset.mem_range.2 a)⟩
  refine ⟨(2 * q.natDegree + 1) * (G + 1), fun k _ u b H d h e => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one, one_mul] at e
  generalize q.natDegree = n at hG e ⊢
  rcases n with _ | n
  · simp at e
  have H0 := (aux_sym_295.trans_le d).le
  have aux_sym_4746 := mul_nonneg G.cast_nonneg H0
  have := aux_lem_25636 (H := (G + 1) * H) (by linarith) b n (fun i => aux_sym_1037 u (q.coeff i)) fun i a => (hg i k u H d h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (hG i (Nat.lt_succ_of_le a)).trans (Nat.le_succ G)) H0)
  rw [eq_neg_of_add_eq_zero_left e, logHeight₁_neg, logHeight₁_pow] at this
  push_cast at this ⊢
  linarith

variable {D : AuxStruct54} (C : D.AuxNs171) (ζ : ℂ) (m₀ m c : ℕ)
def aux_sym_995 (B : ℕ) (η : ℝ) (k : AuxStruct297) (y : aux_sym_3583 D.n ℝ) (s : aux_sym_360) : Prop :=
  ∃ (I : AuxStruct7 C m) (x : _) (k' : AuxStruct297) (_ : NumberField k') (y' : Fin m → k'), k ≤ k' ∧ x false = y ∧ aux_sym_6738 I ζ x (fun i => y' i) ∧
    y' I.z ≠ 0 ∧ finrank ℚ k' ≤ B * finrank ℚ k ∧ ht y' ≤ B * (η + 1) ∧ ∀ P', B ≤ P' → Is I P' y' ∧ AuxNs1671.R.algHomPrimeComplexDef I ζ m₀ c P' x y' s
variable {C ζ m₀ m c}
theorem aux_sym_995.mono {B B' c' : ℕ} {η : ℝ} {k y s} (h : aux_sym_995 C ζ m₀ m c B η k y s) (aux_sym_5940 : 0 ≤ η) (e : B ≤ B') (f : c ≤ c') :
    aux_sym_995 C ζ m₀ m c' B' η k y s := by
  obtain ⟨I, x, k, _, y', w, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := h
  refine ⟨I, x, k, ‹_›, y', w, a1, a2, a3, aux_sym_6438.trans (Nat.mul_le_mul_right _ e), aux_sym_6135.trans (by gcongr),
    fun P p => (aux_sym_1912 P (e.trans p)).imp_right fun g => ⟨g.1, fun l Y Λ aux_sym_8407 aux_sym_6691 aux_sym_5404 => ?_⟩⟩
  obtain ⟨N, d1, d2, d3⟩ := g.2 l Y Λ aux_sym_8407 aux_sym_6691 aux_sym_5404
  exact ⟨N, d1, d2.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) f)), d3⟩
theorem of_number_field_ring_hom_lem_13 (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) {y} {k : AuxStruct297} [NumberField k] {ξ} (h : AuxNs1671.complexDef_542 C y k ξ) (c₀ c) (σ : ℂ ≃+* ℂ) :
    aux_sym_5258 (ht ξ) (σ (aux_sym_138 (C.θ 3) c₀ y c)) := (show (ξ (c, c₀) : ℂ) = aux_sym_138 (C.θ 3) c₀ y c from h.2 _) ▸ aux_lem_28744 h0 ξ _ σ

end aux_sym_6671.H.U.aux_sym_3730
