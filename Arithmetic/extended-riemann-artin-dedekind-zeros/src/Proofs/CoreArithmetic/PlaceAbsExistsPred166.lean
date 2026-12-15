module

public import Proofs.CombinatoricsGraph.PlaceCoreArithmeticEq

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.Place
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {J : Type} [Fintype J] {b : ℕ}

def IsAbsExistsPred166 (c : ℕ) : Prop := ∀ (J absSumDef_12 Kv : Type) [Fintype J] [Fintype absSumDef_12] [Fintype Kv] (q : ℕ), 0 < q →
  ∃ μ : (Bool × J × Option absSumDef_12 → F) → J → Option J,
    (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
    (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
      ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
    (∀ k (γ : absSumDef_12 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
      q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
    TensorLiouvilleNs122 (c * q ^ 2 * card J * (card absSumDef_12 + card Kv + 1)) fun x : Bool × J × Option absSumDef_12 ⊕ J ⊕ Bool × J × Kv → F =>
      propIndicator ((∀ a, x (.inr (.inl a)) = propIndicator (μ (fun p => x (.inl p)) a ≠ none)) ∧
        ∀ s v, x (.inr (.inr (true, s, v))) = IsSumEqZeroPred6 (fun _ => 1) (μ fun p => x (.inl p))
          (fun a => x (.inr (.inr (false, a, v)))) (some s))

def arithmeticAction (γ : Fin b → F) (t : Option (Fin b)) : F := t.elim 1 γ

lemma core_arithmetic_iff_lem_634 {r : Option (Fin b) → F} {γ : Fin b → F} : r = arithmeticAction γ ↔ r none = 1 ∧ ∀ t, r (some t) = γ t := by
  simp [funext_iff, Option.forall, arithmeticAction]

def combinatoricsGraphDef_36 (p : J → Prop) : ℕ := #{a | p a}
lemma abs_ne_lem_62 (p : J → Prop) [DecidablePred p] : #{a | p a} = combinatoricsGraphDef_36 p := by unfold combinatoricsGraphDef_36; congr

lemma core_arithmetic_ne_lem_188 {R : Type} (c k : J → R) (μ : J → Option J) (hμ : ∀ a s, μ a = some s → c a = k s) (r : R) :
    combinatoricsGraphDef_36 (fun a => c a = r ∧ μ a = none) + combinatoricsGraphDef_36 (k · = r) ≤ combinatoricsGraphDef_36 (c · = r) + combinatoricsGraphDef_36 fun s => k s = r ∧ ∀ a, μ a ≠ some s := by
  have h1 := card_filter_add_card_filter_not (s := ({a | c a = r} : Finset J)) fun a => μ a = none
  have h2 := card_filter_add_card_filter_not (s := ({s | k s = r} : Finset J)) fun s => ∀ a, μ a ≠ some s
  have h3 : #{s | k s = r ∧ ¬ ∀ a, μ a ≠ some s} ≤ #{a | c a = r ∧ ¬ μ a = none} := by
    refine card_le_card_of_surjOn (fun a => (μ a).getD a) fun s hs => ?_
    obtain ⟨e, n⟩ := (mem_filter.1 hs).2
    obtain ⟨a, ha⟩ := not_forall.1 n
    have ha := not_not.1 ha
    exact ⟨a, by simp [hμ a s ha, e, ha], by simp [ha]⟩
  simp only [filter_filter, abs_ne_lem_62] at h1 h2 h3
  omega

lemma core_arithmetic_le_lem_3768 {B q m : ℕ} (S : J → Prop) (key : J → Fin b → F) (h1 : ∀ a, S a → matrixDef_726 (key a) < B)
    (h2 : ∀ γ, matrixDef_726 γ < B → q * combinatoricsGraphDef_36 (fun a => S a ∧ key a = γ) ≤ m) : q * combinatoricsGraphDef_36 S ≤ B * m := by
  rw [combinatoricsGraphDef_36, card_eq_sum_card_fiberwise (f := key) (t := {γ | matrixDef_726 γ < B}) fun a ha => by
    simpa using h1 a (by simpa using ha), mul_sum]
  simp only [filter_filter, abs_ne_lem_62]
  refine (sum_le_card_nsmul _ _ m fun γ hγ => h2 γ (mem_filter.1 hγ).2).trans (Nat.mul_le_mul_right _ ?_)
  exact (card_le_card_of_injOn matrixDef_726 (fun γ hγ => by simpa using hγ) inj_eq_lem_192.injOn).trans (card_range B).le

lemma core_arithmetic_exists_lem_218 {N B q : ℕ} (hq : 0 < q) (hB : 0 < B) (hN : q ≤ N) : ∃ a ≤ N, N ≤ 2 ^ (Nat.log 2 q + 1) * a ∧
    q * a ≤ 3 * (B * N) ∧ ∀ n ≤ N, q * n ≤ B * (2 * N) → n ≤ a := by
  have h1 := Nat.lt_pow_succ_log_self one_lt_two q
  have h2 := Nat.div_mul_le_self (B * (2 * N)) q
  have h3 := Nat.lt_mul_div_succ (B * (2 * N)) hq
  have h4 := Nat.le_mul_of_pos_left N hB
  refine ⟨min N (B * (2 * N) / q + 1), min_le_left .., ?_, ?_, fun n h h' => le_min h ?_⟩
  · rcases min_choice N (B * (2 * N) / q + 1) with e | e <;> rw [e]
    · exact Nat.le_mul_of_pos_left _ (by positivity)
    · exact le_trans (by nlinarith) (h3.le.trans (Nat.mul_le_mul_right _ h1.le))
  · nlinarith [Nat.mul_le_mul_left q (min_le_right N (B * (2 * N) / q + 1))]
  · exact ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])).trans (Nat.le_succ _)

structure ConvexMeasureNs1152 {J' : Type} (k c : J → Option (Fin b) → F) (φ : J → Option (J ⊕ J')) : Prop where
  inj : CoreArithmeticNs1640 φ
  total : ∀ a, c a none = 1 → φ a ≠ none
  key : ∀ a s, φ a = some (.inl s) → c a = k s ∧ c a none = 1

def IsCoreArithmeticLePred2 (B q : ℕ) (k c : J → Option (Fin b) → F) : Prop := (∀ a, c a none = 1 → matrixDef_726 (fun t => c a (some t)) < B) ∧
  ∀ γ, matrixDef_726 γ < B → q * combinatoricsGraphDef_36 (c · = arithmeticAction γ) ≤ q * combinatoricsGraphDef_36 (k · = arithmeticAction γ) + card J

def CoreArithmeticNs3234 {J' : Type} (Kv : Type) (s : ℕ) (CoreArithmeticNs3170 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
    (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')) : Prop :=
  TensorLiouvilleNs122 s fun x : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F =>
    propIndicator (CoreArithmeticNs3170 (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) ∧ ∀ p r, x (.inl (.inr p, r)) =
      matrix_linear_eq_lem_120 (φ (fun a t => x (.inr (a, t))) fun a t => x (.inl (.inl a, .inl t))) (fun a => x (.inl (.inl a, r))) p)

def IsCoreArithmeticIffPred84 {J' : Type} (μ : J → Option J) (l : J → F) (ν : J → J') (a : J) : Option (J ⊕ J') :=
  (μ a).elim (if l a = 1 then some (.inr (ν a)) else none) fun s => some (.inl s)

section
variable {J' : Type} {μ : J → Option J} {l : J → F} {ν : J → J'} {a : J}
lemma core_arithmetic_iff_lem_76 {s : J} : IsCoreArithmeticIffPred84 μ l ν a = some (.inl s) ↔ μ a = some s := by
  unfold IsCoreArithmeticIffPred84
  cases μ a <;> simp
lemma core_arithmetic_iff_lem_332 (h : l a = 1 → μ a = none) {j : J'} : IsCoreArithmeticIffPred84 μ l ν a = some (.inr j) ↔ l a = 1 ∧ ν a = j := by
  unfold IsCoreArithmeticIffPred84
  cases e : μ a <;> simp_all
lemma sum_eq_lem_916 (v : J → F) (s : J) : matrix_linear_eq_lem_120 (IsCoreArithmeticIffPred84 μ l ν) v (.inl s) = matrix_linear_eq_lem_120 μ v s := core_arithmetic_eq_lem_18080 fun _ => core_arithmetic_iff_lem_76
lemma sum_eq_lem_224 (h : ∀ a, l a = 1 → μ a = none) (v : J → F) (j : J') :
    matrix_linear_eq_lem_120 (IsCoreArithmeticIffPred84 μ l ν) v (.inr j) = ∑ a, propIndicator (l a = 1 ∧ ν a = j) * v a := by
  simp only [sum_eq_lem_1126, core_arithmetic_iff_lem_332 (h _)]
end

theorem log_exp_le_of_norm_lem_12 {c₁ : ℕ} (hM : IsAbsExistsPred166 c₁) : ∃ c, ∀ (J Kv : Type) [Fintype J] [Fintype Kv] (b B q T w : ℕ), 0 < q →
    0 < B → q ≤ card J → card J ≤ 2 ^ T → card Kv + b + T + 1 ≤ w →
    ∃ (J' : Type) (_ : Fintype J') (CoreArithmeticNs3170 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
      (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * card J ∧ card J' ≤ c * q * card J ∧
      (∀ k c, IsCoreArithmeticLePred2 B q k c → CoreArithmeticNs3170 k c) ∧ (∀ k c, CoreArithmeticNs3170 k c → ConvexMeasureNs1152 k c (φ k c)) ∧
      CoreArithmeticNs3234 Kv (c * q ^ 2 * card J * w) CoreArithmeticNs3170 φ := by
  obtain ⟨c₂, hC⟩ := convex_measure_le_lem_46
  refine ⟨2 * c₁ + 20 * c₂ + 4, fun J Kv _ _ b B q T w hq hB h_le_hyp_12064 matrix_eq_zero_lem_168 hw => ?_⟩
  obtain ⟨μ, μ1, μ2, h_eq_hyp_5406, h_step_hyp_23860⟩ := hM J (Fin b) (Option (Fin b) ⊕ Kv) q hq
  obtain ⟨a, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := core_arithmetic_exists_lem_218 hq hB h_le_hyp_12064
  obtain ⟨J', _, ν, val_fld_3136, h_eq_hyp_9326, h_le_hyp_15272⟩ := hC J (Option (Fin b) ⊕ Kv) _ a T a2 (a1.trans matrix_eq_zero_lem_168)
  have hl : Nat.log 2 q < q := Nat.log_lt_self 2 hq.ne'
  let μ' := fun (k c : J → Option (Fin b) → F) => μ fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)
  let l := fun (k c : J → Option (Fin b) → F) (a : J) => (propIndicator (c a none = 1 ∧ μ' k c a = none) : F)
  have h_eq_hyp_322 : ∀ k c a s, μ' k c a = some s → c a = k s ∧ c a none = 1 := fun k c a s e =>
    have := μ2 _ _ _ e
    ⟨funext fun t => t.rec (this.1.trans this.2.1.symm) this.2.2, this.1⟩
  have val_fld_1682 : ∀ k c a, l k c a = 1 → μ' k c a = none := fun k c a e => (core_arithmetic_iff_lem_890.1 e).2
  refine ⟨J', inferInstance, fun k c => wt (l k c) ≤ a, fun k c => IsCoreArithmeticIffPred84 (μ' k c) (l k c) (ν (l k c)), ?_, ?_,
    fun k c ⟨h1, h2⟩ => ?_, fun k c h => ⟨?_, fun a e => ?_, fun a s e => h_eq_hyp_322 _ _ _ _ (core_arithmetic_iff_lem_76.1 e)⟩, ?_⟩
  · calc q * card J' ≤ q * (c₂ * (Nat.log 2 q + 1 + 1) * a) := by gcongr
      _ = c₂ * (Nat.log 2 q + 1 + 1) * (q * a) := by ring
      _ ≤ c₂ * (2 * (Nat.log 2 q + 1)) * (3 * (B * card J)) := by gcongr; omega
      _ = 6 * c₂ * (Nat.log 2 q + 1) * B * card J := by ring
      _ ≤ _ := by gcongr; omega
  · calc card J' ≤ c₂ * (2 * q) * card J := val_fld_3136.trans (by gcongr; omega)
      _ = 2 * c₂ * q * card J := by ring
      _ ≤ _ := by gcongr; omega
  · refine polynomial_rings_le_lem_1128 _ (card_le_univ _) ?_
    rw [wt, abs_ne_lem_62]
    refine core_arithmetic_le_lem_3768 _ (fun a t => c a (some t)) (fun a e => h1 a (core_arithmetic_iff_lem_890.1 e).1) fun γ hγ => ?_
    have e1 := Nat.mul_le_mul_left q (core_arithmetic_ne_lem_188 c k (μ' k c) (fun a s e => (h_eq_hyp_322 _ _ _ _ e).1) (arithmeticAction γ))
    have e2 := h2 γ hγ
    have matrix_linear_eq_lem_9940 := h_eq_hyp_5406 (fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)) γ
    simp only [abs_ne_lem_62, Bool.cond_true, Bool.cond_false, ← and_assoc, ← core_arithmetic_iff_lem_634] at matrix_linear_eq_lem_9940
    have matrix_linear_eq_lem_662 : (fun a => l k c a = 1 ∧ (fun t => c a (some t)) = γ) = fun a => c a = arithmeticAction γ ∧ μ' k c a = none := by
      ext a; simp only [l, core_arithmetic_iff_lem_890, core_arithmetic_iff_lem_634, funext_iff (g := γ)]; tauto
    rw [matrix_linear_eq_lem_662]
    simp only [μ', mul_add] at e1 ⊢
    omega
  · rintro a a' (s | j) e e'
    · exact μ1 _ _ _ _ (core_arithmetic_iff_lem_76.1 e) (core_arithmetic_iff_lem_76.1 e')
    · obtain ⟨e1, e2⟩ := (core_arithmetic_iff_lem_332 (val_fld_1682 k c a)).1 e
      obtain ⟨matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := (core_arithmetic_iff_lem_332 (val_fld_1682 k c a')).1 e'
      exact h_eq_hyp_9326 _ h e1 matrix_linear_eq_lem_9940 (e2.trans matrix_linear_eq_lem_662.symm)
  · unfold IsCoreArithmeticIffPred84
    cases e' : μ' k c a <;> simp [l, e, e']
  have n1 := h_step_hyp_23860.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun p => .inl (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) (Sum.elim (fun a => .inr (false, a))
      fun p => .inl (.inl (cond p.1 (.inr (.inl p.2.1)) (.inl p.2.1), p.2.2))))) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have polynomial_rings_not_lem_24 := h_le_hyp_15272.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun a => .inr (true, a)) fun p => .inl (.inl (p.1.map id .inr, p.2)))) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have convexMeasureDef_106 := card_eq_lem_458 (ι := ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J) fun a : J =>
    tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (true, a))) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (.inl (.inl a, .inl none)))) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (false, a)))
      fun u v m => u = propIndicator (v = 1 ∧ m ≠ 1)
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 n1 (tensor_liouville_eq_lem_780 convexMeasureDef_106 polynomial_rings_not_lem_24)) (fun x i => cond i.1
    (l (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2)
    (propIndicator (μ' (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2 ≠ none))) fun x u => ?_) ?_
  · have e : (fun p : Bool × J × Option (Fin b) => x (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) =
        fun p => cond p.1 (x (.inr (p.2.1, p.2.2))) (x (.inl (.inl p.2.1, .inl p.2.2))) :=
      funext fun ⟨s, _⟩ => by cases s <;> rfl
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Sum.map_inl, Sum.map_inr, id, e,
      Sum.forall (α := J) (β := J'), sum_eq_lem_916, sum_eq_lem_224 (val_fld_1682 _ _)]
    set k := fun a t => x (.inr (a, t))
    set c := fun a t => x (.inl (.inl a, .inl t))
    change ((∀ a, u (false, a) = propIndicator (μ' k c a ≠ none)) ∧ ∀ s v, _ = matrix_linear_eq_lem_120 (μ' k c) _ s) ∧
      (∀ a, u (true, a) = propIndicator (c a none = 1 ∧ _)) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨e1, e2⟩, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩
      have matrix_linear_eq_lem_8308 : (fun a => u (true, a)) = l k c := funext fun a => by
        rw [matrix_linear_eq_lem_9940, e1]; simp only [l, ne_eq, core_arithmetic_iff_lem_890, not_not]
      simp only [congrFun matrix_linear_eq_lem_8308] at matrix_linear_eq_lem_662
      exact ⟨funext fun ⟨s, a⟩ => s.rec (e1 a) (congrFun matrix_linear_eq_lem_8308 a), matrix_linear_eq_lem_662.1, e2, matrix_linear_eq_lem_662.2⟩
    · rintro ⟨rfl, e1, e2, matrix_linear_eq_lem_9940⟩
      exact ⟨⟨fun _ => rfl, e2⟩, fun a => by simp only [l, Bool.cond_true, Bool.cond_false, ne_eq, core_arithmetic_iff_lem_890, not_not],
        e1, matrix_linear_eq_lem_9940⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    have h1 : 2 ^ (Nat.log 2 q + 1) ≤ 2 * q := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hq.ne')
    have h2 : Nat.log 2 q ≤ T := (Nat.log_mono_right (h_le_hyp_12064.trans matrix_eq_zero_lem_168)).trans_eq (Nat.log_pow one_lt_two T)
    have h3 : card J * 1 ≤ card J * (q ^ 2 * w) := Nat.mul_le_mul_left _ (Nat.mul_pos (by positivity) (by omega))
    have h4 : c₁ * q ^ 2 * card J * (b + (b + 1 + card Kv) + 1) ≤ c₁ * q ^ 2 * card J * (2 * w) := by gcongr; omega
    have h5 : c₂ * (Nat.log 2 q + 1 + 1) * (2 ^ (Nat.log 2 q + 1) * a) * (b + 1 + card Kv + T + (Nat.log 2 q + 1) + 1) ≤
        c₂ * (2 * q) * (2 * q * card J) * (3 * w) := by gcongr <;> omega
    nlinarith [Nat.zero_le (c₂ * q ^ 2 * card J * w)]

end
end PlacedTensorLiouville.PlaquetteModels.Place
