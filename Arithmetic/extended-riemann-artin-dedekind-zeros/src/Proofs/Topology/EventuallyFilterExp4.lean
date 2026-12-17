module

public import Proofs.Topology.TendstoEventuallyNhdsEqZero3
import Foundations.LinearMap.LinearMapFinsetCardLe2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249.AuxNs289

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def AuxNs2555 (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  AuxNs451 S (aux_sym_6806 (finset_aux (A := Fin J) univ) T)

theorem AuxNs2555.of_card_lem_29 {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs451 S (aux_sym_6806 (finset_aux (A := A) univ) T)) :
    AuxNs2555 J S T := by
  let e := Fintype.equivFinOfCardEq hA
  exact h.trans (AuxNs451.sub' (fun _ z => (e z.1, z.2)) fun _ => by simp [aux_sym_6806, finset_aux])

theorem AuxNs2555.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h' : AuxNs451 S' S) (h : AuxNs2555 J S T) : AuxNs2555 J S' T := h'.trans h

theorem AuxNs2555.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : AuxNs2555 J S T) (h' : AuxNs451 T T') : AuxNs2555 J S T' := h.trans ((AuxNs451.aux_sym_169 _).aux_sym_6806 h')

protected theorem AuxNs2555.aux_sym_6806 {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : AuxNs2555 J S T) (h' : AuxNs2555 J' S' T') :
    AuxNs2555 (J * J') (aux_sym_6806 S S') (aux_sym_6806 T T') := by
  refine AuxNs2555.of_card_lem_29 (A := Fin J × Fin J') (by simp) <| (AuxNs451.aux_sym_6806 h h').trans <|
    AuxNs451.trans ?_ ((of_finset_lem_262 univ).1.aux_sym_81.aux_sym_6806 (AuxNs451.aux_sym_169 (aux_sym_6806 T T')))
  exact AuxNs451.sub' (fun v (z : (Fin J × Y v) × Fin J' × Y' v) => ((z.1.1, z.2.1), z.1.2, z.2.2))
    fun _ => by simp only [aux_sym_6806]; ring

protected theorem AuxNs2555.aux_sym_9569 {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs2555 J S T)
    (n : ℕ) : AuxNs2555 (J ^ n) (aux_sym_9569 n S) (aux_sym_9569 n T) :=
  AuxNs2555.of_card_lem_29 (A := Fin n → Fin J) (by simp) <| (AuxNs451.aux_sym_9569 h n).trans <|
    (aux_lem_6657 _ _ n).1.aux_sym_81.trans ((of_finset_lem_283 univ n).1.aux_sym_81.aux_sym_6806 (AuxNs451.aux_sym_169 _))

theorem AuxNs2555.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    AuxNs2555 (Fintype.card (∀ v, X v)) S T := by
  classical
  refine AuxNs2555.of_card_lem_29 rfl <| (AuxNs451.aux_sym_303 S id fun x _ => ⟨x, rfl⟩).trans <|
    AuxNs451.trans ?_ ((AuxNs451.aux_sym_169 _).aux_sym_6806 (AuxNs451.aux_lem_228 (fun _ (_ : Unit) => 1) hT))
  exact AuxNs451.sub' (fun _ a => (a, ())) fun _ => by simp [aux_sym_6806]

theorem aux_lem_3751 (S : (∀ v, X v) → ℚ) : AuxNs451 S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hx | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => (IsEmpty.false x).elim⟩
  · exact AuxNs451.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem aux_lem_24123 (S : (∀ v, X v) → ℚ) : AuxNs451 (push id S) S :=
  AuxNs451.sub' (fun v z => z v) fun _ => rfl

theorem aux_le_lem_5307 [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : AuxStruct18 V, F.val (aux_sym_2072 S id) ≤ F.val (aux_sym_2072 T id)) {φ : aux_sym_6343.aux_decl_822 ℚ V → ℝ}
    (hφ : aux_sym_6343.aux_sym_5458 φ) : φ (aux_sym_6343.aux_sym_5630 (push id S)) ≤ φ (aux_sym_6343.aux_sym_5630 (push id T)) := by
  obtain ⟨F, hF⟩ := AuxStruct18.log_eq_lem_22 hφ
  have key := h F
  rw [hF, hF] at key
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (aux_ne_zero_lem_129 h0 id)
  have h1 := hφ.aux_sym_95 _ t ht
  rcases (hφ.aux_sym_189 (aux_sym_6343.aux_sym_5630 (push id S))).eq_or_lt with h2 | h2
  · rw [← h2]; linarith
  · exact (Real.log_le_log_iff h2 (by linarith)).1 key

theorem aux_lem_31066 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : AuxStruct18 V, F.val (aux_sym_2072 S id) ≤ F.val (aux_sym_2072 T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ AuxNs2555 J (aux_sym_9569 (m * k) S) (aux_sym_9569 (m * k) T) := by
  haveI : Inhabited V := Classical.inhabited_of_nonempty ‹_›
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (aux_sym_9249 (aux_ne_zero_lem_129 h0 id) k)
  obtain ⟨m, J, hm, aux_sym_5952, R, hR, hS⟩ := aux_sym_6343.aux_decl_343 (aux_sym_6343.aux_sym_9569 k (push id S))
    (aux_sym_6343.aux_sym_9569 k (push id T)) ht fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.aux_sym_189 _) (aux_le_lem_5307 h0 h hφ) k
  refine ⟨m, J, hm, aux_sym_5952, AuxNs2555.left ((aux_sym_611 S m k).1.aux_sym_81.trans (((aux_lem_3751 S).aux_sym_9569 k).aux_sym_9569 m))
    (AuxNs2555.right ?_ ((((aux_lem_24123 T).aux_sym_9569 k).aux_sym_9569 m).trans (aux_sym_611 T m k).2.aux_sym_81))⟩
  have := AuxNs451.aux_sym_39 (T := aux_sym_9569 m (aux_sym_9569 k (push id T))) hR
  rwa [← hS] at this

theorem AuxNs2555.aux_sym_97 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : AuxNs2555 J (aux_sym_9569 N S) (aux_sym_9569 N T)) (l r : ℕ) :
    AuxNs2555 (J ^ l * Fintype.card (∀ v, X v) ^ r) (aux_sym_9569 (l * N + r) S) (aux_sym_9569 (l * N + r) T) :=
  AuxNs2555.left (aux_lem_19528 S _ r).1.aux_sym_81 <| AuxNs2555.right (.aux_sym_6806 (AuxNs2555.left (aux_sym_611 S l N).1.aux_sym_81 <|
    AuxNs2555.right (h.aux_sym_9569 l) (aux_sym_611 T l N).2.aux_sym_81) ((AuxNs2555.card S h0).aux_sym_9569 r)) (aux_lem_19528 T _ r).2.aux_sym_81

theorem exp_le_lem_70 {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (aux_sym_5952 : J ≤ 2 ^ m)
    (hn : l * (m * k) ≤ n) : ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ (Real.exp 1 ^ m) ^ l := by
        push_cast; gcongr; exact (Nat.cast_le.2 aux_sym_5952).trans (by push_cast; gcongr)
    _ = Real.exp (l * (m * 1)) := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ ≤ Real.exp (η * n) := Real.exp_le_exp.2 (by
        nlinarith [mul_le_mul_of_nonneg_left hn' hη, mul_le_mul_of_nonneg_left hk
          (mul_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg m) : (0 : ℝ) ≤ l * m)])

theorem eventually_filter_le_lem_56 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : AuxStruct18 V, F.val (aux_sym_2072 S id) ≤ F.val (aux_sym_2072 T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ AuxNs2555 J (aux_sym_9569 n S) (aux_sym_9569 n T) := by
  have hk : 1 ≤ η / 2 * ⌈2 / η⌉₊ := by
    have := (div_le_iff₀ hη).1 (Nat.le_ceil (2 / η))
    linarith
  obtain ⟨m, J, hm, aux_sym_5952, hc⟩ := aux_lem_31066 h0 h ⌈2 / η⌉₊
  have hN : 0 < m * ⌈2 / η⌉₊ := Nat.mul_pos hm (Nat.ceil_pos.2 (by positivity))
  filter_upwards [(Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (half_pos hη))).eventually_ge_atTop
      (((Fintype.card (∀ v, X v) + 1) ^ (m * ⌈2 / η⌉₊) : ℕ) : ℝ)] with n hn
  refine ⟨_, ?_, Nat.div_add_mod' n (m * ⌈2 / η⌉₊) ▸ hc.aux_sym_97 h0 (n / _) (n % _)⟩
  have h2 : ((Fintype.card (∀ v, X v) ^ (n % (m * ⌈2 / η⌉₊)) : ℕ) : ℝ) ≤
      ((Fintype.card (∀ v, X v) + 1) ^ (m * ⌈2 / η⌉₊) : ℕ) := Nat.cast_le.2 <|
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.mod_lt n hN).le)
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul (exp_le_lem_70 hk aux_sym_5952 (Nat.div_mul_le_self _ _)) (h2.trans hn) (Nat.cast_nonneg _)
    (Real.exp_pos _).le

end aux_sym_4249.AuxNs289
