module

public import Proofs.Topology.TendstoEventuallyNhdsEqZero
import Foundations.LinearMap.LinearMapFinsetCardLe

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249.AuxNs289

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def AuxNs2555 (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  AuxNs451 S (aux_sym_6806 (finset_aux (A := Fin J) univ) T)

omit [∀ v, Fintype (X v)] in
theorem finset_of_card_lem {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (h : Fintype.card A = J) :
    AuxNs451 (finset_aux (A := A) (univ : Finset V)) (finset_aux (A := Fin J) univ) :=
  AuxNs451.sub' (fun _ => Fintype.equivFinOfCardEq h) fun x => by simp [finset_aux]

theorem AuxNs2555.of_card_lem_29 {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs451 S (aux_sym_6806 (finset_aux (A := A) univ) T)) : AuxNs2555 J S T :=
  h.trans ((finset_of_card_lem hA).aux_sym_6806 (AuxNs451.aux_sym_169 T))

theorem AuxNs2555.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h' : AuxNs451 S' S)
    (h : AuxNs2555 J S T) : AuxNs2555 J S' T := h'.trans h

theorem AuxNs2555.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : AuxNs2555 J S T)
    (h' : AuxNs451 T T') : AuxNs2555 J S T' := h.trans ((AuxNs451.aux_sym_169 _).aux_sym_6806 h')

protected theorem AuxNs2555.aux_sym_6806 {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : AuxNs2555 J S T) (h' : AuxNs2555 J' S' T') : AuxNs2555 (J * J') (aux_sym_6806 S S') (aux_sym_6806 T T') := by
  refine AuxNs2555.of_card_lem_29 (A := Fin J × Fin J') (by simp) ((AuxNs451.aux_sym_6806 h h').trans ?_)
  refine AuxNs451.trans (T := aux_sym_6806 (aux_sym_6806 (finset_aux (A := Fin J) univ) (finset_aux (A := Fin J') univ)) (aux_sym_6806 T T')) ?_
    ((of_finset_lem_262 univ).1.aux_sym_81.aux_sym_6806 (AuxNs451.aux_sym_169 _))
  exact AuxNs451.sub' (fun _ z => ((z.1.1, z.2.1), z.1.2, z.2.2)) fun x => by simp only [aux_sym_6806]; ring

protected theorem AuxNs2555.aux_sym_9569 {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs2555 J S T) (n : ℕ) :
    AuxNs2555 (J ^ n) (aux_sym_9569 n S) (aux_sym_9569 n T) :=
  AuxNs2555.of_card_lem_29 (A := Fin n → Fin J) (by simp) <| (AuxNs451.aux_sym_9569 h n).trans <| (aux_lem_6657 _ _ n).1.aux_sym_81.trans <|
    (of_finset_lem_283 univ n).1.aux_sym_81.aux_sym_6806 (AuxNs451.aux_sym_169 _)

theorem AuxNs2555.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    AuxNs2555 (Fintype.card (∀ v, X v)) S T := by
  classical
  refine AuxNs2555.of_card_lem_29 (A := ∀ v, X v) rfl ((AuxNs451.aux_sym_303 S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have one : AuxNs451 (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := AuxNs451.aux_lem_228 (fun _ _ => 1) hT
  refine AuxNs451.trans (T := aux_sym_6806 (finset_aux (A := ∀ v, X v) univ) fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) ?_
    ((AuxNs451.aux_sym_169 _).aux_sym_6806 one)
  exact AuxNs451.sub' (fun _ a => (a, ())) fun x => by simp [aux_sym_6806]

theorem aux_lem_3751 (S : (∀ v, X v) → ℚ) : AuxNs451 S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  · exact AuxNs451.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem aux_lem_24123 (S : (∀ v, X v) → ℚ) : AuxNs451 (push id S) S := AuxNs451.sub' (fun v z => z v) fun _ => rfl

theorem aux_le_lem_5307 [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : AuxStruct18 V, F.val (aux_sym_2072 S id) ≤ F.val (aux_sym_2072 T id)) {φ : aux_sym_6343.aux_decl_822 ℚ V → ℝ} (hφ : aux_sym_6343.aux_sym_5458 φ) :
    φ (aux_sym_6343.aux_sym_5630 (push id S)) ≤ φ (aux_sym_6343.aux_sym_5630 (push id T)) := by
  obtain ⟨F, hF⟩ := AuxStruct18.log_eq_lem_22 hφ
  have aux_sym_5417 := h F
  rw [hF, hF] at aux_sym_5417
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (aux_ne_zero_lem_129 h0 (id : V → V))
  have hT := hφ.aux_sym_95 _ t ht
  rcases (hφ.aux_sym_189 (aux_sym_6343.aux_sym_5630 (push id S))).eq_or_lt with hS | hS
  · linarith
  · exact (Real.log_le_log_iff hS (by linarith)).1 aux_sym_5417

theorem aux_lem_31066 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : AuxStruct18 V, F.val (aux_sym_2072 S id) ≤ F.val (aux_sym_2072 T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ AuxNs2555 J (aux_sym_9569 (m * k) S) (aux_sym_9569 (m * k) T) := by
  inhabit V
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (aux_sym_9249 (aux_ne_zero_lem_129 h0 (id : V → V)) k)
  obtain ⟨m, J, hm, aux_sym_5952, R, hR, hsum⟩ := aux_sym_6343.aux_decl_343 (aux_sym_6343.aux_sym_9569 k (push id S)) (aux_sym_6343.aux_sym_9569 k (push id T)) ht
    fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.aux_sym_189 _) (aux_le_lem_5307 h0 h hφ) k
  refine ⟨m, J, hm, aux_sym_5952, ?_⟩
  have aux_sym_5928 : AuxNs2555 J (aux_sym_9569 m (aux_sym_9569 k (push id S))) (aux_sym_9569 m (aux_sym_9569 k (push id T))) := by
    have := AuxNs451.aux_sym_39 (S := R) (T := aux_sym_9569 m (aux_sym_9569 k (push id T))) hR
    rw [← hsum] at this
    exact this
  exact (aux_sym_5928.left ((aux_sym_611 S m k).1.aux_sym_81.trans (((aux_lem_3751 S).aux_sym_9569 k).aux_sym_9569 m))).right
    ((((aux_lem_24123 T).aux_sym_9569 k).aux_sym_9569 m).trans (aux_sym_611 T m k).2.aux_sym_81)

theorem AuxNs2555.aux_sym_97 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : AuxNs2555 J (aux_sym_9569 N S) (aux_sym_9569 N T)) (l r : ℕ) :
    AuxNs2555 (J ^ l * Fintype.card (∀ v, X v) ^ r) (aux_sym_9569 (l * N + r) S) (aux_sym_9569 (l * N + r) T) :=
  ((((h.aux_sym_9569 l).left (aux_sym_611 S l N).1.aux_sym_81).right (aux_sym_611 T l N).2.aux_sym_81).aux_sym_6806 ((AuxNs2555.card S h0).aux_sym_9569 r)).left
    (aux_lem_19528 S _ r).1.aux_sym_81 |>.right (aux_lem_19528 T _ r).2.aux_sym_81

theorem exp_le_lem_70 {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (aux_sym_5952 : J ≤ 2 ^ m) (hn : l * (m * k) ≤ n) :
    ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by
    by_contra hη
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ ((2 : ℝ) ^ m) ^ l := by exact_mod_cast Nat.pow_le_pow_left aux_sym_5952 l
    _ ≤ (Real.exp 1 ^ m) ^ l := by gcongr
    _ = Real.exp (l * m) := by rw [← pow_mul, ← Real.exp_nat_mul, mul_one, Nat.cast_mul, mul_comm]
    _ ≤ Real.exp (η * n) := by
      refine Real.exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_left hn' hη))
      nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg m))]

theorem eventually_filter_le_lem_56 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : AuxStruct18 V, F.val (aux_sym_2072 S id) ≤ F.val (aux_sym_2072 T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ AuxNs2555 J (aux_sym_9569 n S) (aux_sym_9569 n T) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (η / 2))
  rw [div_le_iff₀' (by positivity)] at hk
  have aux_sym_5270 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
  obtain ⟨m, J, m0, aux_sym_5952, hcov⟩ := aux_lem_31066 h0 h k
  set c := Fintype.card (∀ v, X v)
  have h_step_12352 : ∀ᶠ n : ℕ in atTop, ((c + 1 : ℝ) ^ (m * k)) ≤ Real.exp (η / 2 * n) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop _
  filter_upwards [h_step_12352] with n hn
  have aux_sym_2075 : n / (m * k) * (m * k) + n % (m * k) = n := Nat.div_add_mod' n (m * k)
  refine ⟨_, ?_, aux_sym_2075 ▸ hcov.aux_sym_97 h0 (n / (m * k)) (n % (m * k))⟩
  have h1 := exp_le_lem_70 (l := n / (m * k)) hk aux_sym_5952 (Nat.div_mul_le_self n (m * k))
  have h2 : ((c ^ (n % (m * k)) : ℕ) : ℝ) ≤ (c + 1 : ℝ) ^ (m * k) := by
    have := (Nat.pow_le_pow_left (Nat.le_succ c) (n % (m * k))).trans
      (Nat.pow_le_pow_right c.succ_pos (Nat.mod_lt n (Nat.mul_pos m0 aux_sym_5270)).le)
    exact_mod_cast this
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul h1 (h2.trans hn) (by positivity) (by positivity)

end aux_sym_4249.AuxNs289
