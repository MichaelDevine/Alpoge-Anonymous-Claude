import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation40
import Proofs.NumberField.NumberFieldPolyFinset6
import Proofs.NumberField.NumberFieldPolyRingHom12

namespace aux_sym_5167.aux_sym_6426.AuxNs3439
open AuxNs3019

theorem aux_le_lem_3653 (m n k : ℕ) : ack m (n + k) ≤ ack (m + k) n := by
  induction k generalizing m with
  | zero => rfl
  | succ k h => exact (ack_succ_right_le_ack_succ_left m _).trans ((h _).trans_eq (by congr 1; omega))

theorem aux_le_lem_991 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (b + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right m h

theorem aux_le_lem_6302 {a b x y : ℕ} (ha : a ≤ x) (hb : b ≤ x) (hy : ack 4 (x + 3) ≤ y) :
    a + b ≤ y ∧ a * b ≤ y ∧ a ^ b ≤ y := by
  have p : ∀ y, 2 * 2 ^ y ≤ ack 3 y := fun y => by
    have := Nat.one_le_two_pow (n := y); rw [ack_three, pow_add]; omega
  have q : ∀ y z, y ≤ z → 2 ^ y ≤ ack 3 z := fun y z h => by
    have := p y; have : ack 3 y ≤ ack 3 z := ack_mono_right 3 h; omega
  have l : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
  have h1 : x + x ≤ ack 3 x := by have := p x; omega
  have h2 : x * x ≤ ack 3 (ack 3 x) := (Nat.mul_le_mul l l).trans (pow_add 2 x x ▸ q _ _ h1)
  have h3 : a ^ b ≤ ack 3 (ack 3 (ack 3 x)) := (Nat.pow_le_pow_left (ha.trans l) b).trans
    (pow_mul 2 x b ▸ q _ _ ((Nat.mul_le_mul_left x hb).trans h2))
  have h4 : ack 3 (ack 3 (ack 3 x)) ≤ y := (aux_le_lem_991 3 3 x).trans hy
  have := lt_ack_right 3 (ack 3 x); have := lt_ack_right 3 (ack 3 (ack 3 x)); have := Nat.mul_le_mul ha hb
  omega

theorem aux_le_lem_7694 {a b x : ℕ} (m : ℕ) (ha : a ≤ x) (hb : b ≤ x) :
    a + b ≤ ack (m + 7) x ∧ a * b ≤ ack (m + 7) x ∧ a ^ b ≤ ack (m + 7) x :=
  aux_le_lem_6302 ha hb ((aux_le_lem_3653 4 x 3).trans (ack_mono_left x (by omega)))

theorem aux_le_lem_8612 (b : ℕ) : (b + 2) ^ (b + 2) ≤ (ack 4)^[5] b := by
  refine (aux_le_lem_6302 le_rfl le_rfl (ack_mono_right 4 (?_ : _ ≤ ack 4 (ack 4 (ack 4 (ack 4 b)))))).2.2
  have := add_lt_ack 4 b; have := lt_ack_right 4 (ack 4 b); have := lt_ack_right 4 (ack 4 (ack 4 b))
  have := lt_ack_right 4 (ack 4 (ack 4 (ack 4 b)))
  omega

structure Le (m j x a : ℕ) : Prop where
  le : a ≤ (ack (m + 7))^[j] x

variable {m i j x a b : ℕ}
theorem Le.aux_sym_302 {c : ℕ} (h : c ≤ ack (m + 7) ((ack (m + 7))^[j] x)) : Le m (j + 1) x c :=
  ⟨by rwa [Function.iterate_succ_apply']⟩
theorem Le.add (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a + b) := .aux_sym_302 (aux_le_lem_7694 m ha.le hb.le).1
theorem Le.mul (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a * b) := .aux_sym_302 (aux_le_lem_7694 m ha.le hb.le).2.1
theorem Le.pow (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a ^ b) := .aux_sym_302 (aux_le_lem_7694 m ha.le hb.le).2.2
theorem Le.aux_lem_217 {k : ℕ} (h : b ≤ ack k a) (hk : k ≤ m + 7) (ha : Le m j x a) : Le m (j + 1) x b :=
  .aux_sym_302 (h.trans (ack_le_ack hk ha.le))
theorem Le.mono (ha : Le m i x a) (h : i ≤ j) : Le m j x a := by
  induction h with
  | refl => exact ha
  | step _ k => exact .aux_sym_302 (k.le.trans (lt_ack_right _ _).le)
theorem Le.aux_sym_363 (h : a ≤ x) : Le m j x a := Le.mono (i := 0) ⟨h⟩ j.zero_le
theorem Le.max (ha : Le m j x a) (hb : Le m j x b) : Le m j x (max a b) := ⟨max_le ha.le hb.le⟩

macro "w842031" : tactic => `(tactic| repeat' first
  | exact Le.mono (by with_reducible assumption) (by omega)
  | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.aux_sym_363 (by omega))

theorem aux_decl_72 {e H n : ℕ} (hx : 4 ≤ x) (he : Le 0 j x e) (hH : Le 0 j x H) (hn : Le 0 j x n) :
    (Le 0 (j + 30) x (auxDef_5893 e) ∧ Le 0 (j + 30) x (auxDef_8460 e H + H) ∧ Le 0 (j + 30) x (e * (n + 1))) ∧
    Le 0 (j + 30) x (aux_sym_3557 e H n) ∧ Le 0 (j + 30) x (aux_sym_8073 e H n) ∧
    Le 0 (j + 30) x (auxDef_9121 e H) ∧ Le 0 (j + 30) x (auxDef_2057 e H) := by
  have a : Le 0 (j + 4) x (auxDef_13592 e H) := by unfold auxDef_13592; aux_sym_9406
  have b : Le 0 (j + 18) x (auxDef_9626 e H) := by
    unfold auxDef_9626; rw [auxDef_13592.eq_1 (2 * e + 1)]; unfold auxDef_1296 auxDef_12395 auxDef_8712; aux_sym_9406
  have c : Le 0 (j + 5) x (auxDef_11686 e H) := by unfold auxDef_11686; aux_sym_9406
  have d : Le 0 (j + 12) x (auxDef_6272 e H) := by unfold auxDef_6272; aux_sym_9406
  unfold auxDef_5893 auxDef_8460 auxDef_809 aux_sym_3557 aux_sym_8073 auxDef_9121 auxDef_2057
    auxDef_8158 auxDef_12330 auxDef_6330 auxDef_6206
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> aux_sym_9406

theorem aux_lem_7311 (hx : 4 ≤ x) (k : ℕ) : ∀ j e H n, Le 0 j x e → Le 0 j x H → Le 0 j x n →
    Le 0 (j + 32 * k + 30) x (aux_sym_4489 k (e, H, n)) ∧ Le 0 (j + 32 * k + 30) x (auxDef_3162 k (e, H, n)) := by
  induction k with
  | zero => exact fun j e H n he hH hn => have s := (aux_decl_72 hx he hH hn).2; ⟨s.1, s.2.1⟩
  | succ k ih =>
    intro j e H n he hH hn
    obtain ⟨⟨s1, s2, aux_sym_7098⟩, aux_sym_9858, aux_sym_4813, -⟩ := aux_decl_72 hx he hH hn
    have aux_sym_2697 : Le 0 (j + 30) x (auxDef_8460 e H) := ⟨(Nat.le_add_right _ _).trans s2.le⟩
    obtain ⟨t1, t2⟩ := ih _ _ _ _ s1 aux_sym_2697 aux_sym_7098
    refine ⟨(aux_sym_9858.mono (by omega)).max (t1.mono (by omega)), (aux_sym_4813.mono (by omega)).max ?_⟩
    exact ((t2.add ((aux_decl_72 hx s1 aux_sym_2697 aux_sym_7098).2.2.2.1.mono (by omega))).add
      ((aux_decl_72 hx s1 s2 aux_sym_7098).2.2.2.2.mono (by omega))).mono (by omega)

theorem aux_lem_1077 {G K : ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b) (hK : ∀ n, K n ≤ ack 4 (10 + 2 ^ 15 * (n + 2)))
    (hx : 84 ≤ x) : Le 5 19 x (bound x ((x + 3) ^ 3) G (auxDef_6670 auxDef_5491 auxDef_8750 K)) ∧
      Le 5 19 x (2 * aux_decl_113 ((x + 3) ^ 3) + 2) := by
  have hn : Le 5 2 x ((x + 3) ^ 3) := by aux_sym_9406
  generalize (x + 3) ^ 3 = n at hn
  have h1 : Le 5 6 x (aux_decl_113 n) := by unfold aux_decl_113; aux_sym_9406
  have h2 : Le 5 4 x (aux_sym_4206 n) := by unfold aux_sym_4206; aux_sym_9406
  have h3 : Le 5 6 x (G (aux_sym_4206 n ^ 4)) := .aux_lem_217 (hG _) le_rfl (by aux_sym_9406)
  have h4 : Le 5 7 x (aux_sym_1700 n + 1) := by unfold aux_sym_1700; aux_sym_9406
  have h5 : Le 5 7 x (2 * aux_decl_113 n) := by aux_sym_9406
  have aux_sym_10106 : Le 5 4 x (6 * n ^ 2) := by aux_sym_9406
  have h7 : Le 5 16 x ((Finset.range (6 * n ^ 2 + 1)).sup fun d =>
      auxDef_6670 auxDef_5491 auxDef_8750 K d (aux_sym_1700 n) (2 * aux_decl_113 n)) := ⟨Finset.sup_le fun d hd => by
    have hd : Le 5 4 x d := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)).trans aux_sym_10106.le⟩
    have hy : Le 5 7 x ((ack (5 + 7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := aux_lem_7311 (Le.aux_sym_363 (m := 5) (j := 7) (show 4 ≤ x by omega)).le d 0 _ _ _
      ⟨(hd.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5 + 7))^[7] x = y at hy a b
    have a : Le 5 9 x (auxDef_5491 d (aux_sym_1700 n) (2 * aux_decl_113 n)) := .aux_lem_217 (a.le.trans (aux_le_lem_991 _ _ _)) (by omega) (by aux_sym_9406)
    have b : Le 5 9 x (auxDef_8750 d (aux_sym_1700 n) (2 * aux_decl_113 n)) := .aux_lem_217 (b.le.trans (aux_le_lem_991 _ _ _)) (by omega) (by aux_sym_9406)
    have c : Le 5 13 x (K (auxDef_5491 d (aux_sym_1700 n) (2 * aux_decl_113 n))) := .aux_lem_217 (hK _) (by omega) (by aux_sym_9406)
    refine Le.le ?_
    unfold auxDef_6670; aux_sym_9406⟩
  unfold bound aux_sym_8643
  constructor <;> aux_sym_9406

theorem aux_le_lem_5035 {G K : ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b) (hK : ∀ n, K n ≤ ack 4 (10 + 2 ^ 15 * (n + 2)))
    (he : x = ack 12 8) {R k : ℕ} (hR : R ≠ 0) (hk : k ≤ 2 * aux_decl_113 ((x + 3) ^ 3) + 2) :
    bound x ((x + 3) ^ 3) G (auxDef_6670 auxDef_5491 auxDef_8750 K) * R ^ k ≤ (2 * R) ^ ack 13 28 := by
  subst he
  have hx : 84 ≤ ack 12 8 := le_trans (by norm_num) (aux_le_lem_7694 (a := 8) (b := 8) 5 le_rfl le_rfl).2.2
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := aux_lem_1077 hG hK hx
  have c : (ack (5 + 7))^[19] (ack 12 8) ≤ ack 13 28 :=
    (Function.iterate_succ_apply (ack 12) 19 8).ge.trans (aux_le_lem_991 12 20 8)
  rw [mul_pow]
  exact Nat.mul_le_mul ((a.trans c).trans Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) (hk.trans (b.trans c)))

end aux_sym_5167.aux_sym_6426.AuxNs3439
