import Proofs.PolynomialRings.ExplicitInequalitiesBounded2
import Proofs.LinearRecurrence.CorollariesLinearRecurrence98
import Proofs.AbelianHeights.CorollariesAbelianHeights430

namespace Arithmetic2.LevelSeven.ExplicitInequalities
open Corollaries

theorem abs_le_lem_814 (m n k : ℕ) : ack m (n + k) ≤ ack (m + k) n := by
  induction k generalizing m with
  | zero => rfl
  | succ k h => exact (ack_succ_right_le_ack_succ_left m _).trans ((h _).trans_eq (by congr 1; omega))

theorem abs_le_lem_244 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (b + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right m h

theorem core_arithmetic_le_lem_4104 {a b x y : ℕ} (ha : a ≤ x) (hb : b ≤ x) (hy : ack 4 (x + 3) ≤ y) :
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
  have h4 : ack 3 (ack 3 (ack 3 x)) ≤ y := (abs_le_lem_244 3 3 x).trans hy
  have := lt_ack_right 3 (ack 3 x); have := lt_ack_right 3 (ack 3 (ack 3 x)); have := Nat.mul_le_mul ha hb
  omega

theorem core_arithmetic_le_lem_4970 {a b x : ℕ} (m : ℕ) (ha : a ≤ x) (hb : b ≤ x) :
    a + b ≤ ack (m + 7) x ∧ a * b ≤ ack (m + 7) x ∧ a ^ b ≤ ack (m + 7) x :=
  core_arithmetic_le_lem_4104 ha hb ((abs_le_lem_814 4 x 3).trans (ack_mono_left x (by omega)))

theorem core_arithmetic_le_lem_5500 (b : ℕ) : (b + 2) ^ (b + 2) ≤ (ack 4)^[5] b := by
  refine (core_arithmetic_le_lem_4104 le_rfl le_rfl (ack_mono_right 4 (?_ : _ ≤ ack 4 (ack 4 (ack 4 (ack 4 b)))))).2.2
  have := add_lt_ack 4 b; have := lt_ack_right 4 (ack 4 b); have := lt_ack_right 4 (ack 4 (ack 4 b))
  have := lt_ack_right 4 (ack 4 (ack 4 (ack 4 b)))
  omega

structure Le (m j x a : ℕ) : Prop where
  le : a ≤ (ack (m + 7))^[j] x

variable {m i j x a b : ℕ}
theorem Le.matrix_linear_eq_lem_192 {c : ℕ} (h : c ≤ ack (m + 7) ((ack (m + 7))^[j] x)) : Le m (j + 1) x c :=
  ⟨by rwa [Function.iterate_succ_apply']⟩
theorem Le.add (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a + b) := .matrix_linear_eq_lem_192 (core_arithmetic_le_lem_4970 m ha.le hb.le).1
theorem Le.mul (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a * b) := .matrix_linear_eq_lem_192 (core_arithmetic_le_lem_4970 m ha.le hb.le).2.1
theorem Le.pow (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a ^ b) := .matrix_linear_eq_lem_192 (core_arithmetic_le_lem_4970 m ha.le hb.le).2.2
theorem Le.core_arithmetic_le_lem_54 {k : ℕ} (h : b ≤ ack k a) (hk : k ≤ m + 7) (ha : Le m j x a) : Le m (j + 1) x b :=
  .matrix_linear_eq_lem_192 (h.trans (ack_le_ack hk ha.le))
theorem Le.mono (ha : Le m i x a) (h : i ≤ j) : Le m j x a := by
  induction h with
  | refl => exact ha
  | step _ k => exact .matrix_linear_eq_lem_192 (k.le.trans (lt_ack_right _ _).le)
theorem Le.ArtinGaloisStruct12 (h : a ≤ x) : Le m j x a := Le.mono (i := 0) ⟨h⟩ j.zero_le
theorem Le.max (ha : Le m j x a) (hb : Le m j x b) : Le m j x (max a b) := ⟨max_le ha.le hb.le⟩

macro "tac_step_30" : tactic => `(tactic| repeat' first
  | exact Le.mono (by with_reducible assumption) (by omega)
  | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.ArtinGaloisStruct12 (by omega))

theorem IsAbsExistsPred4 {e H n : ℕ} (hx : 4 ≤ x) (he : Le 0 j x e) (hH : Le 0 j x H) (hn : Le 0 j x n) :
    (Le 0 (j + 30) x (combinatoricsGraphDef_294 e) ∧ Le 0 (j + 30) x (IsCombinatoricsGraphLePred46 e H + H) ∧ Le 0 (j + 30) x (e * (n + 1))) ∧
    Le 0 (j + 30) x (abelianHeightsDef_298 e H n) ∧ Le 0 (j + 30) x (abelianHeightsDef_632 e H n) ∧
    Le 0 (j + 30) x (IsAbelianHeightsLePred74 e H) ∧ Le 0 (j + 30) x (coreArithmeticDef_444 e H) := by
  have a : Le 0 (j + 4) x (IsCoreArithmeticLePred488 e H) := by unfold IsCoreArithmeticLePred488; tac_step_30
  have b : Le 0 (j + 18) x (combinatoricsGraphDef_484 e H) := by
    unfold combinatoricsGraphDef_484; rw [IsCoreArithmeticLePred488.eq_1 (2 * e + 1)]; unfold combinatoricsGraphDef_98 combinatoricsGraphDef_598 IsCombinatoricsGraphLePred50; tac_step_30
  have c : Le 0 (j + 5) x (IsCombinatoricsGraphLePred70 e H) := by unfold IsCombinatoricsGraphLePred70; tac_step_30
  have d : Le 0 (j + 12) x (abelianHeightsDef_412 e H) := by unfold abelianHeightsDef_412; tac_step_30
  unfold combinatoricsGraphDef_294 IsCombinatoricsGraphLePred46 IsLinearRecurrenceLePred abelianHeightsDef_298 abelianHeightsDef_632 IsAbelianHeightsLePred74 coreArithmeticDef_444
    IsAbelianHeightsLePred68 abelianHeightsDef_740 IsCoreArithmeticLePred226 abelianHeightsDef_406
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> tac_step_30

theorem core_arithmetic_le_lem_1556 (hx : 4 ≤ x) (k : ℕ) : ∀ j e H n, Le 0 j x e → Le 0 j x H → Le 0 j x n →
    Le 0 (j + 32 * k + 30) x (separableAbsAbsDef k (e, H, n)) ∧ Le 0 (j + 32 * k + 30) x (IsSeparableAbsEqZeroPred k (e, H, n)) := by
  induction k with
  | zero => exact fun j e H n he hH hn => have s := (IsAbsExistsPred4 hx he hH hn).2; ⟨s.1, s.2.1⟩
  | succ k ih =>
    intro j e H n he hH hn
    obtain ⟨⟨s1, s2, witt_subspace_eq_lem_2272⟩, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, -⟩ := IsAbsExistsPred4 hx he hH hn
    have core_arithmetic_eq_lem_5898 : Le 0 (j + 30) x (IsCombinatoricsGraphLePred46 e H) := ⟨(Nat.le_add_right _ _).trans s2.le⟩
    obtain ⟨t1, t2⟩ := ih _ _ _ _ s1 core_arithmetic_eq_lem_5898 witt_subspace_eq_lem_2272
    refine ⟨(witt_subspace_eq_lem_3180.mono (by omega)).max (t1.mono (by omega)), (witt_subspace_le_lem_560.mono (by omega)).max ?_⟩
    exact ((t2.add ((IsAbsExistsPred4 hx s1 core_arithmetic_eq_lem_5898 witt_subspace_eq_lem_2272).2.2.2.1.mono (by omega))).add
      ((IsAbsExistsPred4 hx s1 s2 witt_subspace_eq_lem_2272).2.2.2.2.mono (by omega))).mono (by omega)

theorem polynomial_rings_le_lem_68 {G K : ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b) (hK : ∀ n, K n ≤ ack 4 (10 + 2 ^ 15 * (n + 2)))
    (hx : 84 ≤ x) : Le 5 19 x (bound x ((x + 3) ^ 3) G (abelianHeightsDef_430 linearRecurrenceDef_98 linearRecurrenceDef_146 K)) ∧
      Le 5 19 x (2 * polynomialRingsDef_12 ((x + 3) ^ 3) + 2) := by
  have hn : Le 5 2 x ((x + 3) ^ 3) := by tac_step_30
  generalize (x + 3) ^ 3 = n at hn
  have h1 : Le 5 6 x (polynomialRingsDef_12 n) := by unfold polynomialRingsDef_12; tac_step_30
  have h2 : Le 5 4 x (polynomialRingsDef_480 n) := by unfold polynomialRingsDef_480; tac_step_30
  have h3 : Le 5 6 x (G (polynomialRingsDef_480 n ^ 4)) := .core_arithmetic_le_lem_54 (hG _) le_rfl (by tac_step_30)
  have h4 : Le 5 7 x (coreArithmeticDef_438 n + 1) := by unfold coreArithmeticDef_438; tac_step_30
  have h5 : Le 5 7 x (2 * polynomialRingsDef_12 n) := by tac_step_30
  have core_arithmetic_eq_lem_23628 : Le 5 4 x (6 * n ^ 2) := by tac_step_30
  have h7 : Le 5 16 x ((Finset.range (6 * n ^ 2 + 1)).sup fun d =>
      abelianHeightsDef_430 linearRecurrenceDef_98 linearRecurrenceDef_146 K d (coreArithmeticDef_438 n) (2 * polynomialRingsDef_12 n)) := ⟨Finset.sup_le fun d hd => by
    have hd : Le 5 4 x d := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)).trans core_arithmetic_eq_lem_23628.le⟩
    have hy : Le 5 7 x ((ack (5 + 7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := core_arithmetic_le_lem_1556 (Le.ArtinGaloisStruct12 (m := 5) (j := 7) (show 4 ≤ x by omega)).le d 0 _ _ _
      ⟨(hd.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5 + 7))^[7] x = y at hy a b
    have a : Le 5 9 x (linearRecurrenceDef_98 d (coreArithmeticDef_438 n) (2 * polynomialRingsDef_12 n)) := .core_arithmetic_le_lem_54 (a.le.trans (abs_le_lem_244 _ _ _)) (by omega) (by tac_step_30)
    have b : Le 5 9 x (linearRecurrenceDef_146 d (coreArithmeticDef_438 n) (2 * polynomialRingsDef_12 n)) := .core_arithmetic_le_lem_54 (b.le.trans (abs_le_lem_244 _ _ _)) (by omega) (by tac_step_30)
    have c : Le 5 13 x (K (linearRecurrenceDef_98 d (coreArithmeticDef_438 n) (2 * polynomialRingsDef_12 n))) := .core_arithmetic_le_lem_54 (hK _) (by omega) (by tac_step_30)
    refine Le.le ?_
    unfold abelianHeightsDef_430; tac_step_30⟩
  unfold bound polynomialRingsDef_988
  constructor <;> tac_step_30

theorem core_arithmetic_le_lem_3280 {G K : ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b) (hK : ∀ n, K n ≤ ack 4 (10 + 2 ^ 15 * (n + 2)))
    (he : x = ack 12 8) {R k : ℕ} (hR : R ≠ 0) (hk : k ≤ 2 * polynomialRingsDef_12 ((x + 3) ^ 3) + 2) :
    bound x ((x + 3) ^ 3) G (abelianHeightsDef_430 linearRecurrenceDef_98 linearRecurrenceDef_146 K) * R ^ k ≤ (2 * R) ^ ack 13 28 := by
  subst he
  have hx : 84 ≤ ack 12 8 := le_trans (by norm_num) (core_arithmetic_le_lem_4970 (a := 8) (b := 8) 5 le_rfl le_rfl).2.2
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := polynomial_rings_le_lem_68 hG hK hx
  have c : (ack (5 + 7))^[19] (ack 12 8) ≤ ack 13 28 :=
    (Function.iterate_succ_apply (ack 12) 19 8).ge.trans (abs_le_lem_244 12 20 8)
  rw [mul_pow]
  exact Nat.mul_le_mul ((a.trans c).trans Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) (hk.trans (b.trans c)))

end Arithmetic2.LevelSeven.ExplicitInequalities
