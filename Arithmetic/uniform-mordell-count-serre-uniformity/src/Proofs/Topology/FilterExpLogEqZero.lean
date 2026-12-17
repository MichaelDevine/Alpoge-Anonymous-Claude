module

public import Proofs.Finset.FinsetCardSum13
import Proofs.Finset.ExpFinsetCardEqZero

@[expose] public section

open Finset Filter

namespace aux_sym_4249.AuxNs3216

theorem aux_eq_zero_lem_1986 {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] {O : AuxNs5159}
    {S : (∀ v, X v) → ℚ} (h : AuxNs3436 O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.aux_eq_zero_lem_13

theorem exp_le_lem_138 (k H : ℝ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) : ∃ n₁ : ℝ, ∀ n : ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η / 2 * n) ∧ H ^ n ≤ Real.exp (Real.exp (η * n)) := by
  refine ⟨max 1 (max (k / (η / 2)) (2 * Real.log H / η ^ 2)), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨h₁, h₂, h₃⟩ := hn
  refine ⟨by exact_mod_cast one_pos.trans_le h₁, ?_, ?_⟩
  · rw [div_le_iff₀' (half_pos hη)] at h₂
    linarith [Real.add_one_le_exp (η / 2 * n)]
  · rw [div_le_iff₀' (by positivity)] at h₃
    rw [← Real.exp_log (one_pos.trans_le hH), ← Real.exp_nat_mul, Real.exp_le_exp]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (η * n) (by positivity) 2)
    rw [Nat.factorial_two, Nat.cast_ofNat]
    nlinarith

variable {P Z : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] {O : AuxNs5159}
  {A D : P → Type} {A' Y : P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)] [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]

def AuxNs6438 (A : P → Type) (A' : P ⊕ Z → Type) (H : ℝ) (T : (∀ v, Y v) → ℚ) (U : (∀ p, D p) → ℚ) : Prop :=
  ∀ (C : ∀ v, A' v → Y v → ℤ) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)),
    AuxNs3608 H (fun x => aux_decl_727 (fun v a b => (C v a b : ℚ)) T (ev a₀ e x)) U

theorem of_sum_lem_46 {B' : (∀ v, A' v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ p, D p) → ℚ} (hU : Integral U)
    (h : AuxNs3436 O B' T) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) {β : Type} [Fintype β] {H : ℝ} (hH : 1 ≤ H)
    (split : ∀ n, 0 < n → ∃ aux_sym_2849 : β → (∀ v, Fin n → Y v) → ℚ, aux_sym_9569 n T = ∑ b, aux_sym_2849 b ∧ ∀ b,
      (∀ y, |(aux_sym_2849 b y : ℝ)| ≤ H ^ n) ∧
      AuxNs6438 (fun p => Fin n → A p) (fun v => Fin n → A' v) (H ^ n) (aux_sym_2849 b) (aux_sym_9569 n U)) :
    AuxNs3436 O (fun x => B' (ev a₀ e x)) U := by
  refine AuxNs3436.aux_lem_14633 hU fun η hη => ?_
  obtain ⟨f, hf, happ⟩ := h (η / 2) (half_pos hη)
  have hc : (0 : ℝ) ≤ ∏ v, (Fintype.card (Y v) : ℝ) := by positivity
  obtain ⟨n₁, hn₁⟩ := exp_le_lem_138 (Fintype.card β) ((∏ v, (Fintype.card (Y v) : ℝ) + 1) * H) (by nlinarith) hη
  obtain ⟨g, hg, hmax⟩ := O.max f hf _ (O.const n₁)
  refine ⟨g, hg, fun C hC n hn θ => ?_⟩
  obtain ⟨aux_sym_1930, hβ, h_step_38948⟩ := hn₁ n ((hmax C hC).2.trans hn)
  obtain ⟨J, aux_sym_5952, M, k, aux_sym_10992, aux_sym_5944⟩ := happ C hC n ((hmax C hC).1.trans hn) θ
  obtain ⟨aux_sym_2849, hT, hb⟩ := split n aux_sym_1930
  let ε : (∀ p, Fin n → A p) → ∀ v, Fin n → A' v := ev (fun v _ => a₀ v) fun p a i => e p (a i)
  refine ⟨Fin J × β, inferInstance, fun t x => aux_decl_897 (M t.1) (aux_sym_2849 t.2) (ε x), fun t => 1 / 2 ^ k t.1,
    fun x => aux_sym_10992 (ε x), ?_, fun t => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
    exact mul_le_mul aux_sym_5952 hβ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := (hb t.2).2 (fun v a b => M t.1 v a b) (fun v _ => a₀ v) fun p a i => e p (a i)
    simp only [SignType.intCast_cast] at this
    exact this.mono (le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) n) h_step_38948)
  · refine (card_prod_le_lem_10 (a := fun _ => 1) (fun v a b => ?_) (hb t.2).1 _).trans (le_trans ?_ h_step_38948)
    · cases M t.1 v a b <;> simp
    · simp only [one_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, prod_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
  · have aux_sym_398 : aux_sym_9569 n (fun x => B' (ev a₀ e x)) x = aux_sym_9569 n B' (ε x) :=
      prod_congr rfl fun i _ => congrArg B' (funext fun v => by rcases v with p | z <;> rfl)
    have hsum : ∑ t : Fin J × β, 1 / 2 ^ k t.1 * (aux_decl_897 (M t.1) (aux_sym_2849 t.2) (ε x) : ℝ) =
        ∑ j, (aux_decl_897 (M j) (aux_sym_9569 n T) (ε x) : ℝ) / 2 ^ k j := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      simp only [hT, aux_decl_897, sum_eq_of_finset_lem_136, Finset.sum_apply, Rat.cast_sum, ← mul_sum]
      ring
    rw [aux_sym_398, hsum]
    exact aux_sym_5944 (ε x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_lem_83 {κ : Type} [Fintype κ] [DecidableEq κ] {Y' : P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T : κ → (∀ v, Y v) → ℚ} {U : (∀ v, Y' v) → ℚ} {q : ℕ} (hq : 0 < q) {H : ℝ} (hH : q ≤ H)
    (h : ∀ u, AuxNs2818 ((q : ℚ) • T u) U) (s : Z → P) :
    AuxNs6438 A A' H (∑ u, T u) (aux_sym_6806 (finset_aux (A := κ) univ) (push (Sum.elim id s) U)) := by
  refine fun C a₀ e => ⟨q, hq, hH, ?_⟩
  have hsum : (q : ℚ) • (fun x => aux_decl_727 (fun v a b => (C v a b : ℚ)) (∑ u, T u) (ev a₀ e x)) =
      ∑ u, fun x => aux_decl_727 (fun v a b => (C v a b : ℚ)) ((q : ℚ) • T u) (ev a₀ e x) := by
    funext x
    simp only [sum_eq_of_finset_lem_136, aux_eq_lem_8927, Pi.smul_apply, Finset.sum_apply, smul_sum]
  rw [hsum]
  refine AuxNs2818.aux_sym_39 fun u => (aux_lem_27827 a₀ e s _).trans (AuxNs2818.push ?_ _)
  exact AuxNs2818.trans ⟨C, fun _ => rfl⟩ (h u)

abbrev AuxNs334 {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ) (s : (ι → Fin (L + 1)) → Z → P) :=
  aux_sym_3244 fun b => aux_sym_6806 (finset_aux (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (aux_sym_55 S b))

omit [Nonempty P] in
theorem aux_lem_10250 {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j)) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (AuxNs334 S N s) :=
  Integral.aux_sym_3244 fun _ => (of_finset_lem_158 _).aux_sym_6806 ((Integral.aux_decl_529 fun _ => hS _).push _)

set_option synthInstance.maxSize 512 in
theorem sum_eq_of_card_prod_lem_2 {L n : ℕ} (hn : 0 < n) {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v} {t : ι → ℤ}
    (ht : ∀ j, S j (y j) = t j) (aux_sym_9449 : ∀ j, t j ≠ 0) {N : (ι → Fin (L + 1)) → ℕ} (s : (ι → Fin (L + 1)) → Z → P)
    (b : ι → Fin (L + 1)) (hN : Fintype.card {u : Fin n × Fin L → ι // auxDef_32 u = b} ≤ N b ^ n) {H : ℝ}
    (hH : ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ) ≤ H) :
    AuxNs6438 A A' (H ^ n) (∑ u : {u : Fin n × Fin L → ι // auxDef_32 u = b}, term S u.1) (aux_sym_9569 n (AuxNs334 S N s)) := by
  intro C a₀ e
  have hq : 0 < (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs := Int.natAbs_pos.2 (prod_ne_zero_iff.2 fun m _ => aux_sym_9449 _)
  rcases isEmpty_or_nonempty {u : Fin n × Fin L → ι // auxDef_32 u = b} with hu | hu
  · rw [Fintype.sum_empty, aux_eq_zero_lem_1532]
    exact (aux_lem_7328 _).aux_lem_9591 (one_le_pow₀ (le_trans (by exact_mod_cast hq) hH))
  have : Nonempty (Fin n → Fin (N b)) := Fintype.card_pos_iff.1 (by simpa using Fintype.card_pos.trans_le hN)
  refine (sum_lem_83 (U := aux_sym_9569 n (aux_sym_55 S b)) (pow_pos hq n) ?_ ?_ (s b) C a₀ e).aux_lem_4719 ?_
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hH n
  · rintro ⟨u, rfl⟩
    exact prod_lem_11 ht hn u
  · refine AuxNs2818.trans ?_ ((aux_lem_6657 _ _ n).2.trans ((AuxNs2818.aux_lem_6773 (fun b =>
      aux_sym_6806 (finset_aux (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (aux_sym_55 S b))) b).aux_sym_9569 n))
    refine AuxNs2818.aux_sym_6806 ((of_finset_card_lem_8 univ (by simpa using hN)).trans (of_finset_lem_283 univ n).2) ?_
    exact AuxNs2818.sub' (fun _ a i v => a v i) fun _ => rfl

theorem of_card_sum_lem_3 {X : P → Type} [∀ p, Fintype (X p)] {B : (∀ p, X p) → ℚ} (hB : B ≠ 0) {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : AuxNs3436 O (push Sum.inl B) (∑ j, S j)) (L : ℕ) {N : (ι → Fin (L + 1)) → ℕ}
    (hN : ∀ n, 0 < n → ∀ b, Fintype.card {u : Fin n × Fin L → ι // auxDef_32 u = b} ≤ N b ^ n)
    (s : (ι → Fin (L + 1)) → Z → P) : AuxNs3436 O (aux_sym_9569 L B) (AuxNs334 S N s) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hB
  choose y hy using fun j => Function.ne_iff.1 (hS j).2
  choose t ht using fun j => (hS j).1 (y j)
  have aux_sym_9449 : ∀ j, t j ≠ 0 := fun j h0 => hy j (by rw [ht, h0]; rfl)
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : ι × ∀ v, Y v => |(S p.1 p.2 : ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) => ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ)
  obtain ⟨H, h_step_6656, h_step_5067, h_step_49607⟩ : ∃ H : ℝ, 1 ≤ H ∧ (Fintype.card ι * |r|) ^ L ≤ H ∧ r' ≤ H :=
    ⟨max 1 (max _ r'), by simp, le_max_of_le_right (le_max_left ..), by simp⟩
  have aux_sym_398 : aux_sym_9569 L B = fun x => aux_sym_9569 L (push Sum.inl B) (ev (A' := fun _ : P ⊕ Z => Fin L → ∀ p, X p) (fun _ _ => x₀)
      (fun p a l => Function.update x₀ p (a l)) x) := funext fun x => by simp [aux_sym_9569, push, ev]
  rw [aux_sym_398]
  refine of_sum_lem_46 (aux_lem_10250 (fun j => (hS j).1) N s) (h.aux_sym_9569 L) _ _ (β := ι → Fin (L + 1)) h_step_6656
    fun n hn => ⟨fun b => ∑ u : {u : Fin n × Fin L → ι // auxDef_32 u = b}, term S u.1, ?_, fun b => ⟨fun z => ?_,
      sum_eq_of_card_prod_lem_2 hn ht aux_sym_9449 s b (hN n hn b) ((hr' b).trans h_step_49607)⟩⟩
  · rw [sum_eq_lem_847, Fintype.sum_fiberwise]
  · have hcard : Fintype.card {u : Fin n × Fin L → ι // auxDef_32 u = b} ≤ (Fintype.card ι ^ L) ^ n :=
      (Fintype.card_subtype_le _).trans_eq (by simp [← pow_mul, mul_comm])
    simp only [Finset.sum_apply, Rat.cast_sum]
    calc _ ≤ ∑ _u : {u : Fin n × Fin L → ι // auxDef_32 u = b}, (|r| ^ L) ^ n := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun u _ => aux_le_lem_764 (fun j y => (hr (j, y)).trans (le_abs_self r)) _ _)
      _ ≤ ((Fintype.card ι : ℝ) ^ L) ^ n * (|r| ^ L) ^ n := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ H ^ n := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h_step_5067 n

end aux_sym_4249.AuxNs3216
