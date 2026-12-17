module

public import Proofs.Finset.FinsetCardSum66
import Proofs.Finset.ExpFinsetCardEqZero2

@[expose] public section

open Finset Filter

namespace aux_sym_4249.AuxNs3216

theorem aux_eq_zero_lem_1986 {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (Y v)] {O : AuxNs5159}
    {S : (∀ v, X v) → ℚ} (h : AuxNs3436 O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.aux_eq_zero_lem_13

theorem exp_le_lem_138 (k H : ℝ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) : ∃ n₁ : ℝ, ∀ n : ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η / 2 * n) ∧ H ^ n ≤ Real.exp (Real.exp (η * n)) := by
  refine ⟨max 1 (max (k / (η / 2)) (2 * Real.log H / η ^ 2)), fun n hn => ?_⟩
  obtain ⟨h1, hk, hl⟩ := by simpa only [max_le_iff] using hn
  refine ⟨by exact_mod_cast (by linarith : (0 : ℝ) < n), ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)] at hk
    exact (mul_comm (n : ℝ) _ ▸ hk).trans (AuxNs787.exp_le_lem_216 _)
  · rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
    exact AuxNs787.exp_le_lem_256 hη hl

variable {P Z : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
    {O : AuxNs5159}
  {A D : P → Type} {A' Y : P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)]
      [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]

def AuxNs6438 (A : P → Type) (A' : P ⊕ Z → Type) (H : ℝ) (T : (∀ v, Y v) → ℚ)
    (U : (∀ p, D p) → ℚ) : Prop :=
  ∀ (C : ∀ v, A' v → Y v → ℤ) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)),
    AuxNs3608 H (fun x => aux_decl_727 (fun v a b => (C v a b : ℚ)) T (ev a₀ e x)) U

theorem of_sum_lem_46 {B' : (∀ v, A' v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ p, D p) → ℚ}
    (hU : Integral U)
    (h : AuxNs3436 O B' T) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) {β : Type} [Fintype β] {H : ℝ}
        (hH : 1 ≤ H)
    (split : ∀ n, 0 < n → ∃ aux_sym_2849 : β → (∀ v, Fin n → Y v) → ℚ, aux_sym_9569 n T = ∑ b, aux_sym_2849 b ∧ ∀ b,
        (∀ y, |(aux_sym_2849 b y : ℝ)| ≤ H ^ n) ∧ AuxNs6438 (fun p => Fin n → A p) (fun v => Fin n → A' v)
        (H ^ n) (aux_sym_2849 b) (aux_sym_9569 n U)) :
    AuxNs3436 O (fun x => B' (ev a₀ e x)) U := by
  refine AuxNs3436.aux_lem_14633 hU fun η hη => ?_
  have hP : 1 ≤ ∏ v, ((Fintype.card (Y v) : ℝ) + 1) :=
    Finset.one_le_prod₀ fun v _ => le_add_of_nonneg_left (by positivity)
  obtain ⟨n₁, hn₁⟩ := exp_le_lem_138 (Fintype.card β) _ (one_le_mul_of_one_le_of_one_le hP hH) hη
  refine AuxNs5159.AuxNs5983.mono (AuxNs5159.AuxNs5983.aux_decl_400 (h (η / 2) (by positivity)) (O.aux_le_lem_8955 n₁)) ?_
  rintro C - n ⟨hB, hn⟩ θ
  obtain ⟨aux_sym_1930, hβ, h_step_8519⟩ := hn₁ n hn
  obtain ⟨J, aux_sym_5952, M, hh, aux_sym_1443, hM⟩ := hB θ
  obtain ⟨aux_sym_2849, hsum, h_step_44532⟩ := split n (by exact_mod_cast aux_sym_1930)
  let ε := ev (fun v (_ : Fin n) => a₀ v) fun p (a : Fin n → A p) i => e p (a i)
  refine ⟨Fin J × β, inferInstance, fun i x => aux_decl_897 (M i.1) (aux_sym_2849 i.2) (ε x),
      fun i => 1 / 2 ^ hh i.1, fun x => aux_sym_1443 (ε x), ?_, fun i => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc _ ≤ Real.exp (η / 2 * n) * Real.exp (η / 2 * n) :=
          mul_le_mul aux_sym_5952 hβ (by positivity) (by positivity)
      _ = Real.exp (η * n) := by rw [← Real.exp_add]; ring_nf
  · have := (h_step_44532 i.2).2 (fun v a y => ((M i.1 v a y : ℤ))) (fun v _ => a₀ v)
      (fun p a i => e p (a i))
    simp only [SignType.intCast_cast] at this
    exact this.mono
        ((pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hP) n).trans h_step_8519)
  · refine (card_prod_le_lem_10 (a := fun _ => 1) (fun v a y => ?_) (h_step_44532 i.2).1 (ε x)).trans ?_
    · rcases M i.1 v a y with _ | _ | _ <;> simp
    refine le_trans ?_ h_step_8519
    simp only [one_mul, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_pow, mul_pow, ← Finset.prod_pow]
    gcongr with v
    linarith
  · have h1 : aux_sym_9569 n (fun x => B' (ev a₀ e x)) x = aux_sym_9569 n B' (ε x) :=
      Finset.prod_congr rfl fun i _ => congrArg B' (funext fun v => by cases v <;> rfl)
    have hS : ∑ i : Fin J × β, 1 / 2 ^ hh i.1 * (aux_decl_897 (M i.1) (aux_sym_2849 i.2) (ε x) : ℝ) =
        ∑ j, (aux_decl_897 (M j) (aux_sym_9569 n T) (ε x) : ℝ) / 2 ^ hh j := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [aux_decl_897, hsum, sum_eq_of_finset_lem_136, Finset.sum_apply]
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hS]
    exact hM (ε x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_lem_83 {κ : Type} [Fintype κ] [DecidableEq κ] {Y' : P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T : κ → (∀ v, Y v) → ℚ} {U : (∀ v, Y' v) → ℚ} {q : ℕ} (hq : 0 < q)
        {H : ℝ} (hH : q ≤ H)
    (h : ∀ u, AuxNs2818 ((q : ℚ) • T u) U) (s : Z → P) :
    AuxNs6438 A A' H (∑ u, T u) (aux_sym_6806 (finset_aux (A := κ) univ) (push (Sum.elim id s) U)) := by
  intro C a₀ e
  refine ⟨q, hq, hH, ?_⟩
  have key : ((q : ℚ) • fun x => aux_decl_727 (fun v a b => (C v a b : ℚ)) (∑ u, T u) (ev a₀ e x)) =
      ∑ u, fun x => aux_decl_727 (fun v a b => (C v a b : ℚ)) ((q : ℚ) • T u) (ev a₀ e x) := by
    funext x
    simp [sum_eq_of_finset_lem_136, aux_eq_lem_8927, Finset.sum_apply, Finset.mul_sum]
  rw [key]
  exact AuxNs2818.aux_sym_39 fun u => (aux_lem_27827 a₀ e s _).trans ((AuxNs2818.trans ⟨C, fun _ => rfl⟩ (h u)).push _)

abbrev AuxNs334 {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) :=
  aux_sym_3244 fun b => aux_sym_6806 (finset_aux (A := Fin (N b)) (univ : Finset P))
      (push (Sum.elim id (s b)) (aux_sym_55 S b))

omit [Nonempty P] in
theorem aux_lem_10250 {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j))
    (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (AuxNs334 S N s) :=
  Integral.aux_sym_3244 fun _ => (of_finset_lem_158 _).aux_sym_6806 ((Integral.aux_decl_529 fun _ => hS _).push _)

set_option synthInstance.maxSize 512 in
theorem sum_eq_of_card_prod_lem_2 {L n : ℕ} (hn : 0 < n) {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v} {t : ι → ℤ}
    (ht : ∀ j, S j (y j) = t j) (aux_sym_9449 : ∀ j, t j ≠ 0) {N : (ι → Fin (L + 1)) → ℕ}
        (s : (ι → Fin (L + 1)) → Z → P)
    (b : ι → Fin (L + 1)) (hN : Fintype.card {u : Fin n × Fin L → ι // auxDef_32 u = b} ≤ N b ^ n)
        {H : ℝ}
    (hH : ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ) ≤ H) :
    AuxNs6438 A A' (H ^ n) (∑ u : {u : Fin n × Fin L → ι // auxDef_32 u = b}, term S u.1)
        (aux_sym_9569 n (AuxNs334 S N s)) := by
  have aux_sym_2439 : 0 < (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs :=
    Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun m _ => aux_sym_9449 _)
  have h_step_6656 : (1 : ℝ) ≤ H ^ n := one_le_pow₀ (le_trans (by exact_mod_cast aux_sym_2439) hH)
  rcases isEmpty_or_nonempty {u : Fin n × Fin L → ι // auxDef_32 u = b} with hκ | hκ
  · intro C a₀ e
    refine ⟨1, one_pos, by simpa using h_step_6656, ?_⟩
    rw [Finset.sum_of_isEmpty, aux_eq_zero_lem_1532]
    simp only [Pi.zero_apply, Nat.cast_one, one_smul]
    exact (funext fun _ => rfl : (fun _ => (0 : ℚ)) = 0) ▸ aux_lem_7328 _
  have h_step_16038 : 0 < N b :=
    Nat.pos_of_ne_zero fun h0 => by simpa [h0, hn.ne'] using Fintype.card_pos.trans_le hN
  haveI : Nonempty (Fin (N b)) := ⟨⟨0, h_step_16038⟩⟩
  intro C a₀ e
  refine (sum_lem_83 (U := aux_sym_9569 n (aux_sym_55 S b)) (q := (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs ^ n)
      (pow_pos aux_sym_2439 n) (by push_cast; exact pow_le_pow_left₀ (by positivity) hH n)
      (fun u => by obtain ⟨u, rfl⟩ := u; exact prod_lem_11 ht hn u) (s b) C a₀ e).aux_lem_4719
    ((((of_finset_card_lem_8 univ (by simpa using hN)).trans (of_finset_lem_283 _ n).2).aux_sym_6806
        (AuxNs2818.sub' (fun _ (x : ∀ v, Fin n → _) i v => x v i) fun _ => rfl)).trans
        ((aux_lem_6657 _ _ n).2.trans
        ((AuxNs2818.aux_lem_6773
        (fun b => aux_sym_6806 (finset_aux (A := Fin (N b)) univ)
        (push (Sum.elim id (s b)) (aux_sym_55 S b))) b).aux_sym_9569 n)))

theorem of_card_sum_lem_3 {X : P → Type} [∀ p, Fintype (X p)] {B : (∀ p, X p) → ℚ} (hB : B ≠ 0)
    {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : AuxNs3436 O (push Sum.inl B) (∑ j, S j)) (L : ℕ)
        {N : (ι → Fin (L + 1)) → ℕ}
    (hN : ∀ n, 0 < n → ∀ b, Fintype.card {u : Fin n × Fin L → ι // auxDef_32 u = b} ≤ N b ^ n)
    (s : (ι → Fin (L + 1)) → Z → P) : AuxNs3436 O (aux_sym_9569 L B) (AuxNs334 S N s) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hB
  choose y hy using fun j => Function.ne_iff.1 (hS j).2
  choose t ht using fun j => (hS j).1 (y j)
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : Σ j, ∀ v, Y v => |(S p.1 p.2 : ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) =>
      (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs
  set H : ℝ := max (((Fintype.card ι : ℝ) * max r 0) ^ L) (max (r' : ℝ) 1)
  have h_step_6656 : 1 ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have key := of_sum_lem_46 (aux_lem_10250 (fun j => (hS j).1) N s) (h.aux_sym_9569 L) (fun _ _ => x₀)
    (fun p (a : Fin L → X p) i => Function.update x₀ p (a i)) (β := ι → Fin (L + 1)) h_step_6656 fun n hn =>
    ⟨fun b => ∑ u : {u : Fin n × Fin L → ι // auxDef_32 u = b}, term S u.1, ?_, fun b =>
        ⟨fun z => ?_, sum_eq_of_card_prod_lem_2 hn ht (fun j h0 => hy j (by simp [ht, h0])) s b (hN n hn b)
        ((Nat.cast_le.2 (hr' b)).trans ((le_max_left _ _).trans (le_max_right _ _)))⟩⟩
  · convert key using 1
    funext x
    simp [aux_sym_9569, push, ev]
  · rw [sum_eq_lem_847]
    exact (Fintype.sum_fiberwise auxDef_32 (term S)).symm
  · dsimp only
    rw [Finset.sum_apply, Rat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun u _ => aux_le_lem_764
        (fun j y => (hr ⟨j, y⟩).trans (le_max_left r 0)) u.1 z).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ]
    refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ ((Fintype.card ι : ℝ) ^ L) ^ n)
        (by positivity)).trans ?_
    · exact_mod_cast (Fintype.card_subtype_le _).trans (by simp [← pow_mul, mul_comm])
    rw [← mul_pow, ← mul_pow]
    gcongr
    exact le_max_left _ _

end aux_sym_4249.AuxNs3216
