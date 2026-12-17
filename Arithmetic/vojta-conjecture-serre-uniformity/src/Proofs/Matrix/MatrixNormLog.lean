module

public import Proofs.Finset.FinsetCardCoeffEq
import Proofs.Finset.FinsetCardSum43
import Proofs.Matrix.MatrixDetSubmodule11

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical AuxNs1523
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def auxDef_7743 {U : Type} [Fintype U] (σ : ℕ) (st : U → optionDef_97) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem sum_prod_of_card_lem {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : AuxNs841) (ℓ : Y → ℚ) (I : Y → U → Prop)
    (g : Y → U → optionDef_97 → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (h_step_52772 : ∀ y, auxDef_2583 (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = aux_sym_294 (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      auxDef_2583 (-p.b) (g y u (some false)) ∧ auxDef_2583 p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.AuxNs1035 h (card U) σ) :
    AuxNs1940 (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, aux_sym_294 (I y u))
      (∑ y, ℓ y * ∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ u, g y u (st u)) := by
  set h_step_15409 : Y → ℚ := fun y => ∑ st : U → optionDef_97, aux_sym_294 (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set h_step_3000 : Y → ℚ := fun y => ∑ st : U → optionDef_97,
    aux_sym_294 (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, (∏ u, aux_sym_294 (I y u) : ℚ) =
      ∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ u, g y u (st u) + h_step_15409 y + h_step_3000 y := fun y => by
    simp only [h_step_15409, h_step_3000, ← sum_add_distrib, ← add_mul, ← fun u => (hg y u).1, ← sum_prod_eq_lem_34]
    refine sum_congr rfl fun st _ => ?_
    rw [auxDef_7743, ← aux_le_lem_8663 fun b => #{u | st u = some b}, one_mul]
  have hE : ∀ y, |h_step_15409 y| ≤ 1 / 2 ^ h := fun y => by
    refine (card_sum_le_lem_70 (g y) (fun u => ?_) fun u => (hg y u).2.1).trans ?_
    · rw [(hg y u).1]
      by_cases hI : I y u <;> simp [hI]
    · rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
      exact pow_le_pow_right₀ one_le_two hp.1
  have aux_sym_5944 : ∀ y, auxDef_2583 h (h_step_3000 y) := fun y => sum_mem_of_finset_lem_16 fun st _ => by
    by_cases hst : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
    · rw [aux_eq_lem_2840 hst, one_mul]
      refine aux_lem_25278 (card_prod_of_sum_lem (g y) (fun u => (hg y u).1 ▸ aux_lem_5929 _) (fun u => (hg y u).2.2.1)
        (fun u => (hg y u).2.2.2) st hst.2) ?_
      have : (h : ℤ) + p.b * card U ≤ p.ζ * σ := by exact_mod_cast hp.2
      linarith
    · rw [aux_sym_7818 hst, zero_mul]
      exact aux_lem_25686
  obtain ⟨z, hz⟩ : auxDef_2583 0 (∑ y, ℓ y * h_step_3000 y) :=
    sum_mem_of_finset_lem_16 fun y _ => aux_lem_25278 (aux_lem_18357 (h_step_52772 y) (aux_sym_5944 y)) (by omega)
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  simp only [hsplit, mul_add, sum_add_distrib, hz]
  rw [add_assoc, add_sub_cancel_left, add_sub_cancel_right]
  calc |∑ y, ℓ y * h_step_15409 y| ≤ ∑ y, |ℓ y| * (1 / 2 ^ h) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE y) (abs_nonneg _))
    _ ≤ 2 ^ c * (1 / 2 ^ h) := by rw [← sum_mul]; gcongr
    _ ≤ 1 / 2 ^ s := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
        exact pow_le_pow_right₀ one_le_two hc

private lemma sum_prod_le_of_card_lem {U : Type} [Fintype U] {m u σ : ℕ} (g : U → optionDef_97 → aux_sym_7418) (hg : ∀ v t, aux_sym_2804 D (g v t) ≤ 2 ^ m)
    (hU : card U ≤ u) : aux_sym_2804 D (∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) :=
  calc _ ≤ ∑ st : U → optionDef_97, ∏ v, aux_sym_2804 D (g v (st v)) :=
        (sum_le_of_finset_lem_74 _ _).trans (sum_le_sum fun st _ => aux_le_lem_1846.trans
          ((mul_le_of_le_one_left (aux_sym_6881 _ _) (aux_le_lem_3759 _)).trans (prod_le_of_finset_lem_17 _ _)))
    _ = ∏ v, ∑ t, aux_sym_2804 D (g v t) := sum_prod_eq_lem_34 fun v t => aux_sym_2804 D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := by
        refine prod_le_prod₀ (fun v _ => sum_nonneg fun t _ => aux_sym_6881 _ _) fun v _ => ?_
        rw [sum_eq_lem_23, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos : (0 : ℝ) < 2) m]
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem sum_prod_of_card_lem_5 {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : AuxNs841} (L : Y → aux_sym_7418) (I : Y → U → Prop)
    (g : Y → U → optionDef_97 → aux_sym_7418) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i) (hL : ∀ y, AuxNs6840 0 i (L y))
    (hn : ∑ y, aux_sym_2804 D (L y) ≤ 2 ^ c) (hg : ∀ y u, AuxNs2322 D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.AuxNs1035 h u σ) :
    AuxNs1940 (2 / 2 ^ s) (aux_sym_4773 H i (∑ y, L y * ∏ u, aux_sym_294 (I y u)))
      (aux_sym_4773 H (i + 1) (∑ y, L y * ∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ u, g y u (st u))) := by
  have h_step_47818 : ∀ b : Y → aux_sym_7418, (∀ y, AuxNs6840 i (i + 1) (b y)) →
      aux_sym_4773 H i (∑ y, L y * b y) = ∑ y, aux_sym_4773 H i (L y) * ev (b y) := fun b hb =>
    (sum_eq_of_finset_lem_5 _ _).trans (sum_congr rfl fun y _ => eq_of_finsupp_lem_3 (finsupp_iff_lem_9 le_rfl) (hb y))
  have hep : ∀ y, AuxNs6840 i (i + 1) (∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ u, g y u (st u)) := fun y =>
    AuxNs6840.aux_sym_39 fun st _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun v _ => (hg y v).aux_sym_2 _)
  have aux_sym_398 : ∀ y, ev (∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ u, g y u (st u)) =
      ∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ u, ev (g y u (st u)) := fun y =>
    (sum_eq_of_finset_lem_5 _ _).trans (sum_congr rfl fun st _ => by rw [← ev, aux_sym_3137, aux_eq_lem_2944, prod_eq_lem_50])
  have hℓ : ∑ y, |aux_sym_4773 H i (L y)| ≤ 2 ^ c := by
    have : ∑ y, (|aux_sym_4773 H i (L y)| : ℝ) ≤ 2 ^ c := (sum_le_sum fun y _ => aux_le_lem_9603 hi (hL y)).trans hn
    exact_mod_cast this
  have hA := sum_prod_of_card_lem (s := s) p (fun y => aux_sym_4773 H i (L y)) I (fun y v t => ev (g y v t)) hℓ
    (fun y => aux_lem_25278 (aux_lem_5633 hi (hL y)) (neg_le_neg (Int.ofNat_le.2 h0)))
    (fun y v => ⟨(hg y v).sum, (hg y v).small, (hg y v).pole, (hg y v).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hT : AuxNs1940 (1 / 2 ^ s) (aux_sym_4773 H i (∑ y, L y * ∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ u, g y u (st u)))
      (aux_sym_4773 H (i + 1) (∑ y, L y * ∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ u, g y u (st u))) := by
    refine trunc (D := D) (c := c + u * (p.m + 2))
      (AuxNs6840.aux_sym_39 fun y _ => ((hL y).mono le_rfl i.le_succ).mul ((hep y).mono i.zero_le le_rfl)) ?_ (hc.trans h1)
    calc _ ≤ ∑ y, aux_sym_2804 D (L y) * 2 ^ (u * (p.m + 2)) :=
          (sum_le_of_finset_lem_74 _ _).trans (sum_le_sum fun y _ => aux_le_lem_1846.trans (mul_le_mul_of_nonneg_left
            (sum_prod_le_of_card_lem (g y) (fun v => (hg y v).norm) hU) (aux_sym_6881 _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  rw [h_step_47818 _ hep] at hT
  rw [h_step_47818 _ fun y => (AuxNs5954.aux_decl_100 fun v => AuxNs5954.aux_sym_294 (I y v)).aux_sym_2]
  simp only [aux_sym_398] at hT
  simp only [prod_eq_lem_50, aux_eq_lem_2944]
  exact (hA.trans hT).mono (le_of_eq (by ring))

lemma AuxNs2322.aux_decl_60 (p : AuxNs841) : AuxNs2322 D i p True fun s => aux_sym_294 (s = none) where
  aux_sym_2 _ := (AuxNs5954.aux_sym_294 _).aux_sym_2
  sum := by simp [aux_eq_lem_2944]
  small := by rw [aux_eq_lem_2944]; simp
  pole := ⟨0, by rw [aux_eq_lem_2944]; simp⟩
  div := ⟨0, by rw [aux_eq_lem_2944]; simp⟩
  norm _ := (aux_le_lem_3759 _).trans (one_le_pow₀ one_le_two)

lemma AuxNs2322.mono {p p' : AuxNs841} {I : Prop} {g : optionDef_97 → aux_sym_7418} (h : AuxNs2322 D i p I g) (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : AuxNs2322 D i p' I g where
  aux_sym_2 := h.aux_sym_2
  sum := h.sum
  small := h.small.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h1))
  pole := aux_lem_25278 h.pole (by omega)
  div := aux_lem_25278 h.div (by omega)
  norm s := (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)

theorem matrix_le_of_coeff_lem {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : aux_sym_2678 → Prop) (T : X → Y → aux_sym_7418)
    (hT : AuxNs3503 n T) (he : ∀ x y, AuxNs6840 0 i (T x y)) (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, aux_sym_272 e ≤ d) :
    ((Matrix.of fun x y => coeffSumDef_4 P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := hT
  have h := matrix_card_le_of_coeff_lem (i := i) (d := d) P T A B hT fun x y e h => ⟨fun j hj => (he x y e h j hj).2, hd x y e h⟩
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := Nat.cast_le.2 h
    _ ≤ _ := by push_cast; gcongr

theorem log_card_le_of_matrix_lem_13 {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, AuxNs1940 (1 / (16 * card X)) (aux_sym_294 (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) := log_card_le_of_matrix_lem A hA hc

namespace AuxNs3503
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → aux_sym_7418}
lemma mono (h : AuxNs3503 n T) (e : n ≤ n') : AuxNs3503 n' T := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, A, B, hM.trans e, hT⟩
lemma congr (h : AuxNs3503 n T) (e : ∀ x y, T' x y = T x y) : AuxNs3503 n T' := by
  rwa [show T' = T from funext₂ e]
lemma comp (h : AuxNs3503 n T) (f : X' → X) (g : Y' → Y) : AuxNs3503 n fun x y => T (f x) (g y) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, fun m x => A m (f x), fun m y => B m (g y), hM, fun x y => hT _ _⟩
lemma swap (h : AuxNs3503 n T) : AuxNs3503 n fun y x => T x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, B, A, hM, fun y x => (hT x y).trans (sum_congr rfl fun m _ => mul_comm _ _)⟩
lemma left (f : X → aux_sym_7418) : AuxNs3503 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ => f, fun _ _ => 1, by simp, fun x y => by simp⟩
lemma right (f : Y → aux_sym_7418) : AuxNs3503 1 fun (_ : X) y => f y := (left f).swap
lemma triv [Fintype X] (T : X → Y → aux_sym_7418) : AuxNs3503 (card X) T :=
  ⟨X, inferInstance, fun m x => aux_sym_294 (m = x), T, le_rfl, fun x y => (sum_eq_lem_921 x fun m => T m y).symm⟩
lemma mul (h : AuxNs3503 n T) (h' : AuxNs3503 n' T') : AuxNs3503 (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  obtain ⟨M', iM', A', B', hM', hT'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y, ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul hM hM' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hM)
  · beta_reduce
    rw [hT, hT', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => mul_mul_mul_comm ..
lemma aux_sym_10853 [Fintype J] {T : J → X → Y → aux_sym_7418} (h : ∀ j, AuxNs3503 n (T j)) :
    AuxNs3503 (card J * n) fun x y => ∑ j, T j x y := by
  choose M iM A B hM hT using h
  refine ⟨Σ j, M j, inferInstance, fun m => A m.1 m.2, fun m => B m.1 m.2, ?_, fun x y => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← card_univ]
    exact sum_le_card_nsmul _ _ _ fun j _ => hM j
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => hT j x y
lemma aux_sym_39 [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → aux_sym_7418} (h : AuxNs3503 n T) :
    AuxNs3503 n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  refine ⟨M, iM, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), hM, fun x y => ?_⟩
  simp only [hT, sum_mul_sum]
  calc ∑ a, ∑ b, ∑ m, A m (x, a) * B m (y, b) = ∑ a, ∑ m, ∑ b, A m (x, a) * B m (y, b) :=
        sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm
end AuxNs3503

open W (F)
def AuxNs200 {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → aux_sym_7418) : Prop :=
  AuxNs3503 (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace AuxNs200
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → aux_sym_7418}
lemma mono (h : AuxNs200 sd b T) (e : b ≤ b') : AuxNs200 sd b' T :=
  AuxNs3503.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : AuxNs200 sd b T) (e : ∀ x, T' x = T x) : AuxNs200 sd b T' := by rwa [funext e]
lemma aux_sym_256 : AuxNs200 sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun _ _ => 0, fun _ _ => 0, by simp; positivity, fun x y => by simp⟩
lemma aux_sym_60 {h_step_1143 : Λ' → Bool} (h : AuxNs200 sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, h_step_1143 j = sd i → x j = y j) → g x i = g y i) : AuxNs200 h_step_1143 b fun x => T (g x) := by
  refine (AuxNs3503.comp h g g).congr fun x y => congrArg T (funext fun i => ?_)
  cases hi : sd i
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_false]
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_true]
lemma aux_sym_9758 {h_step_1143 : Λ' → Bool} (h : AuxNs200 sd b T) (r : Λ → Λ') (e : ∀ i, h_step_1143 (r i) = sd i) :
    AuxNs200 h_step_1143 b fun x => T fun i => x (r i) := h.aux_sym_60 _ fun i _ _ H => H _ (e i)
lemma aux_decl_367 (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : AuxNs200 sd 0 T := by
  rw [AuxNs200, Real.rpow_zero]
  cases p
  · exact (AuxNs3503.left T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_false]
  · exact (AuxNs3503.right T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_true]
lemma mul (h : AuxNs200 sd b T) (h' : AuxNs200 sd b' T') : AuxNs200 sd (b + b') fun x => T x * T' x := by
  rw [AuxNs200, Real.rpow_add two_pos]
  exact AuxNs3503.mul h h'
lemma aux_decl_100 [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → aux_sym_7418} (h : ∀ j, AuxNs200 sd (b j) (T j)) :
    AuxNs200 sd (∑ j, b j) fun x => ∏ j, T j x := by
  induction (univ : Finset J) using Finset.induction_on with
  | empty => exact aux_decl_367 true fun _ _ _ => rfl
  | insert j s e i => simpa only [sum_insert e, prod_insert e] using (h j).mul i
lemma aux_sym_39 [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → aux_sym_7418} (p : Λ' → Bool) (h : AuxNs200 (Sum.elim sd p) b T) :
    AuxNs200 sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := (Equiv.piEquivPiSubtypeProd (fun j => p j = true) fun _ => F).symm
  have h' := AuxNs3503.aux_sym_39 (AuxNs3503.comp h (fun z : (Λ → F) × ({j // ¬ p j = true} → F) => Sum.elim z.1 (e (0, z.2)))
    fun z : (Λ → F) × ({j // p j = true} → F) => Sum.elim z.1 (e (z.2, 0)))
  refine h'.congr fun x y => ?_
  beta_reduce
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext ?_)
  rintro (j | j)
  · cases hj : sd j <;> simp [hj]
  · cases hj : p j <;> simp [hj, e]
lemma aux_decl_669 (i j : Λ) : AuxNs200 sd (if sd i = sd j then 0 else 1) fun x => aux_sym_294 (x i = x j) := by
  split_ifs with hij
  · exact aux_decl_367 (sd i) fun x y e => by rw [e i rfl, e j hij.symm]
  · have h : AuxNs3503 (2 ^ (1 : ℝ)) fun a c : F => (aux_sym_294 (a = c) : aux_sym_7418) := (AuxNs3503.triv _).mono (by simp)
    cases hi : sd i
    · have hj : sd j = true := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
    · have hj : sd j = false := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).swap.congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
lemma aux_sym_10853 [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → aux_sym_7418} (h : ∀ j, AuxNs200 sd b (T j)) :
    AuxNs200 sd (b + n) fun x => ∑ j, T j x := by
  refine (AuxNs3503.aux_sym_10853 h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
end AuxNs200

end
end aux_sym_4249.AuxNs385
