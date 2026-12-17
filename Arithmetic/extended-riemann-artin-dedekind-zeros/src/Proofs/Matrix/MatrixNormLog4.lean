module

public import Proofs.Finset.FinsetCardCoeffEq2
import Proofs.Finset.FinsetCardSum82
import Proofs.Matrix.MatrixDetSubmodule31

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical AuxNs1523
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def auxDef_7743 {U : Type} [Fintype U] (σ : ℕ) (st : U → optionDef_97) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem sum_prod_of_card_lem {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : AuxNs841) (ℓ : Y → ℚ)
    (I : Y → U → Prop)
    (g : Y → U → optionDef_97 → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (h_step_52772 : ∀ y, auxDef_2583 (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = aux_sym_294 (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      auxDef_2583 (-p.b) (g y u (some false)) ∧ auxDef_2583 p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.AuxNs1035 h (card U) σ) :
    AuxNs1940 (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, aux_sym_294 (I y u))
      (∑ y, ℓ y * ∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ u, g y u (st u)) := by
  obtain ⟨hf1, hf2⟩ := hp
  set E := fun y => ∑ st : U → optionDef_97, aux_sym_294 (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set Z := fun y => ∑ st : U → optionDef_97,
    aux_sym_294 (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, ∏ u, (aux_sym_294 (I y u) : ℚ) =
      ∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ u, g y u (st u) + E y + Z y := fun y => by
    have e : ∀ u, (aux_sym_294 (I y u) : ℚ) = ∑ t, g y u t := fun u => ((hg y u).1).symm
    simp only [E, Z, e, Fintype.prod_sum, ← sum_add_distrib, ← add_mul]
    exact sum_congr rfl fun st _ => (one_mul _).symm.trans
      (congrArg (· * _) (aux_le_lem_8663 (σ := σ) fun b => #{u | st u = some b}))
  have hE : |∑ y, ℓ y * E y| ≤ 1 / 2 ^ s := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (card_sum_le_lem_70 (g y) (fun u => by
        rw [(hg y u).1, aux_sym_1225]; split_ifs <;> simp) fun u => (hg y u).2.1)
        (abs_nonneg _))).trans ?_)
    rw [← sum_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (∑ y, |ℓ y|) * 2 ^ (2 * card U) * 2 ^ s ≤ 2 ^ c * 2 ^ (2 * card U) * 2 ^ s := by gcongr
      _ = 2 ^ (c + 2 * card U + s) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (p.e * σ) := pow_le_pow_right₀ one_le_two (by omega)
  have aux_sym_5944 : auxDef_2583 0 (∑ y, ℓ y * Z y) := by
    refine sum_mem_of_finset_lem_16 fun y _ => aux_lem_25278 (aux_lem_18357 (k' := (p.ζ : ℤ) * σ - p.b * card U)
      (h_step_52772 y) (sum_mem_of_finset_lem_16 fun st _ => ?_)) ?_
    · by_cases hs : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
      · rw [aux_eq_lem_2840 hs, one_mul]
        exact card_prod_of_sum_lem (g y) (fun u => by rw [(hg y u).1]; exact aux_lem_5929 _)
          (fun u => (hg y u).2.2.1) (fun u => (hg y u).2.2.2) st hs.2
      · rw [aux_sym_7818 hs, zero_mul]; exact aux_lem_25686
    · zify at hf2; linarith
  obtain ⟨z, hz⟩ := aux_sym_5944
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  convert hE using 2
  rw [← hz]
  simp only [hsplit, mul_add, sum_add_distrib]
  ring

private lemma sum_prod_le_of_card_lem {U : Type} [Fintype U] {m u σ : ℕ} (g : U → optionDef_97 → aux_sym_7418)
    (hg : ∀ v t, aux_sym_2804 D (g v t) ≤ 2 ^ m) (hU : card U ≤ u) :
    aux_sym_2804 D (∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) := by
  calc _ ≤ ∑ st : U → optionDef_97, ∏ v, aux_sym_2804 D (g v (st v)) := (sum_le_of_finset_lem_74 _ _).trans (sum_le_sum
        fun st _ => aux_le_lem_1846.trans ((mul_le_of_le_one_left (aux_sym_6881 _ _)
          (aux_le_lem_3759 _)).trans (prod_le_of_finset_lem_17 _ _)))
    _ = ∏ v, ∑ t, aux_sym_2804 D (g v t) := sum_prod_eq_lem_34 fun v t => aux_sym_2804 D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ =>
        aux_sym_6881 _ _) fun v _ => by
        rw [sum_eq_lem_23, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos (α := ℝ)) m]
    _ = 2 ^ (card U * (m + 2)) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem sum_prod_of_card_lem_5 {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : AuxNs841} (L : Y → aux_sym_7418)
    (I : Y → U → Prop)
    (g : Y → U → optionDef_97 → aux_sym_7418) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i)
    (hL : ∀ y, AuxNs6840 0 i (L y))
    (hn : ∑ y, aux_sym_2804 D (L y) ≤ 2 ^ c) (hg : ∀ y u, AuxNs2322 D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.AuxNs1035 h u σ) :
    AuxNs1940 (2 / 2 ^ s) (aux_sym_4773 H i (∑ y, L y * ∏ u, aux_sym_294 (I y u)))
      (aux_sym_4773 H (i + 1) (∑ y, L y * ∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ u, g y u (st u))) := by
  have h_step_12143 : ∀ y, AuxNs6840 i (i + 1) (∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ u, g y u (st u)) := fun y =>
    AuxNs6840.aux_sym_39 fun st _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun u _ => (hg y u).aux_sym_2 _)
  have hP : ∀ e k, auxDef_7234 H i (e + Finsupp.single i k) ↔ auxDef_7234 H i e := finsupp_iff_lem_9 le_rfl
  have aux_sym_5617 : ∀ {ι : Type} (s : Finset ι) (f : ι → aux_sym_7418), ev (∑ j ∈ s, f j) = ∑ j ∈ s, ev (f j) :=
    fun s f => sum_eq_of_finset_lem_5 s f
  have ex : ∀ b : Y → aux_sym_7418, (∀ y, AuxNs6840 i (i + 1) (b y)) →
      aux_sym_4773 H i (∑ y, L y * b y) = ∑ y, aux_sym_4773 H i (L y) * ev (b y) := fun b hb => by
    simp only [aux_sym_4773, sum_eq_of_finset_lem_5]; exact sum_congr rfl fun y _ => eq_of_finsupp_lem_3 hP (hb y)
  have hl : ∑ y, |aux_sym_4773 H i (L y)| ≤ (2 : ℚ) ^ c := by
    exact_mod_cast (sum_le_sum fun y _ => aux_le_lem_9603 hi (hL y)).trans hn
  have aux_sym_4200 := sum_prod_of_card_lem (s := s) p (fun y => aux_sym_4773 H i (L y)) I (fun y u t => ev (g y u t)) hl
    (fun y => aux_lem_25278 (aux_lem_5633 hi (hL y)) (by omega))
    (fun y u => ⟨(hg y u).sum, (hg y u).small, (hg y u).pole, (hg y u).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hW : aux_sym_2804 D (∑ y, L y * ∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ u, g y u (st u)) ≤
      2 ^ (c + u * (p.m + 2)) := by
    calc _ ≤ ∑ y, aux_sym_2804 D (L y) * 2 ^ (u * (p.m + 2)) := (sum_le_of_finset_lem_74 _ _).trans (sum_le_sum
          fun y _ => aux_le_lem_1846.trans (mul_le_mul_of_nonneg_left
            (sum_prod_le_of_card_lem _ (fun v t => (hg y v).norm t) hU) (aux_sym_6881 _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  have ht := trunc (H := H) (s := s) (AuxNs6840.aux_sym_39 fun y _ => ((hL y).mono le_rfl (Nat.le_succ i)).mul
    ((h_step_12143 y).mono (Nat.zero_le _) le_rfl)) hW (by omega)
  rw [ex _ fun y => AuxNs6840.aux_decl_100 fun u _ => (AuxNs5954.aux_sym_294 _).aux_sym_2]
  rw [ex _ h_step_12143] at ht
  simp only [aux_sym_5617, aux_sym_3137, aux_eq_lem_2944, prod_eq_lem_50] at ht ⊢
  exact (aux_sym_4200.trans ht).mono (le_of_eq (by ring))

lemma AuxNs2322.aux_decl_60 (p : AuxNs841) : AuxNs2322 D i p True fun s => aux_sym_294 (s = none) :=
  ⟨fun _ => (AuxNs5954.aux_sym_294 _).aux_sym_2, by simp only [sum_eq_lem_23, aux_eq_lem_2944]; simp,
    by rw [aux_eq_lem_2944]; simp, by rw [aux_eq_lem_2944]; simp [aux_lem_25686], by rw [aux_eq_lem_2944]; simp [aux_lem_25686],
    fun _ => (aux_le_lem_3759 _).trans (one_le_pow₀ one_le_two)⟩

lemma AuxNs2322.mono {p p' : AuxNs841} {I : Prop} {g : optionDef_97 → aux_sym_7418} (h : AuxNs2322 D i p I g) (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : AuxNs2322 D i p' I g :=
  ⟨h.aux_sym_2, h.sum, h.small.trans (by gcongr; norm_num), aux_lem_25278 h.pole (by omega),
    aux_lem_25278 h.div (by exact_mod_cast h3),
    fun s => (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)⟩

theorem matrix_le_of_coeff_lem {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : aux_sym_2678 → Prop)
    (T : X → Y → aux_sym_7418)
    (hT : AuxNs3503 n T) (he : ∀ x y, AuxNs6840 0 i (T x y))
    (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, aux_sym_272 e ≤ d) :
    ((Matrix.of fun x y => coeffSumDef_4 P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, _, A, B, hM, hAB⟩ := hT
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := by
        exact_mod_cast matrix_card_le_of_coeff_lem (i := i) P T A B hAB fun x y e aux_sym_7719 =>
          ⟨fun j hj => (he x y e aux_sym_7719 j hj).2, hd x y e aux_sym_7719⟩
    _ ≤ _ := by push_cast; gcongr

theorem log_card_le_of_matrix_lem_13 {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, AuxNs1940 (1 / (16 * card X)) (aux_sym_294 (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) :=
  log_card_le_of_matrix_lem A hA hc

namespace AuxNs3503
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → aux_sym_7418}
lemma mono (h : AuxNs3503 n T) (e : n ≤ n') : AuxNs3503 n' T :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1.trans e, h2⟩
lemma congr (h : AuxNs3503 n T) (e : ∀ x y, T' x y = T x y) : AuxNs3503 n T' :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1, fun x y => (e x y).trans (h2 x y)⟩
lemma comp (h : AuxNs3503 n T) (f : X' → X) (g : Y' → Y) : AuxNs3503 n fun x y => T (f x) (g y) :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, fun m x => A m (f x), fun m y => B m (g y), h1, fun _ _ => h2 _ _⟩
lemma swap (h : AuxNs3503 n T) : AuxNs3503 n fun y x => T x y :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, B, A, h1, fun x y => (h2 y x).trans (sum_congr rfl fun _ _ => mul_comm _ _)⟩
lemma left (f : X → aux_sym_7418) : AuxNs3503 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ x => f x, fun _ _ => 1, by simp, fun _ _ => by simp⟩
lemma right (f : Y → aux_sym_7418) : AuxNs3503 1 fun (_ : X) y => f y :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ y => f y, by simp, fun _ _ => by simp⟩
lemma triv [Fintype X] (T : X → Y → aux_sym_7418) : AuxNs3503 (card X) T :=
  ⟨X, inferInstance, fun m x => aux_sym_294 (m = x), fun m y => T m y, le_rfl,
    fun x y => (sum_eq_lem_921 x fun m => T m y).symm⟩
lemma mul (h : AuxNs3503 n T) (h' : AuxNs3503 n' T') : AuxNs3503 (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, _, A, B, h1, h2⟩ := h
  obtain ⟨M', _, A', B', h_step_48525, h2'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y,
    ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul h1 h_step_48525 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)
  · beta_reduce; rw [h2, h2', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
lemma aux_sym_10853 [Fintype J] {T : J → X → Y → aux_sym_7418} (h : ∀ j, AuxNs3503 n (T j)) :
    AuxNs3503 (card J * n) fun x y => ∑ j, T j x y := by
  choose M hM A B h1 h2 using h
  refine ⟨Σ j, M j, inferInstance, fun q x => A q.1 q.2 x, fun q y => B q.1 q.2 y, ?_,
    fun x y => by beta_reduce; rw [Fintype.sum_sigma]; exact sum_congr rfl fun j _ => h2 j x y⟩
  rw [Fintype.card_sigma, Nat.cast_sum]
  exact (sum_le_sum fun j _ => h1 j).trans (by simp)
lemma aux_sym_39 [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → aux_sym_7418} (h : AuxNs3503 n T) :
    AuxNs3503 n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, i, A, B, h1, h2⟩ := h
  refine ⟨M, i, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), h1, fun x y => ?_⟩
  simp only [h2, sum_mul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
end AuxNs3503

open W (F)
def AuxNs200 {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → aux_sym_7418) : Prop :=
  AuxNs3503 (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace AuxNs200
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → aux_sym_7418}
lemma mono (h : AuxNs200 sd b T) (e : b ≤ b') : AuxNs200 sd b' T :=
  AuxNs3503.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : AuxNs200 sd b T) (e : ∀ x, T' x = T x) : AuxNs200 sd b T' :=
  AuxNs3503.congr h fun _ _ => e _
lemma aux_sym_256 : AuxNs200 sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun e _ => e.elim, fun e _ => e.elim, by simp; positivity,
    fun _ _ => by simp⟩
lemma aux_sym_60 {h_step_1143 : Λ' → Bool} (h : AuxNs200 sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, h_step_1143 j = sd i → x j = y j) → g x i = g y i) :
    AuxNs200 h_step_1143 b fun x => T (g x) :=
  (AuxNs3503.comp h g g).congr fun x y => congrArg T <| funext fun i => by
    cases hs : sd i <;> exact hg i _ _ fun j hj => by simp [hj, hs]
lemma aux_sym_9758 {h_step_1143 : Λ' → Bool} (h : AuxNs200 sd b T) (r : Λ → Λ') (e : ∀ i, h_step_1143 (r i) = sd i) :
    AuxNs200 h_step_1143 b fun x => T fun i => x (r i) :=
  h.aux_sym_60 (fun x i => x (r i)) fun i _ _ hxy => hxy _ (e i)
lemma aux_decl_367 (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : AuxNs200 sd 0 T := by
  unfold AuxNs200; rw [Real.rpow_zero]
  cases p
  · exact (AuxNs3503.left fun x => T x).congr fun x y => h _ _ fun j hj => by simp [hj]
  · exact (AuxNs3503.right fun y => T y).congr fun x y => h _ _ fun j hj => by simp [hj]
lemma mul (h : AuxNs200 sd b T) (h' : AuxNs200 sd b' T') : AuxNs200 sd (b + b') fun x => T x * T' x := by
  unfold AuxNs200; rw [Real.rpow_add two_pos]; exact AuxNs3503.mul h h'
lemma aux_decl_100 [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → aux_sym_7418} (h : ∀ j, AuxNs200 sd (b j) (T j)) :
    AuxNs200 sd (∑ j, b j) fun x => ∏ j, T j x := by
  refine Finset.induction_on (univ : Finset J) ?_ fun a s ha ih => ?_
  · simpa using aux_decl_367 (sd := sd) (T := fun _ => 1) true fun _ _ _ => rfl
  · simpa [sum_insert ha, prod_insert ha] using (h a).mul ih
lemma aux_sym_39 [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → aux_sym_7418} (p : Λ' → Bool) (h : AuxNs200 (Sum.elim sd p) b T) :
    AuxNs200 sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := Equiv.piEquivPiSubtypeProd (p · = true) fun _ => F
  refine (AuxNs3503.aux_sym_39 (AuxNs3503.comp h
    (fun q : (Λ → F) × ({k // ¬ p k} → F) => Sum.elim q.1 fun k => e.symm (0, q.2) k)
    (fun q : (Λ → F) × ({k // p k} → F) => Sum.elim q.1 fun k => e.symm (q.2, 0) k))).congr
    fun x y => ?_
  beta_reduce
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext fun j => ?_)
  rcases j with l | k
  · simp only [Sum.elim_inl]; cases sd l <;> rfl
  · cases hk : p k <;> simp [e, hk]
lemma aux_decl_669 (i j : Λ) : AuxNs200 sd (if sd i = sd j then 0 else 1) fun x => aux_sym_294 (x i = x j) := by
  split_ifs with hs
  · exact aux_decl_367 (sd i) fun x y hxy => by rw [hxy i rfl, hxy j hs.symm]
  have w : AuxNs3503 (2 ^ (1 : ℝ)) fun a b : F => (aux_sym_294 (a = b) : aux_sym_7418) := (AuxNs3503.triv _).mono (by simp)
  cases hi : sd i <;> cases hj : sd j <;> simp [hi, hj] at hs
  · exact (w.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, cond_true, cond_false]
  · exact (w.comp (· j) (· i)).congr fun x y => by
      simp only [hi, hj, cond_true, cond_false]; exact aux_eq_lem_4920 eq_comm
lemma aux_sym_10853 [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → aux_sym_7418}
    (h : ∀ j, AuxNs200 sd b (T j)) : AuxNs200 sd (b + n) fun x => ∑ j, T j x := by
  unfold AuxNs200 at h ⊢
  refine (AuxNs3503.aux_sym_10853 h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  gcongr
  exact_mod_cast hn
end AuxNs200

end
end aux_sym_4249.AuxNs385
