module

public import Proofs.Matrix.MatrixNormLog

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open Fintype (card)
noncomputable section
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
def sumDef_157 (w : Y → aux_sym_7418) (r : Y → X) (x : X) : aux_sym_7418 := ∑ y, aux_sym_294 (x = r y) * w y

lemma aux_lem_19017 {w : Y → aux_sym_7418} (h : ∀ y, AuxNs6840 lo hi (w y)) (r : Y → X) (x : X) : AuxNs6840 lo hi (sumDef_157 w r x) :=
  AuxNs6840.aux_sym_39 fun y _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (h y)

variable [Fintype X]
lemma sum_eq_lem_455 (w : Y → aux_sym_7418) (r : Y → X) (G : X → aux_sym_7418) : ∑ x, sumDef_157 w r x * G x = ∑ y, w y * G (r y) := by
  simp only [sumDef_157, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_eq_lem_921 (r y) fun x => w y * G x

lemma sum_le_lem_223 (w : Y → aux_sym_7418) (r : Y → X) : ∑ x, aux_sym_2804 D (sumDef_157 w r x) ≤ ∑ y, aux_sym_2804 D (w y) := by
  refine (sum_le_sum fun x _ => sum_le_of_finset_lem_74 _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => le_of_eq ?_
  rw [Fintype.sum_eq_single (r y) fun x hx => by rw [aux_sym_7818 hx, zero_mul, aux_eq_zero_lem_2150], aux_eq_lem_2840 rfl, one_mul]
end

lemma sum_le_lem_113 {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → aux_sym_7418} {M : A → B → aux_sym_7418}
    (hL : ∑ a, aux_sym_2804 D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, aux_sym_2804 D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, aux_sym_2804 D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, aux_sym_2804 D (L a * M a b) ≤ ∑ a, aux_sym_2804 D (L a) * 2 ^ m := by
        refine sum_le_sum fun a _ => (sum_le_sum fun b _ => aux_le_lem_1846).trans ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hM a) (aux_sym_6881 _ _)
    _ ≤ 2 ^ (c + m) := by
        rw [← sum_mul, pow_add]
        exact mul_le_mul_of_nonneg_right hL (by positivity)

lemma sum_le_of_card_lem_5 {A : Type} [Fintype A] {g m : ℕ} {f : A → aux_sym_7418} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, aux_sym_2804 D (f a) ≤ 2 ^ m) : ∑ a, aux_sym_2804 D (f a) ≤ 2 ^ (g + m) := by
  refine (sum_le_card_nsmul _ _ _ fun a _ => hf a).trans ?_
  rw [card_univ, nsmul_eq_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)

lemma aux_le_lem_2103 {a b : aux_sym_7418} {c m : ℕ} (ha : aux_sym_2804 D a ≤ 2 ^ c) (hb : aux_sym_2804 D b ≤ 2 ^ m) :
    aux_sym_2804 D (a * b) ≤ 2 ^ (c + m) :=
  aux_le_lem_1846.trans (pow_add (2 : ℝ) c m ▸ mul_le_mul ha hb (aux_sym_6881 _ _) (by positivity))

lemma sum_prod_le_of_card_lem_2 {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → aux_sym_7418}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, aux_sym_2804 D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, aux_sym_2804 D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  calc _ = ∏ q, ∑ a, ∑ b, aux_sym_2804 D (M q a b) := by simp only [Fintype.sum_prod_type, ← sum_prod_eq_lem_34]
    _ ≤ ∏ _ : Q, 2 ^ m :=
        prod_le_prod₀ (fun q _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => aux_sym_6881 _ _) fun q _ => hM q
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma sum_eq_lem_779 (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)

lemma sum_eq_lem_96 (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun q => (q.1.2.1.2, q.1.2.2.2, (q.1.1, q.1.2.1.1, q.1.2.2.1), q.2),
      fun p => ((p.2.2.1.1, (p.2.2.1.2.1, p.1), (p.2.2.1.2.2, p.2.1)), p.2.2.2), fun _ => rfl, fun _ => rfl⟩
    _ _ fun _ => rfl
end

namespace AuxNs3503
variable {X Y Y' J : Type} {n : ℝ}
lemma aux_sym_189 {T : X → Y → aux_sym_7418} (h : AuxNs3503 n T) : 0 ≤ n :=
  let ⟨_, _, _, _, e, _⟩ := h; (Nat.cast_nonneg _).trans e

lemma aux_lem_332 [Fintype Y'] {T : X → Y × Y' → aux_sym_7418} (h : AuxNs3503 n T) : AuxNs3503 n fun x y => ∑ b, T x (y, b) :=
  (AuxNs3503.aux_sym_39 (X' := Unit) (h.comp Prod.fst id)).congr fun x y => by simp

lemma aux_lem_129 {T : X → Y → aux_sym_7418} (h : AuxNs3503 n T) (f : Y → aux_sym_7418) : AuxNs3503 n fun x y => T x y * f y :=
  (h.mul (AuxNs3503.right f)).mono (mul_one n).le

lemma index [Fintype J] (A : J → X → aux_sym_7418) (B : Y → aux_sym_7418) (j : Y → J) : AuxNs3503 (card J) fun x y => A (j y) x * B y :=
  ⟨J, inferInstance, A, fun m y => aux_sym_294 (m = j y) * B y, le_rfl, fun x y => by
    simp only [mul_left_comm (A _ x)]
    exact (sum_eq_lem_921 (j y) fun m => A m x * B y).symm⟩
end AuxNs3503

lemma le_of_matrix_lem_101 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  refine le_trans ?_ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  refine Submodule.finrank_mono ?_
  rw [Matrix.mulVecLin_add]
  exact LinearMap.range_add_le _ _

lemma Frame.Flat.aux_sym_6851 {aux_sym_2504 : Frame} {i i' j h : ℕ} (hF : aux_sym_2504.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ aux_sym_2504.H (j - 1) ≤ h ∧ h ≤ aux_sym_2504.H j :=
  ⟨hF.1.trans e, (hF.aux_sym_60 e e'.le le_rfl).2.1, (hF.2.2 j e e').ge⟩

lemma aux_eq_lem_5925 {aux_sym_2504 : Frame} {i k h : ℕ} {w : aux_sym_7418} (hF : aux_sym_2504.Flat i (i + k) h) (he : AuxNs6840 0 i w) :
    aux_sym_4773 aux_sym_2504.H (i + k) w = aux_sym_4773 aux_sym_2504.H i w := by
  have all j (hj : j ≤ k) : aux_sym_4773 aux_sym_2504.H (i + j) w = aux_sym_4773 aux_sym_2504.H i w := by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := hF.aux_sym_6851 (j := i + j) (by omega) (by omega)
      rw [← ih (by omega)]
      exact aux_eq_lem_9889 h1 (he.mono le_rfl (Nat.le_add_right ..)) (h2.trans h3)
  exact all k le_rfl

end
end aux_sym_4249.AuxNs385
