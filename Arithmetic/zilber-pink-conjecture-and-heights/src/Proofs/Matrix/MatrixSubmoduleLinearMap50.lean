module
public import Proofs.Matrix.MatrixNormLog4

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open Fintype (card)
noncomputable section
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
def sumDef_157 (w : Y → aux_sym_7418) (r : Y → X) (x : X) : aux_sym_7418 := ∑ y, aux_sym_294 (x = r y) * w y

lemma aux_lem_19017 {w : Y → aux_sym_7418} (h : ∀ y, AuxNs6840 lo hi (w y)) (r : Y → X) (x : X) : AuxNs6840 lo hi (sumDef_157 w r x) := by
  exact AuxNs6840.aux_sym_39 fun y _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (h y)

variable [Fintype X]
lemma sum_eq_lem_455 (w : Y → aux_sym_7418) (r : Y → X) (G : X → aux_sym_7418) : ∑ x, sumDef_157 w r x * G x = ∑ y, w y * G (r y) := by
  simp only [sumDef_157, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [mul_assoc]
  exact sum_eq_lem_921 (r y) fun x => w y * G x

lemma sum_le_lem_223 (w : Y → aux_sym_7418) (r : Y → X) : ∑ x, aux_sym_2804 D (sumDef_157 w r x) ≤ ∑ y, aux_sym_2804 D (w y) := by
  refine (Finset.sum_le_sum fun x _ => sum_le_of_finset_lem_74 _ _).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (r y) (fun x _ hx => by rw [aux_sym_7818 hx, zero_mul, aux_eq_zero_lem_2150]) (by simp),
    aux_eq_lem_2840 rfl, one_mul]
end

lemma sum_le_lem_113 {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → aux_sym_7418} {M : A → B → aux_sym_7418}
    (hL : ∑ a, aux_sym_2804 D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, aux_sym_2804 D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, aux_sym_2804 D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, aux_sym_2804 D (L a * M a b) ≤ ∑ a, aux_sym_2804 D (L a) * ∑ b, aux_sym_2804 D (M a b) := by
        simp_rw [Finset.mul_sum]; gcongr; exact aux_le_lem_1846
    _ ≤ ∑ a, aux_sym_2804 D (L a) * 2 ^ m := by gcongr with a; exacts [aux_sym_6881 _ _, hM a]
    _ = (∑ a, aux_sym_2804 D (L a)) * 2 ^ m := by rw [Finset.sum_mul]
    _ ≤ 2 ^ c * 2 ^ m := by gcongr
    _ = 2 ^ (c + m) := (pow_add _ _ _).symm

lemma sum_le_of_card_lem_5 {A : Type} [Fintype A] {g m : ℕ} {f : A → aux_sym_7418} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, aux_sym_2804 D (f a) ≤ 2 ^ m) : ∑ a, aux_sym_2804 D (f a) ≤ 2 ^ (g + m) := by
  calc ∑ a, aux_sym_2804 D (f a) ≤ ∑ _a : A, (2 : ℝ) ^ m := Finset.sum_le_sum fun a _ => hf a
    _ = card A * 2 ^ m := by simp
    _ ≤ 2 ^ g * 2 ^ m := by gcongr; exact_mod_cast hA
    _ = 2 ^ (g + m) := (pow_add _ _ _).symm

lemma aux_le_lem_2103 {a b : aux_sym_7418} {c m : ℕ} (ha : aux_sym_2804 D a ≤ 2 ^ c) (hb : aux_sym_2804 D b ≤ 2 ^ m) :
    aux_sym_2804 D (a * b) ≤ 2 ^ (c + m) := by
  exact aux_le_lem_1846.trans (by rw [pow_add]; exact mul_le_mul ha hb (aux_sym_6881 _ _) (by positivity))

lemma sum_prod_le_of_card_lem_2 {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → aux_sym_7418}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, aux_sym_2804 D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, aux_sym_2804 D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  rw [Fintype.sum_prod_type]
  have e1 (a : Q → A) : ∑ b : Q → B, ∏ q, aux_sym_2804 D (M q (a q) (b q)) = ∏ q, ∑ b, aux_sym_2804 D (M q (a q) b) :=
    (Fintype.prod_sum fun q b => aux_sym_2804 D (M q (a q) b)).symm
  rw [Finset.sum_congr rfl fun a _ => e1 a, ← Fintype.prod_sum fun q a => ∑ b, aux_sym_2804 D (M q a b)]
  calc ∏ q, ∑ a, ∑ b, aux_sym_2804 D (M q a b) ≤ ∏ _q : Q, (2 : ℝ) ^ m :=
        Finset.prod_le_prod₀ (fun q _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => aux_sym_6881 _ _)
          fun q _ => hM q
    _ = 2 ^ (m * card Q) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    _ ≤ 2 ^ (n * m) := pow_le_pow_right₀ one_le_two (by rw [mul_comm]; exact Nat.mul_le_mul_right m hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma sum_eq_lem_779 (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma sum_eq_lem_96 (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => ((x.1.2.1.2, x.1.2.2.2), ((x.1.1, x.1.2.1.1, x.1.2.2.1), x.2))
      invFun := fun y => ((y.2.1.1, (y.2.1.2.1, y.1.1), (y.2.1.2.2, y.1.2)), y.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl
end

namespace AuxNs3503
variable {X Y Y' J : Type} {n : ℝ}
lemma aux_sym_189 {T : X → Y → aux_sym_7418} (h : AuxNs3503 n T) : 0 ≤ n := by
  obtain ⟨M, _, A, B, hc, -⟩ := h
  exact (Nat.cast_nonneg _).trans hc

lemma aux_lem_332 [Fintype Y'] {T : X → Y × Y' → aux_sym_7418} (h : AuxNs3503 n T) : AuxNs3503 n fun x y => ∑ b, T x (y, b) := by
  obtain ⟨M, _, A, B, hc, hT⟩ := h
  refine ⟨M, inferInstance, A, fun m y => ∑ b, B m (y, b), hc, fun x y => ?_⟩
  simp only [hT, Finset.mul_sum]
  exact Finset.sum_comm

lemma aux_lem_129 {T : X → Y → aux_sym_7418} (h : AuxNs3503 n T) (f : Y → aux_sym_7418) : AuxNs3503 n fun x y => T x y * f y := by
  obtain ⟨M, _, A, B, hc, hT⟩ := h
  exact ⟨M, inferInstance, A, fun m y => B m y * f y, hc, fun x y => by simp only [hT, Finset.sum_mul, mul_assoc]⟩

lemma index [Fintype J] (A : J → X → aux_sym_7418) (B : Y → aux_sym_7418) (j : Y → J) : AuxNs3503 (card J) fun x y => A (j y) x * B y := by
  refine ⟨J, inferInstance, A, fun m y => aux_sym_294 (m = j y) * B y, le_rfl, fun x y => ?_⟩
  exact (sum_eq_lem_921 (j y) fun m => A m x * B y).symm.trans (Finset.sum_congr rfl fun m _ => by ring)
end AuxNs3503

lemma le_of_matrix_lem_101 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma Frame.Flat.aux_sym_6851 {aux_sym_2504 : Frame} {i i' j h : ℕ} (hF : aux_sym_2504.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ aux_sym_2504.H (j - 1) ≤ h ∧ h ≤ aux_sym_2504.H j := by
  obtain ⟨h1, h2, h3⟩ := hF.aux_sym_60 e e'.le le_rfl
  exact ⟨h1, h2, (h3 j le_rfl e').ge⟩

lemma aux_eq_lem_5925 {aux_sym_2504 : Frame} {i k h : ℕ} {w : aux_sym_7418} (hF : aux_sym_2504.Flat i (i + k) h) (he : AuxNs6840 0 i w) :
    aux_sym_4773 aux_sym_2504.H (i + k) w = aux_sym_4773 aux_sym_2504.H i w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := hF.aux_sym_6851 (j := i + k) (by omega) (by omega)
    rw [← add_assoc, aux_eq_lem_9889 h1 (he.mono le_rfl (by omega)) (h2.trans h3),
      ih (hF.aux_sym_60 le_rfl (by omega) (by omega))]

end
end aux_sym_4249.AuxNs385
