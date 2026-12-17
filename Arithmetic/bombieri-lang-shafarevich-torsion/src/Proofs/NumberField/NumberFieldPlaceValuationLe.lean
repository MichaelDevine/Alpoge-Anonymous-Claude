import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation3
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLe
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3482.B.AuxNs3591
open MvPolynomial Module aux_sym_10583 AuxNs aux_sym_5167.V.aux_sym_7037 Height NumberField
open aux_sym_5167.V (AuxStruct13)
open Fintype (card)
noncomputable section

variable {σ τ L F : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem aux_decl_268 {j k n x y : ℕ} (h : y ≤ T k x) (e : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := aux_decl_548 (aux_le_lem_10082 h) e le_rfl
theorem aux_sym_10582 (g : ℕ) : (g + 65536) * (g + 65536) ≤ T 1 g := aux_le_lem_4 (aux_lem_30024 0 g)
attribute [local irreducible] T
theorem aux_lem_8377 (a : aux_sym_388 g P) (h : g ≤ g') : aux_sym_388 g' P := (aux_sym_3452 σ σ g g' P P).1 h a
theorem aux_sym_768 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := (aux_sym_3452 σ σ 0 0 0 0).2.2.1 i
theorem aux_sym_8407 : aux_sym_388 g (1 : MvPolynomial σ ℤ) := (aux_sym_3452 σ σ g g 0 0).2.2.2.1 1 Nat.one_le_two_pow
theorem aux_lem_4153 (a : aux_sym_388 g P) (b : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P + Q) := (aux_sym_3452 σ σ g g P Q).2.2.2.2.2.1 a b
theorem aux_sym_1517 (a : aux_sym_388 g P) (b : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) := (aux_sym_3452 σ σ g g' P Q).2.2.2.2.2.2.1 a b
theorem aux_lem_2960 (a : aux_sym_388 g P) (i : σ) : aux_sym_388 (2 * g) (pderiv i P) := (aux_sym_3452 σ σ g g P P).2.2.2.2.2.2.2.2.1 a i
theorem aux_lem_31030 (a : aux_sym_388 g P) (e : σ → τ) : aux_sym_388 g (rename e P) := (aux_sym_3452 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 a e
variable [Field L] [Field F] {w : τ → L} {x y : L} {c d : F} {z : AuxStruct13 L F}
theorem aux_lem_11531 (a : AuxNs6360 g w x) (h : g ≤ g') : AuxNs6360 g' w x := let ⟨p, q, a, b, e⟩ := a; ⟨p, q, aux_lem_8377 a h, aux_lem_8377 b h, e⟩
theorem aeval_lem_40 (a : aux_sym_388 g P) (e : σ → τ) : AuxNs6360 g w (aeval (w ∘ e) P) := ⟨_, 1, aux_lem_31030 a e, aux_sym_8407, by simp, by simp [aeval_rename]⟩
theorem aux_sym_1323 : AuxNs6360 g w 1 := ⟨1, 1, aux_sym_8407, aux_sym_8407, by simp, by simp⟩
theorem aux_sym_3692 : AuxNs6360 g w x → AuxNs6360 g' w y → AuxNs6360 (g + g') w (x * y) := fun ⟨_, _, a, b, n, e⟩ ⟨_, _, a', b', n', e'⟩ =>
  ⟨_, _, aux_sym_1517 a a', aux_sym_1517 b b', by rw [map_mul]; exact mul_ne_zero n n', by rw [map_mul, map_mul, mul_mul_mul_comm, e, e']⟩
theorem aux_sym_4614 (h : AuxNs6360 g w x) : AuxNs6360 g w x⁻¹ := by
  obtain rfl | n := eq_or_ne x 0
  · rwa [inv_zero]
  obtain ⟨p, q, a, b, m, e⟩ := h
  exact ⟨q, p, b, a, e ▸ mul_ne_zero m n, by rw [← e, mul_inv_cancel_right₀ n]⟩
theorem aux_lem_32247 : AuxNs6360 g w x → AuxNs6360 g w (-x) := fun ⟨p, q, a, b, n, e⟩ =>
  ⟨-p, q, (aux_sym_3452 τ τ g g p p).2.2.2.2.1 a, b, n, by rw [mul_neg, e, map_neg]⟩
theorem aux_lem_29324 : AuxNs6360 g w x → AuxNs6360 g' w y → AuxNs6360 (g + g' + 1) w (x + y) := fun ⟨_, _, a, b, n, e⟩ ⟨_, _, a', b', n', e'⟩ =>
  ⟨_, _, aux_lem_4153 (aux_sym_1517 a b') (aux_sym_1517 b a'), aux_lem_8377 (aux_sym_1517 b b') (Nat.le_succ _), by rw [map_mul]; exact mul_ne_zero n n', by
    rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring⟩
theorem prod_lem_3 {f : σ → L} (h : ∀ i, AuxNs6360 g w (f i)) (s : Finset σ) : AuxNs6360 (s.card * g) w (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact aux_sym_1323
  | cons i s n ih => rw [Finset.prod_cons, Finset.card_cons, add_one_mul, mul_comm (f i)]; exact aux_sym_3692 ih (h i)
theorem aux_lem_15354 (h : AuxNs6360 g w x) (n : ℕ) : AuxNs6360 (n * g) w (x ^ n) := by simpa using prod_lem_3 (fun _ => h) (Finset.range n)
theorem aux_sym_4824 {f : σ → L} (h : ∀ i, AuxNs6360 g w (f i)) (s : Finset σ) : AuxNs6360 (s.card * (g + 1)) w (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 1, (aux_sym_3452 τ τ _ 0 0 0).2.1, aux_sym_8407, by simp, by simp⟩
  | cons i s n ih => rw [Finset.sum_cons, Finset.card_cons, add_one_mul, add_comm (f i)]; exact aux_lem_29324 ih (h i)
theorem det_lem_58 [Fintype σ] [DecidableEq σ] {A : Matrix σ σ L} (h : ∀ i j, AuxNs6360 g w (A i j)) :
    AuxNs6360 ((card σ).factorial * (card σ * g + 1)) w A.det := by
  rw [Matrix.det_apply, ← Fintype.card_perm]
  refine aux_sym_4824 (fun s => ?_) _
  have := prod_lem_3 (fun i => h (s i) i) .univ
  rcases Int.units_eq_one_or s.sign with e | e <;> rw [e]
  exacts [by rwa [one_smul], by rw [Units.neg_smul, one_smul]; exact aux_lem_32247 this]
theorem aux_sym_1882 [Fintype σ] (h : mvpolyCardDef_10) : ({H : MvPolynomial σ ℤ | aux_sym_388 g H} ×ˢ {H : MvPolynomial σ ℤ | aux_sym_388 g H}).encard ≤
    (T 8 (g + card σ) * T 8 (g + card σ) : ℕ) := by
  rw [Set.encard_prod, Nat.cast_mul]; exact mul_le_mul' (h σ g) (h σ g)
theorem aux_sym_7222 {α : Type} {S : Set α} {n : ℕ} (h : S.encard ≤ n) : ∃ _ : Fintype S, card S ≤ n :=
  have := (Set.finite_of_encard_le_coe h).fintype
  ⟨this, by rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h⟩
def aux_sym_5458 (z : AuxStruct13 L F) (x : L) (c : F) : Prop := ∃ a : z.A, a.1 = x ∧ z.φ a = c
theorem aux_sym_251 (h : x ∈ z.A) : aux_sym_5458 z x (z.val x) := ⟨⟨x, h⟩, rfl, (aux_sym_10004.aux_sym_10866.aux_sym_12 z ⟨x, h⟩).symm⟩
namespace aux_sym_5458
theorem val : aux_sym_5458 z x c → z.val x = c := by rintro ⟨a, rfl, rfl⟩; exact aux_sym_10004.aux_sym_10866.aux_sym_12 z a
theorem aux_sym_256 : aux_sym_5458 z 0 c → c = 0 := fun ⟨_, e, f⟩ => f.symm.trans ((congrArg z.φ (Subtype.ext e)).trans (map_zero _))
theorem mul : aux_sym_5458 z x c → aux_sym_5458 z y d → aux_sym_5458 z (x * y) (c * d) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a * b, rfl, map_mul _ _ _⟩
theorem aux_sym_60 : aux_sym_5458 z x c → aux_sym_5458 z y d → aux_sym_5458 z (x - y) (c - d) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a - b, rfl, map_sub _ _ _⟩
theorem pow (n : ℕ) : aux_sym_5458 z x c → aux_sym_5458 z (x ^ n) (c ^ n) := by rintro ⟨a, rfl, rfl⟩; exact ⟨a ^ n, rfl, map_pow _ _ _⟩
theorem aux_decl_130 (h : aux_sym_5458 z x c) (n : x ≠ 0) (m : x⁻¹ ∈ z.A) : c ≠ 0 ∧ aux_sym_5458 z x⁻¹ c⁻¹ := by
  obtain ⟨a, rfl, rfl⟩ := h
  have := aux_sym_10004.aux_sym_10866.aux_sym_303 z a n m
  exact ⟨left_ne_zero_of_mul_eq_one this, ⟨_, m⟩, rfl, eq_inv_of_mul_eq_one_right this⟩
theorem ev {ξ : σ → L} {t : σ → F} (h : ∀ l, aux_sym_5458 z (ξ l) (t l)) (P : MvPolynomial σ ℤ) : aux_sym_5458 z (aeval ξ P) (aeval t P) := by
  choose a e f using h
  exact ⟨aeval a P, _root_.funext e ▸ aux_sym_10004.aux_sym_10866.aeval_eq_of_ring_hom_lem z.A.subtype a P, _root_.funext f ▸ aux_sym_10004.aux_sym_10866.aeval_eq_of_ring_hom_lem z.φ a P⟩
theorem det [Fintype σ] [DecidableEq σ] {A : Matrix σ σ L} {B : Matrix σ σ F} (h : ∀ i j, aux_sym_5458 z (A i j) (B i j)) : aux_sym_5458 z A.det B.det := by
  choose a e f using h
  exact ⟨(Matrix.of a).det, (z.A.subtype.map_det _).trans (congrArg _ (Matrix.ext e)), (z.φ.map_det _).trans (congrArg _ (Matrix.ext f))⟩
end aux_sym_5458
section
variable (f : AbsoluteValue F ℝ) {t : σ → F} {δ : ℝ}
theorem aux_eq_lem_8058 (c : ℤ) : f c = f c.natAbs := by
  rcases Int.natAbs_eq c with e | e <;> conv_lhs => rw [e]
  exacts [by rw [Int.cast_natCast], by rw [Int.cast_neg, f.map_neg, Int.cast_natCast]]
theorem aux_sym_176 (h : ∀ l, f (t l) < δ) (d : δ ≤ 1) {α : σ →₀ ℕ} (n : α ≠ 0) : f (∏ l ∈ α.support, t l ^ α l) < δ := by
  classical
  obtain ⟨l, m⟩ := Finsupp.support_nonempty_iff.2 n
  rw [← Finset.mul_prod_erase _ _ m, map_mul, map_pow]
  refine ((mul_le_of_le_one_right (by positivity) (Finset.prod_induction _ (fun x => f x ≤ 1) (fun a b p q => (f.map_mul a b).trans_le
    (mul_le_one₀ p (f.nonneg _) q)) (map_one f).le fun i _ => ?_)).trans
    (pow_le_of_le_one (f.nonneg _) ((h l).le.trans d) (Finsupp.mem_support_iff.1 m))).trans_lt (h l)
  rw [map_pow]; exact pow_le_one₀ (f.nonneg _) ((h i).le.trans d)
theorem aux_sym_2745 [DecidableEq σ] (e : aeval t P = 0) (n : P.coeff 0 ≠ 0) :
    f (P.coeff 0).natAbs = f (∑ α ∈ P.support.erase 0, P.coeff α * ∏ l ∈ α.support, t l ^ α l) := by
  rw [aeval_def, eval₂_eq, ← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at e
  rw [← aux_eq_lem_8058, ← f.map_neg]
  exact congrArg f (neg_eq_of_add_eq_zero_right (by simpa using e))
end
variable [NumberField F] {t : σ → F} (b : aux_sym_388 g P) (e : aeval t P = 0) (n : P.coeff 0 ≠ 0)
theorem aux_sym_8466 (v : InfinitePlace F) (n : ℕ) : v n = n := by rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
theorem finrank_log_le_lem_4 {N : ℕ} (h : (N : F) ≠ 0) : ∑ w ∈ (aux_ne_lem_176 h).toFinset, aux_decl_299 w ≤ finrank ℚ F * Real.log N := by
  have e := place_log_lem_5 h
  rw [finsum_eq_sum_of_support_subset (s := (aux_ne_lem_176 h).toFinset) _ fun w k => (Set.Finite.mem_toFinset _).2 fun e => k (by
    simp only [e, Real.log_one])] at e
  simp only [aux_sym_8466] at e
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at e
  rw [eq_neg_of_add_eq_zero_left e, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun w k => neg_le_neg (Real.log_le_log (FinitePlace.pos_iff.2 h) ?_)
  obtain ⟨m, rfl⟩ := ((prime_iff_of_place_lem_2 w).2 N).1 ((le_of_number_field_place_lem_7 w N).lt_of_ne ((Set.Finite.mem_toFinset _).1 k))
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg w _) (le_of_number_field_place_lem_7 w m)
include b e n
theorem aux_decl_198 (v : InfinitePlace F) : ∃ l, ((2 ^ g).factorial : ℝ)⁻¹ ≤ v.1 (t l) := by
  classical
  by_contra! h
  have aux_sym_3759 : (0 : ℝ) < (2 ^ g).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h1 := (aux_sym_2745 v.1 e n).trans_le ((v.1.sum_le _ _).trans (Finset.sum_le_sum fun α m => (v.1.map_mul _ _).trans_le (mul_le_mul
    ((aux_eq_lem_8058 v.1 _).trans (aux_sym_8466 v _)).le (aux_sym_176 v.1 h (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos _)))
    (Finset.ne_of_mem_erase m)).le (v.1.nonneg _) (Nat.cast_nonneg _))))
  have h2 := b.2.trans (Nat.self_le_factorial _)
  rw [← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at h2
  rw [show v.1 _ = _ from aux_sym_8466 v _, ← Finset.sum_mul, ← Nat.cast_sum, le_mul_inv_iff₀ aux_sym_3759, ← Nat.cast_mul, Nat.cast_le] at h1
  have := Int.natAbs_pos.2 n
  nlinarith
theorem aux_sym_10548 (v : FinitePlace F) : ∃ l, v ((2 ^ g).factorial : ℕ) ≤ v.1 (t l) := by
  classical
  by_contra! h
  obtain ⟨m, k⟩ := Nat.dvd_factorial (Int.natAbs_pos.2 n)
    ((Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 n)).trans b.2)
  refine ((aux_sym_2745 v.1 e n).trans_lt (Finset.sum_induction _ (fun x => v x < v ((2 ^ g).factorial : ℕ))
    (fun x y p q => (v.add_le x y).trans_lt (max_lt p q)) ((map_zero v).trans_lt (FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))))
    fun α u => (map_mul v _ _).trans_lt ((mul_le_of_le_one_left (apply_nonneg v _) ((aux_eq_lem_8058 v.1 _).trans_le (le_of_number_field_place_lem_7 v _))).trans_lt
      (aux_sym_176 v.1 h (le_of_number_field_place_lem_7 v _) (Finset.ne_of_mem_erase u))))).not_ge ?_
  rw [k, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg v _) (le_of_number_field_place_lem_7 v m)

omit b e n in
theorem aux_sym_9816 (al : auxDef_9491) (cd : mvpolyCardDef_10) (aux_sym_10622 : auxDef_4396) : auxDef_9009 := by
  intro L F τ κ ι ι' B κ' _ _ _ _ _ _ _ _ _ _ g r y w z a b g₀ j u C aux_sym_425 aux_sym_5923 aux_sym_3724 a0 aux_sym_6713 aux_sym_4055 aux_sym_9685 loc fs
  have s0 : r * g + g + (g + g) + g ≤ T 1 g := le_trans (by nlinarith) (aux_sym_10582 g)
  generalize hs : r * g + g + (g + g) = s at s0
  have aux_sym_7356 : g ≤ s := by omega
  have mem : ∀ {x}, AuxNs6360 s w x → x ∈ z.A := fun h => aux_sym_3724 _ (aux_lem_11531 h (aux_decl_548 ((Nat.le_add_right _ _).trans s0)))
  have inv := fun {x} (h : AuxNs6360 g w x) n => (aux_sym_251 (mem (aux_lem_11531 h aux_sym_7356))).aux_decl_130 n (mem (aux_sym_4614 (aux_lem_11531 h aux_sym_7356)))
  have q0 := aux_sym_4055 g₀ (.inl rfl)
  have aux_sym_1323 := fun i => aux_sym_4055 _ (.inr (.inl ⟨i, rfl⟩))
  have aux_sym_1492 := fun i => aux_sym_4055 _ (.inr (.inr ⟨i, rfl⟩))
  have key : ∀ (f : AbsoluteValue F ℝ) (δ : ℝ), 0 < δ → (∀ (σ : Type) (P : MvPolynomial σ ℤ) (t : σ → F), aux_sym_388 (T 33 g) P →
      aeval t P = 0 → P.coeff 0 ≠ 0 → ∃ l, δ ≤ f (t l)) → ∃ β, (∀ i, δ ≤ f (z.val (u β i)) ∧ δ ≤ (f (z.val (u β i)))⁻¹) ∧
      δ * ⨆ i, f (z.val g₀ * z.val (a i)) ≤ f (z.val (j β) ^ r) * ⨆ i, f (z.val (b i)) := fun f δ d0 h => by
    obtain ⟨_, c⟩ := aux_sym_7222 (S := {x | AuxNs6360 s w x ∧ f (z.val x) < δ}) (le_trans (Set.encard_le_encard (by
      rintro x ⟨⟨p, q, a, b, n, e⟩, -⟩
      exact ⟨(p, q), ⟨a, b⟩, (eq_div_of_mul_eq n ((mul_comm _ _).trans e)).symm⟩))
      ((Set.encard_image_le (fun p : _ × _ => aeval w p.1 / aeval w p.2) _).trans (aux_sym_1882 (g := s) cd)))
    have aux_sym_5336 : T 8 (s + card κ) ≤ T 10 g := aux_decl_268 (le_trans (by have := aux_sym_425.2.1; omega) s0)
    obtain ⟨O, o, k⟩ : ∃ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) ∧ ∀ x, AuxNs6360 s w x → 1 ≤ O.valuation x → δ ≤ f (z.val x) := by
      by_contra! n
      obtain ⟨R, r1, r2, aux_sym_1252⟩ := aux_sym_10622 L τ {x | AuxNs6360 s w x ∧ f (z.val x) < δ} (T 12 g) y (↑) ⟨aux_sym_425.1, aux_decl_769 2 10
        ((Le.aux_decl_256 (aux_sym_8093 10 (by have := aux_sym_425.2.1; omega))).add (((Le.aux_decl_256 aux_sym_5336).mul (Le.aux_decl_256 aux_sym_5336)).aux_sym_224 c)), fun l =>
        (al L τ κ s y w l ⟨aux_sym_425.1, aux_sym_425.2.1.trans aux_sym_7356, fun l => (aux_sym_425.2.2 l).imp fun _ h => ⟨h.1, aux_lem_8377 h.2.1 aux_sym_7356, h.2.2⟩⟩ l.2.1).imp fun _ h =>
          ⟨h.1, aux_lem_8377 h.2.1 (aux_decl_548 ((aux_le_lem_5015 le_rfl (Nat.le_add_right _ _)).trans aux_sym_5336)), h.2.2⟩⟩
        fun O o => let ⟨x, p, q, t⟩ := n O o; ⟨⟨x, p, t⟩, q⟩
      obtain ⟨l, m⟩ := h _ R (fun l => z.val l.1) (aux_lem_8377 r1 (aux_decl_268 le_rfl)) (aux_sym_5458.aux_sym_256 (z := z) (by
        rw [← r2]; exact aux_sym_5458.ev (fun l => aux_sym_251 (mem l.2.1)) R)) aux_sym_1252
      exact m.not_gt l.2.2
    obtain ⟨β, u1, aux_sym_8753⟩ := loc O o
    obtain ⟨-, aux_sym_7167, aux_sym_4350⟩ := aux_sym_9685 β
    have p : 0 ≤ f (z.val (j β) ^ r) * ⨆ i, f (z.val (b i)) := mul_nonneg (f.nonneg _) (Real.iSup_nonneg fun _ => f.nonneg _)
    refine ⟨β, fun i => ⟨k _ (aux_lem_11531 (aux_sym_4350 i).2 aux_sym_7356) (u1 i).ge, ?_⟩, (le_div_iff₀' d0).1 (Real.iSup_le (fun i => (le_div_iff₀' d0).2 ?_) (by positivity))⟩
    · rw [← map_inv₀, ← (inv (aux_sym_4350 i).2 (aux_sym_4350 i).1).2.val]
      exact k _ (aux_sym_4614 (aux_lem_11531 (aux_sym_4350 i).2 aux_sym_7356)) (by rw [map_inv₀, u1, inv_one])
    obtain e | e := eq_or_ne (a i) 0
    · rwa [e, (aux_sym_251 z.A.zero_mem).aux_sym_256, mul_zero, map_zero, mul_zero]
    have v0 : 0 < O.valuation (g₀ * a i) := (Valuation.pos_iff _).2 (mul_ne_zero aux_sym_6713 e)
    have aux_sym_10939 := ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)))).trans aux_sym_8753
    obtain ⟨l, -, m⟩ := Finset.exists_mem_eq_sup (.univ : Finset ι') (Finset.nonempty_iff_ne_empty.2 fun c => v0.not_ge (by
      rwa [aux_sym_9734, c, Finset.sup_empty, bot_eq_zero, mul_zero] at aux_sym_10939)) fun i => O.valuation (b i)
    have := k _ (hs ▸ aux_sym_3692 (aux_sym_3692 (aux_lem_15354 aux_sym_7167 r) (aux_sym_1492 l)) (aux_sym_3692 (aux_sym_4614 q0) (aux_sym_4614 (aux_sym_1323 i)))) (by
      rw [← mul_inv, map_mul, map_inv₀, le_mul_inv_iff₀ v0, one_mul, map_mul _ (_ ^ r), map_pow, ← m]; exact aux_sym_10939)
    rw [((((aux_sym_251 (mem (aux_lem_11531 aux_sym_7167 aux_sym_7356))).pow r).mul (aux_sym_251 (mem (aux_lem_11531 (aux_sym_1492 l) aux_sym_7356)))).mul ((inv q0 aux_sym_6713).2.mul (inv (aux_sym_1323 i) e).2)).val, ← mul_inv,
      map_mul, map_inv₀, le_mul_inv_iff₀ (f.pos (mul_ne_zero (inv q0 aux_sym_6713).1 (inv (aux_sym_1323 i) e).1)), map_mul f (_ ^ r)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (le_ciSup (f := fun i => f (z.val (b i))) (Finite.bddAbove_range _) l) (f.nonneg _))
  obtain ⟨N, hN⟩ : ∃ N, N = (2 ^ T 33 g).factorial := ⟨_, rfl⟩
  have aux_sym_3759 : 0 < N := hN ▸ Nat.factorial_pos _
  have aux_sym_10678 : (0 : ℝ) < N := Nat.cast_pos.2 aux_sym_3759
  have N2 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  have hi := fun v : InfinitePlace F => key v.1 _ (inv_pos.2 aux_sym_10678) fun _ _ _ p q s => hN ▸ aux_decl_198 p q s v
  have hf := fun v : FinitePlace F => key v.1 _ (FinitePlace.pos_iff.2 N2) fun _ _ _ p q s => hN ▸ aux_sym_10548 p q s v
  have h0 := fun β => And.intro (inv (aux_sym_9685 β).2.1 (aux_sym_9685 β).1).1 fun i => (inv ((aux_sym_9685 β).2.2 i).2 ((aux_sym_9685 β).2.2 i).1).1
  have a1 : (fun i => z.val g₀ * z.val (a i)) ≠ 0 := let ⟨i, e⟩ := Function.ne_iff.1 a0
    Function.ne_iff.2 ⟨i, mul_ne_zero (inv q0 aux_sym_6713).1 (inv (aux_sym_1323 i) e).1⟩
  have m := finrank_log_le_of_number_field_lem_26 a1 (b := fun i => z.val (b i)) (fun e => by
      obtain ⟨v⟩ : Nonempty (InfinitePlace F) := inferInstance
      obtain ⟨β, -, h⟩ := hi v
      simp only [show ∀ i, z.val (b i) = 0 from congrFun e, map_zero, Real.iSup_const_zero, mul_zero] at h
      exact (mul_pos (inv_pos.2 aux_sym_10678) (i_sup_lt_lem_3 v.1 (fun _ => v.1.pos) a1)).not_ge h) _ _ h0 C
    (fun α β => by simpa using finrank_alg_hom_le_of_log_lem (F' := F) _ _ h0 C fs α β) r 0 N aux_sym_3759 (fun v => (hi v).imp fun _ h => (inv_mul_le_iff₀ aux_sym_10678).1 h.2)
    (fun v => (hf v).imp fun _ h => h.2) ∅ (aux_ne_lem_176 N2).toFinset (fun _ h => absurd h (Finset.notMem_empty _)) fun v h => by
      obtain ⟨β, p, q⟩ := hf v
      rw [show v N = 1 from by_contra fun z => h ((Set.Finite.mem_toFinset _).2 z)] at p q
      exact ⟨β, fun i => le_antisymm ((one_le_inv₀ (one_pos.trans_le (p i).1)).1 (p i).2) (p i).1, (one_mul _).ge.trans q⟩
  rw [show logHeight (fun i => z.val g₀ * z.val (a i)) = _ from logHeight_smul_eq_logHeight (fun i => z.val (a i)) (inv q0 aux_sym_6713).1] at m
  have l1 : (((2 + r) * N : ℕ) : ℝ) ≤ (T 50 g : ℕ) := Nat.cast_le.2 (hN ▸ aux_decl_769 5 33
    (((Le.aux_sym_373 (j := 3)).add (Le.aux_decl_256 (aux_sym_8093 33 aux_sym_5923))).mul (((Le.aux_sym_373 (j := 0)).pow (Le.aux_decl_256 le_rfl)).aux_lem_357)))
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at l1
  have aux_sym_1247 := mul_le_mul_of_nonneg_left (finrank_log_le_lem_4 N2) (Nat.cast_nonneg r)
  have aux_sym_2187 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Real.log_le_self aux_sym_10678.le) (add_nonneg zero_le_two (Nat.cast_nonneg r))).trans
    l1) (Nat.cast_nonneg (finrank ℚ F))
  simp only [Nat.cast_zero, zero_mul, add_zero] at m
  linarith

end
end AuxNs3482.B.AuxNs3591
