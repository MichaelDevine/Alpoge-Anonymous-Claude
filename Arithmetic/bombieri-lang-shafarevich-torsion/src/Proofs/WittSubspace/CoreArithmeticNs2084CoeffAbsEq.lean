import Proofs.ArtinGalois.BMvpolyPolyStruct108
import Proofs.MatrixLinear.ArtinGaloisNs3144MvpolyPolySupp
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1172.B.CoreArithmeticNs2084
open MvPolynomial Module ArtinGaloisNs3042 PolynomialRingsNs Arithmetic2.V.EffectiveForm Height NumberField
open Arithmetic2.V (CoreArithmeticNs62)
open Fintype (card)
noncomputable section

variable {σ τ L F : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem coeff_abs_eq_zero_lem {j k n x y : ℕ} (h : y ≤ T k x) (e : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := core_arithmetic_le_lem_1264 (core_arithmetic_le_lem_6424 h) e le_rfl
theorem card_abs_le_lem_130 (g : ℕ) : (g + 65536) * (g + 65536) ≤ T 1 g := sqrt_norm_sum_le_lem (core_arithmetic_le_lem_6122 0 g)
attribute [local irreducible] T
theorem mvpoly_poly_eq_lem_672 (a : Bounded2 g P) (h : g ≤ g') : Bounded2 g' P := (matrixLinearDef_486 σ σ g g' P P).1 h a
theorem mvpoly_poly_eq_lem_126 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (matrixLinearDef_486 σ σ 0 0 0 0).2.2.1 i
theorem mvpoly_poly_eq_lem_1986 : Bounded2 g (1 : MvPolynomial σ ℤ) := (matrixLinearDef_486 σ σ g g 0 0).2.2.2.1 1 Nat.one_le_two_pow
theorem witt_subspace_eq_lem_398 (a : Bounded2 g P) (b : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) := (matrixLinearDef_486 σ σ g g P Q).2.2.2.2.2.1 a b
theorem deriv_eq_lem_116 (a : Bounded2 g P) (b : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := (matrixLinearDef_486 σ σ g g' P Q).2.2.2.2.2.2.1 a b
theorem deriv_eq_lem_76 (a : Bounded2 g P) (i : σ) : Bounded2 (2 * g) (pderiv i P) := (matrixLinearDef_486 σ σ g g P P).2.2.2.2.2.2.2.2.1 a i
theorem witt_subspace_le_lem_1258 (a : Bounded2 g P) (e : σ → τ) : Bounded2 g (rename e P) := (matrixLinearDef_486 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 a e
variable [Field L] [Field F] {w : τ → L} {x y : L} {c d : F} {z : CoreArithmeticNs62 L F}
theorem witt_subspace_eq_lem_1194 (a : QuotOfSize g w x) (h : g ≤ g') : QuotOfSize g' w x := let ⟨p, q, a, b, e⟩ := a; ⟨p, q, mvpoly_poly_eq_lem_672 a h, mvpoly_poly_eq_lem_672 b h, e⟩
theorem witt_subspace_eq_lem_1884 (a : Bounded2 g P) (e : σ → τ) : QuotOfSize g w (aeval (w ∘ e) P) := ⟨_, 1, witt_subspace_le_lem_1258 a e, mvpoly_poly_eq_lem_1986, by simp, by simp [aeval_rename]⟩
theorem witt_subspace_eq_lem_336 : QuotOfSize g w 1 := ⟨1, 1, mvpoly_poly_eq_lem_1986, mvpoly_poly_eq_lem_1986, by simp, by simp⟩
theorem witt_subspace_eq_lem_1118 : QuotOfSize g w x → QuotOfSize g' w y → QuotOfSize (g + g') w (x * y) := fun ⟨_, _, a, b, n, e⟩ ⟨_, _, a', b', n', e'⟩ =>
  ⟨_, _, deriv_eq_lem_116 a a', deriv_eq_lem_116 b b', by rw [map_mul]; exact mul_ne_zero n n', by rw [map_mul, map_mul, mul_mul_mul_comm, e, e']⟩
theorem abs_eq_lem_636 (h : QuotOfSize g w x) : QuotOfSize g w x⁻¹ := by
  obtain rfl | n := eq_or_ne x 0
  · rwa [inv_zero]
  obtain ⟨p, q, a, b, m, e⟩ := h
  exact ⟨q, p, b, a, e ▸ mul_ne_zero m n, by rw [← e, mul_inv_cancel_right₀ n]⟩
theorem witt_subspace_eq_lem_3452 : QuotOfSize g w x → QuotOfSize g w (-x) := fun ⟨p, q, a, b, n, e⟩ =>
  ⟨-p, q, (matrixLinearDef_486 τ τ g g p p).2.2.2.2.1 a, b, n, by rw [mul_neg, e, map_neg]⟩
theorem card_prod_mem_lem_50 : QuotOfSize g w x → QuotOfSize g' w y → QuotOfSize (g + g' + 1) w (x + y) := fun ⟨_, _, a, b, n, e⟩ ⟨_, _, a', b', n', e'⟩ =>
  ⟨_, _, witt_subspace_eq_lem_398 (deriv_eq_lem_116 a b') (deriv_eq_lem_116 b a'), mvpoly_poly_eq_lem_672 (deriv_eq_lem_116 b b') (Nat.le_succ _), by rw [map_mul]; exact mul_ne_zero n n', by
    rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring⟩
theorem card_abs_prod_mem_lem {f : σ → L} (h : ∀ i, QuotOfSize g w (f i)) (s : Finset σ) : QuotOfSize (s.card * g) w (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact witt_subspace_eq_lem_336
  | cons i s n ih => rw [Finset.prod_cons, Finset.card_cons, add_one_mul, mul_comm (f i)]; exact witt_subspace_eq_lem_1118 ih (h i)
theorem card_sum_mem_lem_40 (h : QuotOfSize g w x) (n : ℕ) : QuotOfSize (n * g) w (x ^ n) := by simpa using card_abs_prod_mem_lem (fun _ => h) (Finset.range n)
theorem matrix_det_card_mem_lem_4 {f : σ → L} (h : ∀ i, QuotOfSize g w (f i)) (s : Finset σ) : QuotOfSize (s.card * (g + 1)) w (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 1, (matrixLinearDef_486 τ τ _ 0 0 0).2.1, mvpoly_poly_eq_lem_1986, by simp, by simp⟩
  | cons i s n ih => rw [Finset.sum_cons, Finset.card_cons, add_one_mul, add_comm (f i)]; exact card_prod_mem_lem_50 ih (h i)
theorem det_prop_of_matrix_lem_56 [Fintype σ] [DecidableEq σ] {A : Matrix σ σ L} (h : ∀ i j, QuotOfSize g w (A i j)) :
    QuotOfSize ((card σ).factorial * (card σ * g + 1)) w A.det := by
  rw [Matrix.det_apply, ← Fintype.card_perm]
  refine matrix_det_card_mem_lem_4 (fun s => ?_) _
  have := card_abs_prod_mem_lem (fun i => h (s i) i) .univ
  rcases Int.units_eq_one_or s.sign with e | e <;> rw [e]
  exacts [by rwa [one_smul], by rw [Units.neg_smul, one_smul]; exact witt_subspace_eq_lem_3452 this]
theorem absDef_100 [Fintype σ] (h : MvpolyPolyNcardStruct2) : ({H : MvPolynomial σ ℤ | Bounded2 g H} ×ˢ {H : MvPolynomial σ ℤ | Bounded2 g H}).encard ≤
    (T 8 (g + card σ) * T 8 (g + card σ) : ℕ) := by
  rw [Set.encard_prod, Nat.cast_mul]; exact mul_le_mul' (h σ g) (h σ g)
theorem witt_subspace_le_of_ncard_lem_2 {α : Type} {S : Set α} {n : ℕ} (h : S.encard ≤ n) : ∃ _ : Fintype S, card S ≤ n :=
  have := (Set.finite_of_encard_le_coe h).fintype
  ⟨this, by rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h⟩
def IsMultiplicativeSpectrumPoint (z : CoreArithmeticNs62 L F) (x : L) (c : F) : Prop := ∃ a : z.A, a.1 = x ∧ z.φ a = c
theorem coreArithmeticDef_62 (h : x ∈ z.A) : IsMultiplicativeSpectrumPoint z x (z.val x) := ⟨⟨x, h⟩, rfl, (ArtinGaloisNs2890.ArtinGaloisNs3144.matrix_linear_eq_lem_10 z ⟨x, h⟩).symm⟩
namespace IsMultiplicativeSpectrumPoint
theorem val : IsMultiplicativeSpectrumPoint z x c → z.val x = c := by rintro ⟨a, rfl, rfl⟩; exact ArtinGaloisNs2890.ArtinGaloisNs3144.matrix_linear_eq_lem_10 z a
theorem mvpoly_poly_eq_lem_20 : IsMultiplicativeSpectrumPoint z 0 c → c = 0 := fun ⟨_, e, f⟩ => f.symm.trans ((congrArg z.φ (Subtype.ext e)).trans (map_zero _))
theorem mul : IsMultiplicativeSpectrumPoint z x c → IsMultiplicativeSpectrumPoint z y d → IsMultiplicativeSpectrumPoint z (x * y) (c * d) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a * b, rfl, map_mul _ _ _⟩
theorem core_arithmetic_prop_lem_12 : IsMultiplicativeSpectrumPoint z x c → IsMultiplicativeSpectrumPoint z y d → IsMultiplicativeSpectrumPoint z (x - y) (c - d) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a - b, rfl, map_sub _ _ _⟩
theorem pow (n : ℕ) : IsMultiplicativeSpectrumPoint z x c → IsMultiplicativeSpectrumPoint z (x ^ n) (c ^ n) := by rintro ⟨a, rfl, rfl⟩; exact ⟨a ^ n, rfl, map_pow _ _ _⟩
theorem core_arithmetic_eq_lem_90 (h : IsMultiplicativeSpectrumPoint z x c) (n : x ≠ 0) (m : x⁻¹ ∈ z.A) : c ≠ 0 ∧ IsMultiplicativeSpectrumPoint z x⁻¹ c⁻¹ := by
  obtain ⟨a, rfl, rfl⟩ := h
  have := ArtinGaloisNs2890.ArtinGaloisNs3144.tensor_liouville_prop_lem_2 z a n m
  exact ⟨left_ne_zero_of_mul_eq_one this, ⟨_, m⟩, rfl, eq_inv_of_mul_eq_one_right this⟩
theorem ev {ξ : σ → L} {t : σ → F} (h : ∀ l, IsMultiplicativeSpectrumPoint z (ξ l) (t l)) (P : MvPolynomial σ ℤ) : IsMultiplicativeSpectrumPoint z (aeval ξ P) (aeval t P) := by
  choose a e f using h
  exact ⟨aeval a P, _root_.funext e ▸ ArtinGaloisNs2890.ArtinGaloisNs3144.witt_subspace_eq_of_mvpoly_poly_lem_66 z.A.subtype a P, _root_.funext f ▸ ArtinGaloisNs2890.ArtinGaloisNs3144.witt_subspace_eq_of_mvpoly_poly_lem_66 z.φ a P⟩
theorem det [Fintype σ] [DecidableEq σ] {A : Matrix σ σ L} {B : Matrix σ σ F} (h : ∀ i j, IsMultiplicativeSpectrumPoint z (A i j) (B i j)) : IsMultiplicativeSpectrumPoint z A.det B.det := by
  choose a e f using h
  exact ⟨(Matrix.of a).det, (z.A.subtype.map_det _).trans (congrArg _ (Matrix.ext e)), (z.φ.map_det _).trans (congrArg _ (Matrix.ext f))⟩
end IsMultiplicativeSpectrumPoint
section
variable (f : AbsoluteValue F ℝ) {t : σ → F} {δ : ℝ}
theorem supp_abs_prod_ne_zero_lem (c : ℤ) : f c = f c.natAbs := by
  rcases Int.natAbs_eq c with e | e <;> conv_lhs => rw [e]
  exacts [by rw [Int.cast_natCast], by rw [Int.cast_neg, f.map_neg, Int.cast_natCast]]
theorem prod_eq_lem_2 (h : ∀ l, f (t l) < δ) (d : δ ≤ 1) {α : σ →₀ ℕ} (n : α ≠ 0) : f (∏ l ∈ α.support, t l ^ α l) < δ := by
  classical
  obtain ⟨l, m⟩ := Finsupp.support_nonempty_iff.2 n
  rw [← Finset.mul_prod_erase _ _ m, map_mul, map_pow]
  refine ((mul_le_of_le_one_right (by positivity) (Finset.prod_induction _ (fun x => f x ≤ 1) (fun a b p q => (f.map_mul a b).trans_le
    (mul_le_one₀ p (f.nonneg _) q)) (map_one f).le fun i _ => ?_)).trans
    (pow_le_of_le_one (f.nonneg _) ((h l).le.trans d) (Finsupp.mem_support_iff.1 m))).trans_lt (h l)
  rw [map_pow]; exact pow_le_one₀ (f.nonneg _) ((h i).le.trans d)
theorem IsAbelianHeightsLePred24 [DecidableEq σ] (e : aeval t P = 0) (n : P.coeff 0 ≠ 0) :
    f (P.coeff 0).natAbs = f (∑ α ∈ P.support.erase 0, P.coeff α * ∏ l ∈ α.support, t l ^ α l) := by
  rw [aeval_def, eval₂_eq, ← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at e
  rw [← supp_abs_prod_ne_zero_lem, ← f.map_neg]
  exact congrArg f (neg_eq_of_add_eq_zero_right (by simpa using e))
end
variable [NumberField F] {t : σ → F} (b : Bounded2 g P) (e : aeval t P = 0) (n : P.coeff 0 ≠ 0)
theorem finrank_log_ne_zero_of_inf_place_lem (v : InfinitePlace F) (n : ℕ) : v n = n := by rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
theorem finrank_log_sum_le_lem {N : ℕ} (h : (N : F) ≠ 0) : ∑ w ∈ (fin_place_log_height_abs_exists_lem h).toFinset, convexMeasureDef_42 w ≤ finrank ℚ F * Real.log N := by
  have e := fin_place_log_eq_zero_of_inf_place_lem h
  rw [finsum_eq_sum_of_support_subset (s := (fin_place_log_height_abs_exists_lem h).toFinset) _ fun w k => (Set.Finite.mem_toFinset _).2 fun e => k (by
    simp only [e, Real.log_one])] at e
  simp only [finrank_log_ne_zero_of_inf_place_lem] at e
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at e
  rw [eq_neg_of_add_eq_zero_left e, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun w k => neg_le_neg (Real.log_le_log (FinitePlace.pos_iff.2 h) ?_)
  obtain ⟨m, rfl⟩ := ((witt_subspace_iff_of_fin_place_prime_lem_2 w).2 N).1 ((fin_place_abs_eventually_lem w N).lt_of_ne ((Set.Finite.mem_toFinset _).1 k))
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg w _) (fin_place_abs_eventually_lem w m)
include b e n
theorem artin_galois_le_lem_16 (v : InfinitePlace F) : ∃ l, ((2 ^ g).factorial : ℝ)⁻¹ ≤ v.1 (t l) := by
  classical
  by_contra! h
  have MatrixLinearNs996 : (0 : ℝ) < (2 ^ g).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h1 := (IsAbelianHeightsLePred24 v.1 e n).trans_le ((v.1.sum_le _ _).trans (Finset.sum_le_sum fun α m => (v.1.map_mul _ _).trans_le (mul_le_mul
    ((supp_abs_prod_ne_zero_lem v.1 _).trans (finrank_log_ne_zero_of_inf_place_lem v _)).le (prod_eq_lem_2 v.1 h (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos _)))
    (Finset.ne_of_mem_erase m)).le (v.1.nonneg _) (Nat.cast_nonneg _))))
  have h2 := b.2.trans (Nat.self_le_factorial _)
  rw [← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at h2
  rw [show v.1 _ = _ from finrank_log_ne_zero_of_inf_place_lem v _, ← Finset.sum_mul, ← Nat.cast_sum, le_mul_inv_iff₀ MatrixLinearNs996, ← Nat.cast_mul, Nat.cast_le] at h1
  have := Int.natAbs_pos.2 n
  nlinarith
theorem witt_subspace_exists_of_fin_place_lem_12 (v : FinitePlace F) : ∃ l, v ((2 ^ g).factorial : ℕ) ≤ v.1 (t l) := by
  classical
  by_contra! h
  obtain ⟨m, k⟩ := Nat.dvd_factorial (Int.natAbs_pos.2 n)
    ((Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 n)).trans b.2)
  refine ((IsAbelianHeightsLePred24 v.1 e n).trans_lt (Finset.sum_induction _ (fun x => v x < v ((2 ^ g).factorial : ℕ))
    (fun x y p q => (v.add_le x y).trans_lt (max_lt p q)) ((map_zero v).trans_lt (FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))))
    fun α u => (map_mul v _ _).trans_lt ((mul_le_of_le_one_left (apply_nonneg v _) ((supp_abs_prod_ne_zero_lem v.1 _).trans_le (fin_place_abs_eventually_lem v _))).trans_lt
      (prod_eq_lem_2 v.1 h (fin_place_abs_eventually_lem v _) (Finset.ne_of_mem_erase u))))).not_ge ?_
  rw [k, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg v _) (fin_place_abs_eventually_lem v m)

omit b e n in
theorem witt_subspace_le_lem_1198 (al : ArtinGaloisStruct436) (cd : MvpolyPolyNcardStruct2) (matrixDef_896 : MvpolyPolyCoeffStruct26) : IsArtinGaloisNeZeroPred30 := by
  intro L F τ κ ι ι' B κ' _ _ _ _ _ _ _ _ _ _ g r y w z a b g₀ j u C lin_indep_exists_lem polynomial_rings_eq_lem_3886 polynomial_rings_prop_lem_664 a0 matrixLinearDef_936 matrix_linear_prop_lem_860 matrix_linear_exists_lem_1350 loc fs
  have s0 : r * g + g + (g + g) + g ≤ T 1 g := le_trans (by nlinarith) (card_abs_le_lem_130 g)
  generalize hs : r * g + g + (g + g) = s at s0
  have subsetLogPrice : g ≤ s := by omega
  have mem : ∀ {x}, QuotOfSize s w x → x ∈ z.A := fun h => polynomial_rings_prop_lem_664 _ (witt_subspace_eq_lem_1194 h (core_arithmetic_le_lem_1264 ((Nat.le_add_right _ _).trans s0)))
  have inv := fun {x} (h : QuotOfSize g w x) n => (coreArithmeticDef_62 (mem (witt_subspace_eq_lem_1194 h subsetLogPrice))).core_arithmetic_eq_lem_90 n (mem (abs_eq_lem_636 (witt_subspace_eq_lem_1194 h subsetLogPrice)))
  have q0 := matrix_linear_prop_lem_860 g₀ (.inl rfl)
  have witt_subspace_eq_lem_336 := fun i => matrix_linear_prop_lem_860 _ (.inr (.inl ⟨i, rfl⟩))
  have core_arithmetic_exists_lem_182 := fun i => matrix_linear_prop_lem_860 _ (.inr (.inr ⟨i, rfl⟩))
  have key : ∀ (f : AbsoluteValue F ℝ) (δ : ℝ), 0 < δ → (∀ (σ : Type) (P : MvPolynomial σ ℤ) (t : σ → F), Bounded2 (T 33 g) P →
      aeval t P = 0 → P.coeff 0 ≠ 0 → ∃ l, δ ≤ f (t l)) → ∃ β, (∀ i, δ ≤ f (z.val (u β i)) ∧ δ ≤ (f (z.val (u β i)))⁻¹) ∧
      δ * ⨆ i, f (z.val g₀ * z.val (a i)) ≤ f (z.val (j β) ^ r) * ⨆ i, f (z.val (b i)) := fun f δ d0 h => by
    obtain ⟨_, c⟩ := witt_subspace_le_of_ncard_lem_2 (S := {x | QuotOfSize s w x ∧ f (z.val x) < δ}) (le_trans (Set.encard_le_encard (by
      rintro x ⟨⟨p, q, a, b, n, e⟩, -⟩
      exact ⟨(p, q), ⟨a, b⟩, (eq_div_of_mul_eq n ((mul_comm _ _).trans e)).symm⟩))
      ((Set.encard_image_le (fun p : _ × _ => aeval w p.1 / aeval w p.2) _).trans (absDef_100 (g := s) cd)))
    have linear_recurrence_eq_lem_486 : T 8 (s + card κ) ≤ T 10 g := coeff_abs_eq_zero_lem (le_trans (by have := lin_indep_exists_lem.2.1; omega) s0)
    obtain ⟨O, o, k⟩ : ∃ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) ∧ ∀ x, QuotOfSize s w x → 1 ≤ O.valuation x → δ ≤ f (z.val x) := by
      by_contra! n
      obtain ⟨R, r1, r2, matrix_linear_le_lem_238⟩ := matrixDef_896 L τ {x | QuotOfSize s w x ∧ f (z.val x) < δ} (T 12 g) y (↑) ⟨lin_indep_exists_lem.1, tensorLiouvilleDef_134 2 10
        ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 10 (by have := lin_indep_exists_lem.2.1; omega))).add (((Le.coreArithmeticDef_56 linear_recurrence_eq_lem_486).mul (Le.coreArithmeticDef_56 linear_recurrence_eq_lem_486)).core_arithmetic_le_lem_78 c)), fun l =>
        (al L τ κ s y w l ⟨lin_indep_exists_lem.1, lin_indep_exists_lem.2.1.trans subsetLogPrice, fun l => (lin_indep_exists_lem.2.2 l).imp fun _ h => ⟨h.1, mvpoly_poly_eq_lem_672 h.2.1 subsetLogPrice, h.2.2⟩⟩ l.2.1).imp fun _ h =>
          ⟨h.1, mvpoly_poly_eq_lem_672 h.2.1 (core_arithmetic_le_lem_1264 ((core_arithmetic_le_lem_3260 le_rfl (Nat.le_add_right _ _)).trans linear_recurrence_eq_lem_486)), h.2.2⟩⟩
        fun O o => let ⟨x, p, q, t⟩ := n O o; ⟨⟨x, p, t⟩, q⟩
      obtain ⟨l, m⟩ := h _ R (fun l => z.val l.1) (mvpoly_poly_eq_lem_672 r1 (coeff_abs_eq_zero_lem le_rfl)) (IsMultiplicativeSpectrumPoint.mvpoly_poly_eq_lem_20 (z := z) (by
        rw [← r2]; exact IsMultiplicativeSpectrumPoint.ev (fun l => coreArithmeticDef_62 (mem l.2.1)) R)) matrix_linear_le_lem_238
      exact m.not_gt l.2.2
    obtain ⟨β, u1, core_arithmetic_eq_lem_20322⟩ := loc O o
    obtain ⟨-, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := matrix_linear_exists_lem_1350 β
    have p : 0 ≤ f (z.val (j β) ^ r) * ⨆ i, f (z.val (b i)) := mul_nonneg (f.nonneg _) (Real.iSup_nonneg fun _ => f.nonneg _)
    refine ⟨β, fun i => ⟨k _ (witt_subspace_eq_lem_1194 (core_arithmetic_eq_lem_9840 i).2 subsetLogPrice) (u1 i).ge, ?_⟩, (le_div_iff₀' d0).1 (Real.iSup_le (fun i => (le_div_iff₀' d0).2 ?_) (by positivity))⟩
    · rw [← map_inv₀, ← (inv (core_arithmetic_eq_lem_9840 i).2 (core_arithmetic_eq_lem_9840 i).1).2.val]
      exact k _ (abs_eq_lem_636 (witt_subspace_eq_lem_1194 (core_arithmetic_eq_lem_9840 i).2 subsetLogPrice)) (by rw [map_inv₀, u1, inv_one])
    obtain e | e := eq_or_ne (a i) 0
    · rwa [e, (coreArithmeticDef_62 z.A.zero_mem).mvpoly_poly_eq_lem_20, mul_zero, map_zero, mul_zero]
    have v0 : 0 < O.valuation (g₀ * a i) := (Valuation.pos_iff _).2 (mul_ne_zero matrixLinearDef_936 e)
    have wittMvpolyPolyDef_84 := ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)))).trans core_arithmetic_eq_lem_20322
    obtain ⟨l, -, m⟩ := Finset.exists_mem_eq_sup (.univ : Finset ι') (Finset.nonempty_iff_ne_empty.2 fun c => v0.not_ge (by
      rwa [valDef_34, c, Finset.sup_empty, bot_eq_zero, mul_zero] at wittMvpolyPolyDef_84)) fun i => O.valuation (b i)
    have := k _ (hs ▸ witt_subspace_eq_lem_1118 (witt_subspace_eq_lem_1118 (card_sum_mem_lem_40 mvpolyPolyDef_950 r) (core_arithmetic_exists_lem_182 l)) (witt_subspace_eq_lem_1118 (abs_eq_lem_636 q0) (abs_eq_lem_636 (witt_subspace_eq_lem_336 i)))) (by
      rw [← mul_inv, map_mul, map_inv₀, le_mul_inv_iff₀ v0, one_mul, map_mul _ (_ ^ r), map_pow, ← m]; exact wittMvpolyPolyDef_84)
    rw [((((coreArithmeticDef_62 (mem (witt_subspace_eq_lem_1194 mvpolyPolyDef_950 subsetLogPrice))).pow r).mul (coreArithmeticDef_62 (mem (witt_subspace_eq_lem_1194 (core_arithmetic_exists_lem_182 l) subsetLogPrice)))).mul ((inv q0 matrixLinearDef_936).2.mul (inv (witt_subspace_eq_lem_336 i) e).2)).val, ← mul_inv,
      map_mul, map_inv₀, le_mul_inv_iff₀ (f.pos (mul_ne_zero (inv q0 matrixLinearDef_936).1 (inv (witt_subspace_eq_lem_336 i) e).1)), map_mul f (_ ^ r)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (le_ciSup (f := fun i => f (z.val (b i))) (Finite.bddAbove_range _) l) (f.nonneg _))
  obtain ⟨N, hN⟩ : ∃ N, N = (2 ^ T 33 g).factorial := ⟨_, rfl⟩
  have MatrixLinearNs996 : 0 < N := hN ▸ Nat.factorial_pos _
  have WittSubspaceWeightNs10 : (0 : ℝ) < N := Nat.cast_pos.2 MatrixLinearNs996
  have N2 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  have hi := fun v : InfinitePlace F => key v.1 _ (inv_pos.2 WittSubspaceWeightNs10) fun _ _ _ p q s => hN ▸ artin_galois_le_lem_16 p q s v
  have hf := fun v : FinitePlace F => key v.1 _ (FinitePlace.pos_iff.2 N2) fun _ _ _ p q s => hN ▸ witt_subspace_exists_of_fin_place_lem_12 p q s v
  have h0 := fun β => And.intro (inv (matrix_linear_exists_lem_1350 β).2.1 (matrix_linear_exists_lem_1350 β).1).1 fun i => (inv ((matrix_linear_exists_lem_1350 β).2.2 i).2 ((matrix_linear_exists_lem_1350 β).2.2 i).1).1
  have a1 : (fun i => z.val g₀ * z.val (a i)) ≠ 0 := let ⟨i, e⟩ := Function.ne_iff.1 a0
    Function.ne_iff.2 ⟨i, mul_ne_zero (inv q0 matrixLinearDef_936).1 (inv (witt_subspace_eq_lem_336 i) e).1⟩
  have m := witt_subspace_prop_of_inf_place_fin_place_lem_18 a1 (b := fun i => z.val (b i)) (fun e => by
      obtain ⟨v⟩ : Nonempty (InfinitePlace F) := inferInstance
      obtain ⟨β, -, h⟩ := hi v
      simp only [show ∀ i, z.val (b i) = 0 from congrFun e, map_zero, Real.iSup_const_zero, mul_zero] at h
      exact (mul_pos (inv_pos.2 WittSubspaceWeightNs10) (witt_subspace_lt_lem_76 v.1 (fun _ => v.1.pos) a1)).not_ge h) _ _ h0 C
    (fun α β => by simpa using finrank_le_of_log_lem (F' := F) _ _ h0 C fs α β) r 0 N MatrixLinearNs996 (fun v => (hi v).imp fun _ h => (inv_mul_le_iff₀ WittSubspaceWeightNs10).1 h.2)
    (fun v => (hf v).imp fun _ h => h.2) ∅ (fin_place_log_height_abs_exists_lem N2).toFinset (fun _ h => absurd h (Finset.notMem_empty _)) fun v h => by
      obtain ⟨β, p, q⟩ := hf v
      rw [show v N = 1 from by_contra fun z => h ((Set.Finite.mem_toFinset _).2 z)] at p q
      exact ⟨β, fun i => le_antisymm ((one_le_inv₀ (one_pos.trans_le (p i).1)).1 (p i).2) (p i).1, (one_mul _).ge.trans q⟩
  rw [show logHeight (fun i => z.val g₀ * z.val (a i)) = _ from logHeight_smul_eq_logHeight (fun i => z.val (a i)) (inv q0 matrixLinearDef_936).1] at m
  have l1 : (((2 + r) * N : ℕ) : ℝ) ≤ (T 50 g : ℕ) := Nat.cast_le.2 (hN ▸ tensorLiouvilleDef_134 5 33
    (((Le.abelian_heights_le_lem_14 (j := 3)).add (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 33 polynomial_rings_eq_lem_3886))).mul (((Le.abelian_heights_le_lem_14 (j := 0)).pow (Le.coreArithmeticDef_56 le_rfl)).core_arithmetic_eq_lem_178)))
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at l1
  have sqrtNormIntegralDef := mul_le_mul_of_nonneg_left (finrank_log_sum_le_lem N2) (Nat.cast_nonneg r)
  have core_arithmetic_le_lem_1308 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Real.log_le_self WittSubspaceWeightNs10.le) (add_nonneg zero_le_two (Nat.cast_nonneg r))).trans
    l1) (Nat.cast_nonneg (finrank ℚ F))
  simp only [Nat.cast_zero, zero_mul, add_zero] at m
  linarith

end
end PolynomialRingsNs1172.B.CoreArithmeticNs2084
