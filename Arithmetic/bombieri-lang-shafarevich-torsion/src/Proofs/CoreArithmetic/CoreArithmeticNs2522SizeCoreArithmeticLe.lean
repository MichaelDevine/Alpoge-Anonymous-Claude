import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticExistsPart4
import Proofs.ArtinGalois.CoreArithmeticNs2522CoreArithmeticModel

namespace CoreArithmeticNs2522

open Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.K

variable {L : AlgClosureLoc10} [NumberField L] {e : AlgebraicNumbers →+* ℂ} {E : ℚ → AlgebraicNumbers} {g p : ℕ} {X : Ab L e E (Fin g)} [Fact p.Prime]
  {ι : AlgebraicNumbers →+* PadicAlgCl p} {a₀ : PolynomialRingsStruct384 (Fin g)}

private theorem core_arithmetic_le_lem_5436 {α : Type} {f : α → ℝ} (linear_recurrence_eq_lem_96 : ∀ x, 0 ≤ f x) {a b c d u v : α} {A B C D U V : ℝ}
    (h : f a ≤ A ∧ f b ≤ B ∧ f c ≤ C ∧ f d ≤ D ∧ f u ≤ U ∧ f v ≤ V) :
    f a * f b * f c * f d * f u * f v ≤ A * B * C * D * U * V := by
  simpa only [Fin.prod_univ_six, cons_val] using Finset.prod_le_prod₀ (s := .univ) (f := fun i => f (![a, b, c, d, u, v] i))
    (g := ![A, B, C, D, U, V]) (fun _ _ => linear_recurrence_eq_lem_96 _) fun i _ => by fin_cases i <;> simp [h]

private theorem core_arithmetic_exists_lem_82 {A : Type} [AddCommGroup A] {S : AddSubgroup A} {x y : A} (h : x ∈ S) (e : y = x) : y ∈ S :=
  e ▸ h

section Size

variable {n : Type} [Fintype n] {f : PolynomialRingsStruct384 n → ℝ} {m : ℝ} {t : PolynomialRingsStruct384 n} (linear_recurrence_eq_lem_96 : ∀ a, 0 ≤ f a) (even : ∀ a, f (-a) = f a)
  (norm_sum_exists_of_card_lem : ∀ a b c d u v s, 3 • s = a + b + c + d + u + v → ∃ β ∈ PolynomialRingsNs710.T n 3, f a * f b * f c * f d * f u * f v ≤
    f (a - s + β) * f (b - s + β) * f (c - s + β) * f (d - s + β) * f (u - s + β) * f (v - s + β))
  (m0 : 0 < m)
include linear_recurrence_eq_lem_96 even norm_sum_exists_of_card_lem m0

private theorem core_arithmetic_le_lem_6006 (convex_measure_exists_lem_240 : ∀ a, ∀ l ∈ MatrixLinearNs2444 n, f (a + l) = f a) (nine : ∀ b ∈ PolynomialRingsNs710.T n 9, f b ≤ m)
    (t₁ : t ∈ PolynomialRingsNs710.T n 9) (tensorLiouvilleDef_56 : f (3 • t) = m) (a' : PolynomialRingsStruct384 n) : f a' ≤ m := by
  have up : ∀ {x}, x ∈ PolynomialRingsNs710.T n 3 → x ∈ PolynomialRingsNs710.T n 9 := fun h => PolynomialRingsNs710.polynomial_rings_le_lem_1844 (by decide) h
  classical
  obtain ⟨N, MatrixLinearNs996, o⟩ := combinatorics_graph_ne_zero_lem_508 a'
  obtain ⟨a, a₁, a₂⟩ := PolynomialRingsNs710.val_exists_lem_2 (mul_ne_zero MatrixLinearNs996 (by decide : 9 ≠ 0)) convex_measure_exists_lem_240
  refine (a₂ a' (PolynomialRingsNs710.polynomial_rings_le_lem_1844 (dvd_mul_right _ _) o)).trans ?_
  obtain ⟨β, b₁, b₂⟩ := norm_sum_exists_of_card_lem a (-a) a a a (3 • t) (a + t) (by module)
  have w : ∀ {x}, x ∈ PolynomialRingsNs710.T n 9 → x ∈ PolynomialRingsNs710.T n (N * 9) := fun h => PolynomialRingsNs710.polynomial_rings_le_lem_1844 (dvd_mul_left _ _) h
  have e₁ : f (a - (a + t) + β) ≤ m := nine _ (by simpa using add_mem (neg_mem t₁) (up b₁))
  have e₂ := a₂ _ (add_mem (sub_mem (neg_mem a₁) (add_mem a₁ (w t₁))) (w (up b₁)))
  have e₃ := a₂ _ (add_mem (sub_mem (w (nsmul_mem t₁ 3)) (add_mem a₁ (w t₁))) (w (up b₁)))
  have p : 0 < f a := m0.trans_le (tensorLiouvilleDef_56 ▸ a₂ _ (w (nsmul_mem t₁ 3)))
  rw [even, tensorLiouvilleDef_56] at b₂
  have : f a * f a * f a * f a * f a * m ≤ m * f a * m * m * m * f a :=
    b₂.trans (core_arithmetic_le_lem_5436 linear_recurrence_eq_lem_96 ⟨e₁, e₂, e₁, e₁, e₁, e₃⟩)
  refine le_of_pow_le_pow_left₀ three_ne_zero m0.le (le_of_mul_le_mul_right (a := f a ^ 2 * m) ?_ (by positivity))
  linarith

omit [Fintype n] in
private theorem core_arithmetic_exists_lem_1182 (le : ∀ a, f a ≤ m) (tensorLiouvilleDef_56 : f (3 • t) = m) (a b : PolynomialRingsStruct384 n) (o : f b = m) :
    ∃ β ∈ PolynomialRingsNs710.T n 3, f a ^ 2 ≤ f (a - (b + t) + β) * m := by
  obtain ⟨β, b₁, b₂⟩ := norm_sum_exists_of_card_lem a (-a) b b b (3 • t) (b + t) (by module)
  rw [even, o, tensorLiouvilleDef_56] at b₂
  have : f a * f a * m * m * m * m ≤ f (a - (b + t) + β) * m * m * m * m * m :=
    b₂.trans (core_arithmetic_le_lem_5436 linear_recurrence_eq_lem_96 ⟨le_rfl, le _, le _, le _, le _, le _⟩)
  refine ⟨β, b₁, le_of_mul_le_mul_right (a := m ^ 4) ?_ (by positivity)⟩
  linarith

omit [Fintype n] in
private theorem abs_le_lem_8 (le : ∀ a, f a ≤ m) (top : ∀ b ∈ PolynomialRingsNs710.T n 9, ∃ c, c - b ∈ PolynomialRingsNs710.T n 3 ∧ f c = m) {a x : PolynomialRingsStruct384 n}
    {N : ℝ} (IsMatrixLinearLePred76 : ∀ y, y - a ∈ PolynomialRingsNs710.T n 9 → f y ≤ N) (hx : x ∈ PolynomialRingsNs710.T n 9) : f (3 • a + x) * m ^ 4 ≤ N ^ 5 := by
  have up : ∀ {x}, x ∈ PolynomialRingsNs710.T n 3 → x ∈ PolynomialRingsNs710.T n 9 := fun h => PolynomialRingsNs710.polynomial_rings_le_lem_1844 (by decide) h
  obtain ⟨c, c₁, c₂⟩ := top _ hx
  obtain ⟨y, y₁, y₂⟩ : ∃ y ∈ PolynomialRingsNs710.T n 9, 3 • y = c - x := ⟨_, (PolynomialRingsNs710.polynomial_rings_exists_lem_356 three_ne_zero c₁ :), by module⟩
  obtain ⟨β, b₁, b₂⟩ := norm_sum_exists_of_card_lem (-(3 • a + x)) c c c (-c) (-c) (y - a) (by rw [smul_sub, y₂]; abel)
  have c₃ : c ∈ PolynomialRingsNs710.T n 9 := by simpa using add_mem (up c₁) hx
  have k : ∀ x ∈ PolynomialRingsNs710.T n 9, f (x - (y - a) + β) ≤ N := fun x h => IsMatrixLinearLePred76 _
    (core_arithmetic_exists_lem_82 (add_mem (sub_mem h y₁) (up b₁)) (by abel))
  have k₁ := k c c₃
  have k₂ := k _ (neg_mem c₃)
  rw [even, even, c₂] at b₂
  have : f (3 • a + x) * m * m * m * m * m ≤ m * N * N * N * N * N :=
    b₂.trans (core_arithmetic_le_lem_5436 linear_recurrence_eq_lem_96 ⟨le _, k₁, k₁, k₁, k₂, k₂⟩)
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith

private theorem core_arithmetic_exists_lem_570 {j : ℕ} (convex_measure_exists_lem_240 : ∀ a, ∀ l ∈ MatrixLinearNs2444 n, f (a + l) = f a)
    (low : ∀ a, ∃ x, 3 ^ j • x ∈ MatrixLinearNs2444 n ∧ f (a + x) ≠ 0) (nine : ∀ b ∈ PolynomialRingsNs710.T n 9, f b ≤ m)
    (top : ∀ b ∈ PolynomialRingsNs710.T n 9, ∃ c, c - b ∈ PolynomialRingsNs710.T n 3 ∧ f c = m) (a : PolynomialRingsStruct384 n) :
    f a ≤ m ∧ ∃ b ∈ PolynomialRingsNs710.T n 3, f (a + b) = m := by
  obtain ⟨u, u₁, tensorLiouvilleDef_56⟩ := top 0 (zero_mem _)
  obtain ⟨t, t₁, rfl⟩ : ∃ t ∈ PolynomialRingsNs710.T n 9, 3 • t = u :=
    ⟨_, (PolynomialRingsNs710.polynomial_rings_exists_lem_356 three_ne_zero (sub_zero u ▸ u₁ : u ∈ PolynomialRingsNs710.T n 3) :), by module⟩
  have le := core_arithmetic_le_lem_6006 linear_recurrence_eq_lem_96 even norm_sum_exists_of_card_lem m0 convex_measure_exists_lem_240 nine t₁ tensorLiouvilleDef_56
  have step := core_arithmetic_exists_lem_1182 linear_recurrence_eq_lem_96 even norm_sum_exists_of_card_lem m0 le tensorLiouvilleDef_56
  choose B B₁ B₂ using fun a => PolynomialRingsNs710.val_exists_lem_2 (n := n) (by decide : 9 ≠ 0) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, convex_measure_exists_lem_240 _ l hl]
  have IsMatrixLinearLePred76 : ∀ a x, x - a ∈ PolynomialRingsNs710.T n 9 → f x ≤ f (a + B a) := fun a x h => by simpa using B₂ a _ h
  have triple := fun a => abs_le_lem_8 linear_recurrence_eq_lem_96 even norm_sum_exists_of_card_lem m0 le top (IsMatrixLinearLePred76 a) (B₁ (3 • a))
  have deep : ∀ i a, 3 ^ i • a ∈ MatrixLinearNs2444 n → m ≤ f (a + B a) := fun i => by
    induction i with
    | zero => exact fun a h => tensorLiouvilleDef_56 ▸ IsMatrixLinearLePred76 a _ (sub_mem (nsmul_mem t₁ 3) (PolynomialRingsNs710.polynomial_rings_le_lem_1844 (one_dvd _) h))
    | succ i ih =>
      refine fun a h => le_of_pow_le_pow_left₀ (n := 5) (by decide) (linear_recurrence_eq_lem_96 _) (le_trans ?_ (triple a))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ih _ (by rwa [← mul_smul, ← pow_succ])) (by positivity)
  have pos : ∀ a, 0 < f (a + B a) := fun a => by
    obtain ⟨x, x₁, x₂⟩ := low a
    obtain ⟨β, b₁, b₂⟩ := step (a + x) _ ((le _).antisymm (deep j x x₁))
    refine (pos_of_mul_pos_left ((pow_pos ((linear_recurrence_eq_lem_96 _).lt_of_ne' x₂) 2).trans_le b₂) m0.le).trans_le (IsMatrixLinearLePred76 a _ ?_)
    exact core_arithmetic_exists_lem_82 (sub_mem (PolynomialRingsNs710.polynomial_rings_le_lem_1844 (by decide) b₁) (add_mem (B₁ x) t₁)) (by abel)
  have all : m ≤ f (a + B a) := by
    classical
    obtain ⟨N, MatrixLinearNs996, o⟩ := combinatorics_graph_ne_zero_lem_508 a
    obtain ⟨c, c₁, c₂⟩ := PolynomialRingsNs710.val_exists_lem_2 MatrixLinearNs996 (g := fun a => -f (a + B a)) fun a l hl => by
      have : l ∈ PolynomialRingsNs710.T n 9 := nsmul_mem hl 9
      exact congrArg _ ((IsMatrixLinearLePred76 a _ (core_arithmetic_exists_lem_82 (add_mem this (B₁ (a + l))) (by abel))).antisymm
        (IsMatrixLinearLePred76 _ _ (core_arithmetic_exists_lem_82 (sub_mem (B₁ a) this) (by abel))))
    simp only [neg_le_neg_iff] at c₂
    refine le_trans (le_of_pow_le_pow_left₀ four_ne_zero (linear_recurrence_eq_lem_96 _) (le_of_mul_le_mul_left ?_ (pos c))) (c₂ a o)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (c₂ _ (nsmul_mem c₁ 3)) (by positivity)).trans (triple c)
  obtain ⟨c, c₁, c₂⟩ := top _ (sub_mem (B₁ a) t₁)
  obtain ⟨β, b₁, b₂⟩ := step (a + B a) c c₂
  rw [(le _).antisymm all, sq] at b₂
  refine ⟨le a, _, sub_mem b₁ c₁, (le _).antisymm ((le_of_mul_le_mul_right b₂ m0).trans_eq (congrArg f ?_))⟩
  abel

end Size

private theorem core_arithmetic_iff_lem_272 {b b' : MatrixLinearNs1568 (Fin g) 9} :
    (∃ t, PolynomialRingsNs1402.up b' = PolynomialRingsNs1402.up b + 3 • t) ↔ 3 • (polynomialRingsDef_1072 b' - polynomialRingsDef_1072 b) ∈ MatrixLinearNs2444 (Fin g) := by
  have k : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) = y + 3 • z ↔ 3 • ((x : ℚ) / 9 - y / 9) = z := fun {x y z} => by
    rw [← Int.cast_inj (α := ℚ), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    constructor <;> intro <;> linarith
  simp only [PolynomialRingsNs458.polynomial_rings_iff_lem_140, Prod.ext_iff, funext_iff, PolynomialRingsNs1402.up, polynomialRingsDef_1072, PolynomialRingsNs458.IsPolynomialRingsIffPred36, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Nat.cast_ofNat, k]

omit [NumberField L] in
theorem core_arithmetic_iff_lem_478 (t : p ≠ 3) : (∃ a₀, CoreArithmeticNs118 ι X.θ a₀) ↔ CoreArithmeticModelNs4 ι fun c => X.θ (polynomialRingsDef_1072 c) := by
  have h := core_arithmetic_eq_lem_25184 (X.IsIntegralExistsPred.matrixDef_210 3 (by decide)) ι
  have convex_measure_exists_lem_240 : ∀ a, ∀ l ∈ MatrixLinearNs2444 (Fin g), ‖ι (X.θ (a + l))‖ = ‖ι (X.θ a)‖ := fun a l hl => by
    rw [h.convex_measure_exists_lem_240 a l hl, norm_mul, PolynomialRingsNs710.norm_eq_lem_366 h, one_mul]
  have red : ∀ x, 9 • x ∈ MatrixLinearNs2444 (Fin g) → ∃ d : MatrixLinearNs1568 (Fin g) 9, x - polynomialRingsDef_1072 d ∈ MatrixLinearNs2444 (Fin g) ∧ ‖ι (X.θ x)‖ = ‖ι (X.θ (polynomialRingsDef_1072 d))‖ :=
    fun x o => (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_412 (by decide) o).imp fun d l => ⟨l, by rw [← convex_measure_exists_lem_240 (polynomialRingsDef_1072 d) _ l, add_sub_cancel]⟩
  constructor
  · rintro ⟨a₀, z, m⟩ a b
    obtain ⟨β, b₁, b₂⟩ := (m (polynomialRingsDef_1072 b)).2
    obtain ⟨d, d₁, d₂⟩ := red (polynomialRingsDef_1072 b + β) (smul_add 9 _ β ▸ add_mem (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 (by decide) b) (artin_galois_ne_zero_lem_182 (by decide) b₁))
    rw [d₂] at b₂
    refine ⟨d, ?_⟩
    obtain ⟨s, hs⟩ := (core_arithmetic_iff_lem_272 (b := b) (b' := d)).2 (by
      convert sub_mem b₁ (nsmul_mem d₁ 3) using 1
      module)
    exact ⟨s, hs, fun o => z (by simpa [o] using b₂.symm), b₂ ▸ (m _).1⟩
  intro u
  obtain ⟨c, hc⟩ := Finite.exists_max fun c : MatrixLinearNs1568 (Fin g) 9 => ‖ι (X.θ (polynomialRingsDef_1072 c))‖
  obtain ⟨d, -, -, d₀, -⟩ := u c c
  have m0 : 0 < ‖ι (X.θ (polynomialRingsDef_1072 c))‖ := (norm_pos_iff.2 ((_root_.map_ne_zero ι).2 d₀)).trans_le (hc d)
  obtain ⟨j, C, hj⟩ := complex_analytic_eq_lem_204 X.finrankDef_12.sg (r := 3) (by decide) e X.finrankDef_12.mvpolyPolyDef_720 ι
  refine ⟨polynomialRingsDef_1072 c, fun z => by simp [z] at m0, core_arithmetic_exists_lem_570 (f := fun a => ‖ι (X.θ a)‖) (j := j)
    (fun _ => norm_nonneg _) (fun a => congrArg _ (h.even a)) (fun a b c d u v s o => ?_) m0 convex_measure_exists_lem_240
    (fun a => (hj a 0 (by simp)).imp fun _ o => ⟨o.1, norm_ne_zero_iff.2 o.2.1⟩)
    (fun b o => (red b o).elim fun d l => l.2.trans_le (hc d)) fun b o => ?_⟩
  · have := PolynomialRingsNs710.norm_sum_exists_of_card_lem h three_ne_zero (norm_eq_of_prime_lem_36 fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
      (Fintype.card_fin 6) ![a, b, c, d, u, v]
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, cons_val, ← o] at this
    rwa [show ((3 : ℕ) : ℚ)⁻¹ • 3 • s = s by module] at this
  · obtain ⟨d, d₁, -⟩ := red b o
    obtain ⟨d', s, hs, -, l⟩ := u c d
    refine ⟨polynomialRingsDef_1072 d', ?_, (hc d').antisymm l⟩
    change 3 • _ ∈ MatrixLinearNs2444 _
    convert sub_mem (core_arithmetic_iff_lem_272.1 ⟨s, hs⟩) (nsmul_mem d₁ 3) using 1
    module

end CoreArithmeticNs2522
