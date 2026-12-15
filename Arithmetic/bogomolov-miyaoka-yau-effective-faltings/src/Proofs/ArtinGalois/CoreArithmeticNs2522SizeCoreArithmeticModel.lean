import Proofs.ArtinGalois.CoreArithmeticNs2522PrimeNormExistsPart2

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix NumberField IntermediateField

def CoreArithmeticModelNs4 {p g : ℕ} [Fact p.Prime] (ι : ArtinGaloisStruct462 →+* PadicAlgCl p) (y : CoreArithmeticStruct10 (Fin g) 9 →
    ArtinGaloisStruct462) : Prop :=
  ∀ a b : CoreArithmeticStruct10 (Fin g) 9, ∃ b' t, coreArithmeticDef_2590 b' = coreArithmeticDef_2590 b + 3 • t ∧ y b' ≠ 0 ∧
    ‖ι (y a)‖ ≤ ‖ι (y b')‖

def CoreArithmeticNs118 {p g : ℕ} [Fact p.Prime] (ι : ArtinGaloisStruct462 →+* PadicAlgCl p) (θ : WittSubspaceStruct296 (Fin g) →
    ArtinGaloisStruct462) (a₀ : WittSubspaceStruct296 (Fin g)) : Prop :=
  θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧ ∃ b, 3 • b ∈ submoduleMatrixPrimeDef (Fin g) ∧
    ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖

def IsArtinGaloisExistsPred398 {K : schemesCurvesDef_174} (A : SchemesCurvesStruct128 K) : Prop :=
  ∀ e g (F : SchemesCurvesNs684 A e g), ∃ k, ∃ X : CombinatoricsGraphNs30 g k _ _, F.AbelianHeightsNs8 X

structure ArtinGaloisNs2698.AbsStruct46 {g k m : ℕ} (c : ArtinGaloisNs2698 g k m) (K : schemesCurvesDef_174) (δ : ArtinGaloisStruct462) :
    Prop where
  core_arithmetic_eq_of_log_prime_lem : ∀ l, coreArithmeticDef_2590 l = 0 → ∀ a b : CoreArithmeticStruct10 (Fin g) (16 * k),
    (∃ t, coreArithmeticDef_2590 a = (16 * k / 9) • t) →
    (∃ t, coreArithmeticDef_2590 b = (16 * k / 9) • t) →
      IsPrimeNormExistsPred2 δ (c.table l a) (c.table l '' {b' | ∃ t,
        coreArithmeticDef_2590 b' = coreArithmeticDef_2590 b + (16 * k / 3) • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t,
    coreArithmeticDef_2590 l = (16 * artinGaloisDef_112 g k / 3) • (coreArithmeticDef_2590 a + k • t) →
    ∀ i j, IsPrimeNormEqPred K δ (c.value i l / c.value j l)

end CoreArithmeticNs2522

end

section

open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {L : artinGaloisDef_1604} [NumberField L] {e : artinGaloisDef_782 →+* ℂ} {E : ℚ →
    artinGaloisDef_782} {g p : ℕ} {X : MatrixLinearStruct148 L e E (Fin g)} [Fact p.Prime]
  {ι : artinGaloisDef_782 →+* PadicAlgCl p} {a₀ : WittSubspaceStruct296 (Fin g)}

private theorem core_arithmetic_le_lem_5436 {α : Type} {f : α → ℝ} (linear_recurrence_eq_lem_96 : ∀ x, 0 ≤ f x) {a b c d u v : α}
    {A B C D U V : ℝ}
    (h : f a ≤ A ∧ f b ≤ B ∧ f c ≤ C ∧ f d ≤ D ∧ f u ≤ U ∧ f v ≤ V) :
    f a * f b * f c * f d * f u * f v ≤ A * B * C * D * U * V := by
  simpa only [Fin.prod_univ_six, cons_val] using Finset.prod_le_prod₀ (s := .univ) (f := fun i =>
    f (![a, b, c, d, u, v] i))
    (g := ![A, B, C, D, U, V]) (fun _ _ => linear_recurrence_eq_lem_96 _) fun i _ => by fin_cases i <;> simp [h]

private theorem core_arithmetic_exists_lem_82 {A : Type} [AddCommGroup A] {S : AddSubgroup A} {x y : A} (h : x ∈ S)
    (e : y = x) : y ∈ S :=
  e ▸ h

section Size
variable {n : Type} [Fintype n] {f : WittSubspaceStruct296 n → ℝ} {m : ℝ} {t : WittSubspaceStruct296 n} (linear_recurrence_eq_lem_96 : ∀ a,
    0 ≤ f a) (even : ∀ a, f (-a) = f a)
  (norm_sum_exists_of_card_lem : ∀ a b c d u v s, 3 • s = a + b + c + d + u + v → ∃ β ∈ IsArtinGaloisLePred10 n 3,
    f a * f b * f c * f d * f u * f v ≤
    f (a - s + β) * f (b - s + β) * f (c - s + β) * f (d - s + β) * f (u - s + β) * f (v - s + β))
  (m0 : 0 < m)
include linear_recurrence_eq_lem_96 even norm_sum_exists_of_card_lem m0

private theorem core_arithmetic_le_lem_6006 (convex_measure_exists_lem_240 : ∀ a, ∀ l ∈ submoduleMatrixPrimeDef n,
    f (a + l) = f a) (nine : ∀ b ∈ IsArtinGaloisLePred10 n 9, f b ≤ m)
    (t₁ : t ∈ IsArtinGaloisLePred10 n 9) (tensorLiouvilleDef_56 : f (3 • t) = m) (a' : WittSubspaceStruct296 n) : f a' ≤ m := by
  have up : ∀ {x}, x ∈ IsArtinGaloisLePred10 n 3 → x ∈ IsArtinGaloisLePred10 n 9 :=
    fun h => artin_galois_le_lem_1736 (by decide) h
  classical
  obtain ⟨N, MatrixLinearNs996, o⟩ := ArtinGaloisNs1422.polynomial_rings_ne_zero_lem_104 a'
  obtain ⟨a, a₁, a₂⟩ :=
    artin_galois_exists_lem_504 (mul_ne_zero MatrixLinearNs996 (by decide : 9 ≠ 0)) convex_measure_exists_lem_240
  refine (a₂ a' (artin_galois_le_lem_1736 (dvd_mul_right _ _) o)).trans ?_
  obtain ⟨β, b₁, b₂⟩ := norm_sum_exists_of_card_lem a (-a) a a a (3 • t) (a + t) (by module)
  have w : ∀ {x}, x ∈ IsArtinGaloisLePred10 n 9 → x ∈ IsArtinGaloisLePred10 n (N * 9) :=
    fun h => artin_galois_le_lem_1736 (dvd_mul_left _ _) h
  have e₁ : f (a - (a + t) + β) ≤ m := nine _ (by simpa using add_mem (neg_mem t₁) (up b₁))
  have e₂ := a₂ _ (add_mem (sub_mem (neg_mem a₁) (add_mem a₁ (w t₁))) (w (up b₁)))
  have e₃ := a₂ _ (add_mem (sub_mem (w (nsmul_mem t₁ 3)) (add_mem a₁ (w t₁))) (w (up b₁)))
  have p : 0 < f a := m0.trans_le (tensorLiouvilleDef_56 ▸ a₂ _ (w (nsmul_mem t₁ 3)))
  rw [even, tensorLiouvilleDef_56] at b₂
  have : f a * f a * f a * f a * f a * m ≤ m * f a * m * m * m * f a :=
    b₂.trans (core_arithmetic_le_lem_5436 linear_recurrence_eq_lem_96 ⟨e₁, e₂, e₁, e₁, e₁, e₃⟩)
  refine le_of_pow_le_pow_left₀ three_ne_zero m0.le (le_of_mul_le_mul_right (a := f a ^ 2 * m) ?_
    (by positivity))
  linarith

omit [Fintype n] in
private theorem core_arithmetic_exists_lem_1182 (le : ∀ a, f a ≤ m) (tensorLiouvilleDef_56 : f (3 • t) = m) (a b : WittSubspaceStruct296 n)
    (o : f b = m) :
    ∃ β ∈ IsArtinGaloisLePred10 n 3, f a ^ 2 ≤ f (a - (b + t) + β) * m := by
  obtain ⟨β, b₁, b₂⟩ := norm_sum_exists_of_card_lem a (-a) b b b (3 • t) (b + t) (by module)
  rw [even, o, tensorLiouvilleDef_56] at b₂
  have : f a * f a * m * m * m * m ≤ f (a - (b + t) + β) * m * m * m * m * m :=
    b₂.trans (core_arithmetic_le_lem_5436 linear_recurrence_eq_lem_96 ⟨le_rfl, le _, le _, le _, le _, le _⟩)
  refine ⟨β, b₁, le_of_mul_le_mul_right (a := m ^ 4) ?_ (by positivity)⟩
  linarith

omit [Fintype n] in
private theorem abs_le_lem_8 (le : ∀ a, f a ≤ m) (top : ∀ b ∈ IsArtinGaloisLePred10 n 9, ∃ c,
    c - b ∈ IsArtinGaloisLePred10 n 3 ∧ f c = m) {a x : WittSubspaceStruct296 n}
    {N : ℝ} (IsMatrixLinearLePred76 : ∀ y, y - a ∈ IsArtinGaloisLePred10 n 9 → f y ≤ N) (hx : x ∈ IsArtinGaloisLePred10 n 9) :
      f (3 • a + x) * m ^ 4 ≤ N ^ 5 := by
  have up : ∀ {x}, x ∈ IsArtinGaloisLePred10 n 3 → x ∈ IsArtinGaloisLePred10 n 9 :=
    fun h => artin_galois_le_lem_1736 (by decide) h
  obtain ⟨c, c₁, c₂⟩ := top _ hx
  obtain ⟨y, y₁, y₂⟩ : ∃ y ∈ IsArtinGaloisLePred10 n 9, 3 • y = c - x :=
    ⟨_, (artin_galois_mem_lem_1140 three_ne_zero c₁ :), by module⟩
  obtain ⟨β, b₁, b₂⟩ := norm_sum_exists_of_card_lem (-(3 • a + x)) c c c (-c) (-c) (y - a) (by rw [smul_sub, y₂]; abel)
  have c₃ : c ∈ IsArtinGaloisLePred10 n 9 := by simpa using add_mem (up c₁) hx
  have k : ∀ x ∈ IsArtinGaloisLePred10 n 9, f (x - (y - a) + β) ≤ N := fun x h => IsMatrixLinearLePred76 _
    (core_arithmetic_exists_lem_82 (add_mem (sub_mem h y₁) (up b₁)) (by abel))
  have k₁ := k c c₃
  have k₂ := k _ (neg_mem c₃)
  rw [even, even, c₂] at b₂
  have : f (3 • a + x) * m * m * m * m * m ≤ m * N * N * N * N * N :=
    b₂.trans (core_arithmetic_le_lem_5436 linear_recurrence_eq_lem_96 ⟨le _, k₁, k₁, k₁, k₂, k₂⟩)
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith

private theorem core_arithmetic_exists_lem_570 {j : ℕ} (convex_measure_exists_lem_240 : ∀ a, ∀ l ∈ submoduleMatrixPrimeDef n, f (a + l) = f a)
    (low : ∀ a, ∃ x, 3 ^ j • x ∈ submoduleMatrixPrimeDef n ∧
      f (a + x) ≠ 0) (nine : ∀ b ∈ IsArtinGaloisLePred10 n 9, f b ≤ m)
    (top : ∀ b ∈ IsArtinGaloisLePred10 n 9, ∃ c, c - b ∈ IsArtinGaloisLePred10 n 3 ∧
      f c = m) (a : WittSubspaceStruct296 n) :
    f a ≤ m ∧ ∃ b ∈ IsArtinGaloisLePred10 n 3, f (a + b) = m := by
  obtain ⟨u, u₁, tensorLiouvilleDef_56⟩ := top 0 (zero_mem _)
  obtain ⟨t, t₁, rfl⟩ : ∃ t ∈ IsArtinGaloisLePred10 n 9, 3 • t = u :=
    ⟨_, (artin_galois_mem_lem_1140 three_ne_zero
      (sub_zero u ▸ u₁ : u ∈ IsArtinGaloisLePred10 n 3) :), by module⟩
  have le := core_arithmetic_le_lem_6006 linear_recurrence_eq_lem_96 even norm_sum_exists_of_card_lem m0 convex_measure_exists_lem_240 nine t₁ tensorLiouvilleDef_56
  have step := core_arithmetic_exists_lem_1182 linear_recurrence_eq_lem_96 even norm_sum_exists_of_card_lem m0 le tensorLiouvilleDef_56
  choose B B₁ B₂ using fun a => artin_galois_exists_lem_504 (n := n) (by
    decide : 9 ≠ 0) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, convex_measure_exists_lem_240 _ l hl]
  have IsMatrixLinearLePred76 : ∀ a x, x - a ∈ IsArtinGaloisLePred10 n 9 → f x ≤ f (a + B a) :=
    fun a x h => by simpa using B₂ a _ h
  have triple := fun a => abs_le_lem_8 linear_recurrence_eq_lem_96 even norm_sum_exists_of_card_lem m0 le top (IsMatrixLinearLePred76 a) (B₁ (3 • a))
  have deep : ∀ i a, 3 ^ i • a ∈ submoduleMatrixPrimeDef n → m ≤ f (a + B a) := fun i => by
    induction i with
    | zero =>
      exact fun a h =>
        tensorLiouvilleDef_56 ▸ IsMatrixLinearLePred76 a _ (sub_mem (nsmul_mem t₁ 3) (artin_galois_le_lem_1736 (one_dvd _) h))
    | succ i ih =>
      refine fun a h => le_of_pow_le_pow_left₀ (n := 5) (by decide) (linear_recurrence_eq_lem_96 _) (le_trans ?_ (triple a))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ih _ (by rwa [← mul_smul, ← pow_succ])) (by positivity)
  have pos : ∀ a, 0 < f (a + B a) := fun a => by
    obtain ⟨x, x₁, x₂⟩ := low a
    obtain ⟨β, b₁, b₂⟩ := step (a + x) _ ((le _).antisymm (deep j x x₁))
    refine (pos_of_mul_pos_left ((pow_pos ((linear_recurrence_eq_lem_96 _).lt_of_ne' x₂) 2).trans_le b₂) m0.le).trans_le
      (IsMatrixLinearLePred76 a _ ?_)
    exact core_arithmetic_exists_lem_82 (sub_mem (artin_galois_le_lem_1736 (by decide) b₁) (add_mem (B₁ x) t₁)) (by
      abel)
  have all : m ≤ f (a + B a) := by
    classical
    obtain ⟨N, MatrixLinearNs996, o⟩ := ArtinGaloisNs1422.polynomial_rings_ne_zero_lem_104 a
    obtain ⟨c, c₁, c₂⟩ :=
      artin_galois_exists_lem_504 MatrixLinearNs996 (g := fun a => -f (a + B a)) fun a l hl => by
      have : l ∈ IsArtinGaloisLePred10 n 9 := nsmul_mem hl 9
      exact congrArg _ ((IsMatrixLinearLePred76 a _ (core_arithmetic_exists_lem_82 (add_mem this (B₁ (a + l))) (by abel))).antisymm
        (IsMatrixLinearLePred76 _ _ (core_arithmetic_exists_lem_82 (sub_mem (B₁ a) this) (by abel))))
    simp only [neg_le_neg_iff] at c₂
    refine le_trans (le_of_pow_le_pow_left₀ four_ne_zero (linear_recurrence_eq_lem_96 _) (le_of_mul_le_mul_left ?_ (pos c)))
      (c₂ a o)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (c₂ _ (nsmul_mem c₁ 3)) (by positivity)).trans (triple c)
  obtain ⟨c, c₁, c₂⟩ := top _ (sub_mem (B₁ a) t₁)
  obtain ⟨β, b₁, b₂⟩ := step (a + B a) c c₂
  rw [(le _).antisymm all, sq] at b₂
  refine ⟨le a, _, sub_mem b₁ c₁,
    (le _).antisymm ((le_of_mul_le_mul_right b₂ m0).trans_eq (congrArg f ?_))⟩
  abel

end Size

private theorem artin_galois_iff_lem_488 {b b' : CoreArithmeticStruct10 (Fin g) 9} :
    (∃ t, coreArithmeticDef_2590 b' = coreArithmeticDef_2590 b + 3 • t) ↔
      3 • (wittSubspaceDef_624 b' - wittSubspaceDef_624 b) ∈ submoduleMatrixPrimeDef (Fin g) := by
  have k : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) = y + 3 • z ↔ 3 • ((x : ℚ) / 9 - y / 9) = z :=
    fun {x y z} => by
    rw [← Int.cast_inj (α := ℚ), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    constructor <;> intro <;> linarith
  simp only [matrix_linear_iff_lem_1168, Prod.ext_iff, funext_iff, coreArithmeticDef_2590,
    wittSubspaceDef_624, IsMatrixLinearIffPred24, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Nat.cast_ofNat, k]

omit [NumberField L] in
theorem core_arithmetic_iff_lem_478 (t : p ≠ 3) : (∃ a₀, CoreArithmeticNs118 ι X.θ a₀) ↔ CoreArithmeticModelNs4 ι fun c =>
    X.θ (wittSubspaceDef_624 c) := by
  have h := matrix_linear_eq_lem_11216 (X.IsIntegralExistsPred.matrixDef_210 3 (by decide)) ι
  have convex_measure_exists_lem_240 : ∀ a, ∀ l ∈ submoduleMatrixPrimeDef (Fin g), ‖ι (X.θ (a + l))‖ = ‖ι (X.θ a)‖ := fun a l hl => by
    rw [h.convex_measure_exists_lem_240 a l hl, norm_mul, norm_eq_lem_168 h, one_mul]
  have red : ∀ x, 9 • x ∈ submoduleMatrixPrimeDef (Fin g) → ∃ d : CoreArithmeticStruct10 (Fin g) 9,
    x - wittSubspaceDef_624 d ∈ submoduleMatrixPrimeDef (Fin g) ∧
    ‖ι (X.θ x)‖ = ‖ι (X.θ (wittSubspaceDef_624 d))‖ :=
    fun x o => (complex_analytic_mem_lem_92 (by decide) o).imp fun d l => ⟨l, by
      rw [← convex_measure_exists_lem_240 (wittSubspaceDef_624 d) _ l, add_sub_cancel]⟩
  constructor
  · rintro ⟨a₀, z, m⟩ a b
    obtain ⟨β, b₁, b₂⟩ := (m (wittSubspaceDef_624 b)).2
    obtain ⟨d, d₁, d₂⟩ :=
      red (wittSubspaceDef_624 b + β) (smul_add 9 _ β ▸ add_mem (matrix_linear_mem_lem_1900 (by
        decide) b) (artin_galois_mem_lem_204 (by decide) b₁))
    rw [d₂] at b₂
    refine ⟨d, ?_⟩
    obtain ⟨s, hs⟩ := (artin_galois_iff_lem_488 (b := b) (b' := d)).2 (by
      convert sub_mem b₁ (nsmul_mem d₁ 3) using 1
      module)
    exact ⟨s, hs, fun o => z (by simpa [o] using b₂.symm), b₂ ▸ (m _).1⟩
  intro u
  obtain ⟨c, hc⟩ :=
    Finite.exists_max fun c : CoreArithmeticStruct10 (Fin g) 9 => ‖ι (X.θ (wittSubspaceDef_624 c))‖
  obtain ⟨d, -, -, d₀, -⟩ := u c c
  have m0 : 0 < ‖ι (X.θ (wittSubspaceDef_624 c))‖ :=
    (norm_pos_iff.2 ((_root_.map_ne_zero ι).2 d₀)).trans_le (hc d)
  obtain ⟨j, C, hj⟩ := complex_analytic_eq_lem_466 X.finrankDef_12.sg (r := 3) (by decide) e X.finrankDef_12.mvpolyPolyDef_720 ι
  refine ⟨wittSubspaceDef_624 c, fun z => by
    simp [z] at m0, core_arithmetic_exists_lem_570 (f := fun a => ‖ι (X.θ a)‖) (j := j)
    (fun _ => norm_nonneg _) (fun a => congrArg _ (h.even a)) (fun a b c d u v s o => ?_) m0 convex_measure_exists_lem_240
    (fun a => (hj a 0 (by simp)).imp fun _ o => ⟨o.1, norm_ne_zero_iff.2 o.2.1⟩)
    (fun b o => (red b o).elim fun d l => l.2.trans_le (hc d)) fun b o => ?_⟩
  · have := norm_sum_exists_of_card_lem_2 h three_ne_zero
      (norm_eq_of_prime_lem_4 fun d =>
      t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
      (Fintype.card_fin 6) ![a, b, c, d, u, v]
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, cons_val, ← o] at this
    rwa [show ((3 : ℕ) : ℚ)⁻¹ • 3 • s = s by module] at this
  · obtain ⟨d, d₁, -⟩ := red b o
    obtain ⟨d', s, hs, -, l⟩ := u c d
    refine ⟨wittSubspaceDef_624 d', ?_, (hc d').antisymm l⟩
    change 3 • _ ∈ submoduleMatrixPrimeDef _
    convert sub_mem (artin_galois_iff_lem_488.1 ⟨s, hs⟩) (nsmul_mem d₁ 3) using 1
    module

end CoreArithmeticNs2522

end

section

open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {L : artinGaloisDef_1604} [NumberField L] {e : artinGaloisDef_782 →+* ℂ} {E : ℚ →
    artinGaloisDef_782} {g p : ℕ} {X : MatrixLinearStruct148 L e E (Fin g)} [Fact p.Prime]
  {ι : artinGaloisDef_782 →+* PadicAlgCl p} {a₀ : WittSubspaceStruct296 (Fin g)}

omit [NumberField L] in
theorem CoreArithmeticNs118.core_arithmetic_mem_of_norm_lem (h : CoreArithmeticNs118 ι X.θ a₀) (t : p ≠ 3) {a a' : WittSubspaceStruct296 (Fin g)} {N : ℕ}
    (n : ¬ p ∣ N)
    (o : N • (a - a') ∈ submoduleMatrixPrimeDef _) {κ : artinGaloisDef_782} (k : ∀ b,
      ‖ι (wittSubspaceDef_944 9 E X.θ a b - κ * wittSubspaceDef_944 9 E X.θ a' b)‖ < ‖ι (X.θ a₀)‖) :
    a - a' ∈ submoduleMatrixPrimeDef _ := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := surj_norm_iff_of_prime_lem ι
  have m₀ := h.1
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  let w (s : ℚ) : R :=
    ⟨E s, (hR _).2 (ArtinGaloisNs1422.norm_eq_lem_316 (ArtinGaloisNs1422.polynomial_rings_prop_lem_998 X.finrankDef_12) s).le⟩
  let ϑ (c : WittSubspaceStruct296 (Fin g)) : R := ⟨X.θ c / X.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (h.2 c).1 pos.le)⟩
  have hθ (c) : X.θ c = X.θ a₀ * ϑ c := (mul_div_cancel₀ _ m₀).symm
  have matrixDef_210 : ArtinGaloisNs1016 3 (fun s => ρ (w s)) fun c => ρ (ϑ c) :=
    ArtinGaloisNs1016.matrix_linear_prop_of_mvpoly_poly_lem (f := R.subtype) R.subtype_injective ρ m₀ (by
      have := X.IsIntegralExistsPred.matrixDef_210 3 (by decide)
      rwa [funext hθ] at this)
  have three : ((3 : ℕ) : F) ≠ 0 := fun q =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 ((CharP.cast_eq_zero_iff F p 3).1 q))
  have supp : IsWittSubspaceExistsPred124 3 fun c => ρ (ϑ c) :=
    fun c => (h.2 c).2.imp fun b hb => ⟨hb.1, fun q => by
    have := (hρ _).1 q
    rw [map_div₀, norm_div, hb.2, div_self pos.ne'] at this
    exact lt_irrefl _ this⟩
  have prim : IsMvpolyPolyWeightedHomogNeZeroPred2 fun s => ρ (w s) := fun m hm => by
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have root : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_
        (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.finrankDef_12.ex, wittSubspaceDef_304]
      congr 1
      push_cast
      ring
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ρ]
    exact (root.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : WittSubspaceStruct296 (Fin g) → CoreArithmeticStruct10 (Fin g) 9 → R,
      (∀ c b, wittSubspaceDef_944 9 (fun s => ρ (w s)) (fun c => ρ (ϑ c)) c b = ρ (x c b)) ∧ ∀ c b,
        wittSubspaceDef_944 9 E X.θ c b = X.θ a₀ * x c b :=
    ⟨fun c b => w (wittSubspaceDef_194 (wittSubspaceDef_624 b) (9 • c)) * ϑ (9 • c + wittSubspaceDef_624 b),
      fun c b => (map_mul ρ _ _).symm, fun c b => by
      rw [wittSubspaceDef_944, hθ (9 • c + wittSubspaceDef_624 b), mul_left_comm, MulMemClass.coe_mul]⟩
  have sum_ne_zero_of_abs_lem (b) : ‖ι (x a b - κ * x a' b)‖ < 1 := by
    have := k b
    rwa [v', v', mul_left_comm, ← mul_sub, map_mul, norm_mul, mul_lt_iff_lt_one_right pos] at this
  have law : WittSubspaceStruct80 3 (wittSubspaceDef_944 9 (fun s => ρ (w s)) fun c => ρ (ϑ c)) :=
    witt_subspace_prop_lem_696 matrixDef_210 (by decide) three supp
  have κ₁ : κ ∈ R := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (law.ne a')
    rw [v] at hb
    have := (hR _).1 (R.sub_mem (x a b).2 ((hR _).2 (sum_ne_zero_of_abs_lem b).le))
    rw [sub_sub_cancel, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 hb))).trans this)
  obtain ⟨d, hd⟩ := schemes_curves_eq_lem_798 law (a := a) (a' :=
    a') (c := ρ ⟨κ, κ₁⟩) (funext fun b => by
    rw [Pi.smul_apply, v, v, smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hρ _).2 (sum_ne_zero_of_abs_lem b)) (-a')
  rw [add_neg_cancel, ← sub_eq_add_neg] at hd
  exact schemes_curves_mem_of_prime_lem_2 matrixDef_210 Nat.prime_three three supp prim
    (mt (CharP.cast_eq_zero_iff F p N).1 n) o hd

private theorem artin_galois_eq_lem_7918 {τ : primeDef_158 L} (f : IsArtinGaloisPropPred146 X.Φ τ (2 * 9 ^ 2))
    {a a' : WittSubspaceStruct296 (Fin g)} (u : X.Φ τ a = a') :
    ∃ c : artinGaloisDef_782, ∀ b, τ.1 (wittSubspaceDef_944 9 E X.θ a b) = c * wittSubspaceDef_944 9 E X.θ a' b := by
  have h := X.IsIntegralExistsPred.matrixDef_210 2 le_rfl
  have nine : (9 : ℕ) ≠ 0 := by decide
  obtain ⟨m, m₀, hm⟩ := ArtinGaloisNs1422.schemes_curves_ne_zero_lem_76 a
  obtain ⟨U, u₁, tensorLiouvilleDef_56, u₃⟩ := artin_galois_exists_lem_656 X.IsIntegralExistsPred τ (N := 2 * 9 ^ 2 * m) (by
    positivity)
  have ha : (2 * 9 ^ 2 * m) • a ∈ submoduleMatrixPrimeDef _ :=
    artin_galois_mem_lem_204 (dvd_mul_left _ _) hm
  have w := core_arithmetic_ne_zero_of_matrix_lem_2 h nine a' (QuotientAddGroup.eq_iff_sub_mem.1
    ((tensorLiouvilleDef_56 a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := matrix_linear_mem_lem_1900 nine b
  obtain ⟨y, y₁, y₂, y₃⟩ := matrix_linear_exists_lem_262 h nine (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 9 ^ 2 * m) • wittSubspaceDef_624 b ∈ submoduleMatrixPrimeDef _ :=
    artin_galois_mem_lem_204 ⟨18 * m, by ring⟩ hb
  replace ha : (2 * 9 ^ 2 * m) • 9 • a ∈ submoduleMatrixPrimeDef _ :=
    smul_comm 9 (2 * 9 ^ 2 * m) a ▸ nsmul_mem ha 9
  rw [wittSubspaceDef_944, wittSubspaceDef_944, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by
    rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.convex_measure_exists_lem_240 _ _ y₁, ← mul_assoc, ← h.add,
      ← mul_one (E (wittSubspaceDef_194 (wittSubspaceDef_624 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [matrix_linear_eq_lem_10550, map_add, LinearMap.add_apply]
  linear_combination matrix_linear_eq_lem_3696 y (9 • U a)

theorem CoreArithmeticNs118.core_arithmetic_prop_lem_394 (h : CoreArithmeticNs118 ι X.θ a₀) (t : p ≠ 3) {τ : primeDef_158 L}
    (f : IsPrimePropPred8 ι 1 τ.1) (fx : IsArtinGaloisPropPred146 X.Φ τ 162)
    {N : ℕ} (n : ¬ p ∣ N) : IsArtinGaloisPropPred146 X.Φ τ N := by
  intro y o
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, hc⟩ := artin_galois_eq_lem_7918 fx q.symm
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 h.1)
  refine q.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2
    (h.core_arithmetic_mem_of_norm_lem t n (κ := c * X.θ a₀ / τ.1 (X.θ a₀))
    ((QuotientAddGroup.eq_zero_iff _).1 ?_) fun b => ?_)).symm
  · rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, q, smul_sub, ← map_nsmul, o, map_zero,
      sub_zero]
  have := f (wittSubspaceDef_944 9 E X.θ a b / X.θ a₀) (by
    rw [map_div₀, norm_div, wittSubspaceDef_944, map_mul, norm_mul,
      ArtinGaloisNs1422.norm_eq_lem_316 (ArtinGaloisNs1422.polynomial_rings_prop_lem_998 X.finrankDef_12), one_mul]
    exact div_le_one_of_le₀ (h.2 _).1 pos.le)
  rw [← mul_lt_iff_lt_one_right pos, ← norm_neg (ι (_ - _)), ← norm_mul, ← map_neg, ← map_mul,
    map_div₀ τ.1, hc] at this
  convert this using 3
  have := h.1
  field_simp
  ring

omit [NumberField L] in
private theorem core_arithmetic_prop_lem_2124 {τ : primeDef_158 L} {A : ℕ} (hA : A ≠ 0)
    (h₁ : IsArtinGaloisPropPred146 X.Φ τ A)
    (h₂ : ∀ j, IsArtinGaloisPropPred146 X.Φ τ (3 ^ j)) (j : ℕ) : IsArtinGaloisPropPred146 X.Φ τ (A * 3 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, d, hd⟩ := coprime_exists_lem_8 (r := 3) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have split : D = x • c • D + y • 3 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 3 ^ (k + j) * c = d * (A * 3 ^ j) by
      rw [pow_add]; linear_combination 3 ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 3 ^ (k + j) = 3 ^ k * (A * 3 ^ j) by ring, mul_smul, h, smul_zero])]

theorem core_arithmetic_exists_lem_1188 (t : p ≠ 3) (u : ∀ τ : primeDef_158 L, IsPrimePropPred8 ι 1 τ.1 → ∀ j,
    IsArtinGaloisPropPred146 X.Φ τ (3 ^ j)) :
    ∃ a₀, 3 • a₀ ∈ submoduleMatrixPrimeDef _ ∧ CoreArithmeticNs118 ι X.θ a₀ := by
  obtain ⟨a₀, z₀, IsMatrixLinearLePred76⟩ :=
    (matrix_linear_eq_lem_11216 (X.IsIntegralExistsPred.matrixDef_210 3 (by decide)) ι).norm_exists_lem_208 (by
      decide)
    (norm_eq_of_prime_lem_4 fun d =>
      t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
    (complex_analytic_eq_lem_466 X.finrankDef_12.sg (by decide) e X.finrankDef_12.mvpolyPolyDef_720 ι) fun N N₀ => by
      obtain ⟨K, _, le, hK⟩ := artin_galois_prop_lem_1110 X.IsIntegralExistsPred (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ₁, hρ⟩ := norm_eq_of_prime_lem_6 ι K
      refine ⟨ρ, ρ₁, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := Place.artin_galois_eq_lem_10572 K p ι (X.θ a) fun σ hσ =>
        artin_galois_eq_lem_6464 X.IsIntegralExistsPred (g := core_arithmetic_prop_of_inj_lem le σ) (m := N * 3 ^ j) (by
          positivity) (by
          rw [show 2 * (N * 3 ^ j) ^ 2 = 2 * N ^ 2 * 3 ^ (2 * j) by ring]
          exact core_arithmetic_prop_lem_2124 (by positivity) (hK σ) (u _ hσ) _) ha
      by_cases w₀ : w = 0
      · left
        simpa [w₀] using hw
      · exact Or.inr (hw ▸ hρ w w₀)
  obtain ⟨b, b₁, b₂⟩ := (IsMatrixLinearLePred76 0).2
  rw [zero_add] at b₂
  refine ⟨b, b₁, fun d => z₀ (norm_eq_zero.1 (by rw [← b₂, d, map_zero, norm_zero])), ?_⟩
  rwa [b₂]

end CoreArithmeticNs2522

end
