import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.MvPolynomial.MvpolyMatrixLinearMap2
import Proofs.MvPolynomial.MvpolyMatrixSumIff
import Proofs.NumberField.NumberFieldMatrixRingHomNeZero
import Proofs.Matrix.MatrixMod15

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 aux_sym_9917 AuxNs1944
noncomputable section
namespace aux_sym_4240.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : aux_sym_9092 n → k} {a a' b b' : aux_sym_9092 n}

theorem aux_lem_29175 {e : aux_sym_4014 →+* ℂ} {Ω c} {E : ℚ → aux_sym_4014} {θ : aux_sym_9092 n → aux_sym_4014} (h : aux_sym_6412 e Ω c E θ) : aux_sym_4644 E θ :=
  ⟨AuxNs5024.aux_lem_51 e.injective (RingHom.id _) (aux_sym_4312.aux_ne_zero_lem_1131 h) (by
    simpa only [h.ex, ← h.aux_sym_5344] using aux_lem_20576 h.sg (r := 2) two_ne_zero), aux_sym_4312.card_sum_lem_20 h⟩

theorem aux_sym_4644.map {R k' : Type} [CommRing R] [Field k'] {f : R →+* k} (i : Function.Injective f)
    (φ : R →+* k') {E : ℚ → R} {θ : aux_sym_9092 n → R} {c : k} (c₀ : c ≠ 0)
    (h : aux_sym_4644 (fun t => f (E t)) fun a => c * f (θ a)) : aux_sym_4644 (fun t => φ (E t)) fun a => φ (θ a) := by
  refine ⟨AuxNs5024.aux_lem_51 i φ c₀ h.aux_sym_2332, fun a => ?_⟩
  have : (2 : R) ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : aux_sym_6119 n 2, E (aux_sym_4960 (aux_sym_9366 b) (∑ j, a j)) * ∏ i, θ (a i + aux_sym_9366 b) :=
    i (mul_left_cancel₀ (pow_ne_zero 4 c₀) (by
      have := h.aux_sym_9317 a
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
      simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using this))
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using congrArg φ this

theorem aux_ne_zero_lem_1082 (h : AuxNs5024 2 E θ) (t : ℚ) : ∃ m : ℕ, m ≠ 0 ∧ E t ^ m = 1 := by
  refine ⟨2 * t.den, mul_ne_zero two_ne_zero t.den_nz, ?_⟩
  rw [← zpow_natCast, ← (MvpolyMatrixNs52.aux_ne_zero_lem_812 h _ t).1, ← MvpolyMatrixNs4.aux_eq_lem_5100 h t.num, ← t.mul_den_eq_num]
  congr 1
  push_cast
  ring

theorem aux_eq_lem_9777 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {w : K} (h : ∃ m : ℕ, m ≠ 0 ∧ w ^ m = 1) :
    v w = 1 := by
  obtain ⟨m, z, e⟩ := h
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) z).1 this

theorem aux_eq_lem_11062 (h : AuxNs5024 2 E θ) {m : ℕ} (z : m ≠ 0) (l : m • a ∈ AuxStruct291 n) :
    ∃ (c : aux_sym_6119 n m) (t : ℚ), θ a = E t * θ (aux_sym_9366 c) := by
  obtain ⟨c, e⟩ := MvpolyMatrixNs52.aux_mem_lem_2344 z l
  exact ⟨c, _, (congrArg θ (add_sub_cancel (aux_sym_9366 c) a).symm).trans (h.aux_sym_5201 _ _ e)⟩

theorem card_sum_eq_lem_24 (h : aux_sym_4644 E θ) {m : ℕ} (z : m ≠ 0) (d : 2 ∣ m) :
    ∃ (s : aux_sym_6119 n m → aux_sym_6119 n 2 → aux_sym_6119 n m) (w : aux_sym_6119 n m → aux_sym_6119 n 2 → ℚ), ∀ t,
      2 ^ Fintype.card n * θ (aux_sym_9366 t) ^ 4 = ∑ b, E (w t b) * (θ (aux_sym_9366 (s t b)) * θ (aux_sym_9366 b) ^ 3) := by
  choose s w e using fun (x : aux_sym_6119 n m) (b : aux_sym_6119 n 2) =>
    aux_eq_lem_11062 h.aux_sym_2332 z (a := 2 • aux_sym_9366 x + aux_sym_9366 b) (by
      rw [smul_add, smul_comm]
      exact add_mem (nsmul_mem (MvpolyMatrixNs4.aux_mem_lem_1292 z x) 2) (MvpolyMatrixNs52.up d (MvpolyMatrixNs4.aux_mem_lem_1292 two_ne_zero b)))
  refine ⟨s, fun t b => aux_sym_4960 (aux_sym_9366 b) (2 • aux_sym_9366 t) + w t b, fun t => ?_⟩
  have := h.aux_sym_9317 ![2 • aux_sym_9366 t, 0, 0, 0]
  have s₁ : ∑ j, (![2 • aux_sym_9366 t, 0, 0, 0] : Fin 4 → aux_sym_9092 n) j = 2 • aux_sym_9366 t := by simp [Fin.sum_univ_four]
  have s₂ : (2 : ℚ)⁻¹ • 2 • aux_sym_9366 t = aux_sym_9366 t := by module
  simp only [s₁, s₂, Fin.prod_univ_four, Matrix.cons_val, zero_sub, zero_add, h.aux_sym_2332.even,
    show 2 • aux_sym_9366 t - aux_sym_9366 t = aux_sym_9366 t by abel, e] at this
  refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [h.aux_sym_2332.add]
  ring

theorem le_of_sum_lem_25 {K T B : Type} [Field K] [Fintype T] [Fintype B] [Nonempty B] {X : T → K} {a : B → K}
    {s : T → B → T} {w : T → B → K} {q : K}
    (h : ∀ t, q * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) {c : ℝ} (h₂ : v q ≤ c)
    (h₃ : ∀ (f : B → K) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ c * M) (t : T) :
    ∃ b, v (q * X t) ≤ c * v (a b) := by
  have : Nonempty T := ⟨t⟩
  have c0 : 0 ≤ c := (v.nonneg _).trans h₂
  obtain ⟨t₀, hm⟩ := Finite.exists_max fun t => v (X t)
  obtain ⟨b₀, ha⟩ := Finite.exists_max fun b => v (a b)
  refine ⟨b₀, ?_⟩
  have k := h₃ (fun b => w t₀ b * (X (s t₀ b) * a b ^ 3)) (v (X t₀) * v (a b₀) ^ 3) (by positivity)
    fun b => by
      rw [map_mul, hw, one_mul, map_mul, map_pow]
      exact mul_le_mul (hm _) (pow_le_pow_left₀ (v.nonneg _) (ha b) 3) (by positivity) (v.nonneg _)
  rw [← h, map_mul, map_pow] at k
  rw [map_mul]
  refine (mul_le_mul_of_nonneg_left (hm t) (v.nonneg _)).trans ?_
  rcases (v.nonneg (X t₀)).eq_or_lt with z | m1
  · rw [← z, mul_zero]
    positivity
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (le_of_mul_le_mul_right ?_ m1)
  calc _ = v q ^ 2 * (v q * v (X t₀) ^ 4) := by ring
    _ ≤ c ^ 2 * (c * (v (X t₀) * v (a b₀) ^ 3)) :=
      mul_le_mul (pow_le_pow_left₀ (v.nonneg _) h₂ 2) k (by positivity) (by positivity)
    _ = _ := by ring

theorem card_le_of_sum_lem_5 {K T : Type} [Field K] [Fintype T] {X : T → K} {a : aux_sym_6119 n 2 → K}
    {s : T → aux_sym_6119 n 2 → T} {w : T → aux_sym_6119 n 2 → K}
    (h : ∀ t, 2 ^ Fintype.card n * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) (t : T) :
    (∃ b, v (2 ^ Fintype.card n * X t) ≤ 8 ^ Fintype.card n * v (a b)) ∧
      (IsNonarchimedean v → ∃ b, v (2 ^ Fintype.card n * X t) ≤ v (a b)) := by
  refine ⟨le_of_sum_lem_25 h v hw ?_ (fun f M M0 b => ?_) t, fun u => ?_⟩
  · rw [map_pow]
    refine pow_le_pow_left₀ (v.nonneg _) ?_ _
    have := v.add_le 1 1
    rw [one_add_one_eq_two, map_one] at this
    linarith
  · refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun t _ => b t).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ M0
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · simpa only [one_mul] using le_of_sum_lem_25 (c := 1) h v hw (by
      rw [map_pow]
      refine pow_le_one₀ (v.nonneg _) ?_
      have := u 1 1
      rwa [one_add_one_eq_two, map_one, max_self] at this) (fun f M M0 b =>
        u.apply_sum_univ_le.trans (by rw [one_mul]; exact Real.iSup_le b M0)) t

theorem aux_ne_zero_lem_1159 (a : aux_sym_9092 n) : ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ AuxStruct291 n := by
  obtain ⟨N, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim a.1 a.2)
  have aux_sym_3759 : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  choose z e using e
  have : (N : ℤ) • a ∈ AuxStruct291 n := MvpolyMatrixNs4.aux_iff_lem_550.2 ⟨(fun i => z (.inl i), fun i => z (.inr i)),
    Prod.ext (funext fun i => (e (.inl i)).symm) (funext fun i => (e (.inr i)).symm)⟩
  refine ⟨(N : ℤ).natAbs, Int.natAbs_ne_zero.2 aux_sym_3759, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq (N : ℤ) with q | q
  · rwa [← q]
  · rwa [← neg_mem_iff, ← neg_zsmul, ← q]

theorem aux_sym_4644.le (h : aux_sym_4644 E θ) (v : AbsoluteValue k ℝ) (a : aux_sym_9092 n) :
    (∃ b : aux_sym_6119 n 2, v (2 ^ Fintype.card n * θ a) ≤ 8 ^ Fintype.card n * v (θ (aux_sym_9366 b))) ∧
      (IsNonarchimedean v → ∃ b : aux_sym_6119 n 2, v (2 ^ Fintype.card n * θ a) ≤ v (θ (aux_sym_9366 b))) := by
  obtain ⟨N, z, l⟩ := aux_ne_zero_lem_1159 a
  have z' : 2 * N ≠ 0 := mul_ne_zero two_ne_zero z
  obtain ⟨s, w, e⟩ := card_sum_eq_lem_24 h z' (dvd_mul_right 2 N)
  obtain ⟨c, t, u⟩ := aux_eq_lem_11062 h.aux_sym_2332 z' (MvpolyMatrixNs52.up (dvd_mul_left N 2) l)
  have := card_le_of_sum_lem_5 (X := fun t => θ (aux_sym_9366 t)) (a := fun b => θ (aux_sym_9366 b)) e v
    (fun t b => aux_eq_lem_9777 v (aux_ne_zero_lem_1082 h.aux_sym_2332 _)) c
  rwa [u, mul_left_comm, map_mul, aux_eq_lem_9777 v (aux_ne_zero_lem_1082 h.aux_sym_2332 _), one_mul]

theorem sum_ne_zero_lem_7 (h : aux_sym_4644 E θ) (t : (2 : k) ≠ 0) (c : Fin 4 → aux_sym_9092 n) (z : ∀ i, θ (c i) ≠ 0) (i : Fin 4) :
    ∃ b, 2 • b ∈ AuxStruct291 n ∧ θ (c i - (2 : ℚ)⁻¹ • ∑ j, c j + b) ≠ 0 := by
  have := h.aux_sym_9317 fun i => c i - (2 : ℚ)⁻¹ • ∑ j, c j
  have e : ∀ i, c i - (2 : ℚ)⁻¹ • ∑ j, c j - (2 : ℚ)⁻¹ • ∑ l, (c l - (2 : ℚ)⁻¹ • ∑ j, c j) = c i :=
    fun i => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      module
  simp only [e] at this
  have o := mul_ne_zero (pow_ne_zero (Fintype.card n) t) (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => z i)
  rw [this] at o
  obtain ⟨b, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero o
  exact ⟨aux_sym_9366 b, MvpolyMatrixNs4.aux_mem_lem_1292 two_ne_zero b,
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul o) i (Finset.mem_univ i)⟩

theorem aux_sym_4644.aux_sym_251 (h : aux_sym_4644 E θ) (t : (2 : k) ≠ 0) (d : 8 ∣ r) (z : r ≠ 0)
    (s : aux_sym_3755 fun b : aux_sym_6119 n r => θ (aux_sym_9366 b) ≠ 0) : aux_sym_5458 θ := by
  let P : aux_sym_9092 n → Prop := fun a => ∃ b, 2 • b ∈ AuxStruct291 n ∧ θ (a + b) ≠ 0
  have p0 : ∀ {a}, θ a ≠ 0 → P a := fun o => ⟨0, by simp, by rwa [add_zero]⟩
  have aux_sym_6682 : ∀ {c e}, P c → P e → P (e - c) := by
    rintro c e ⟨x, x1, aux_sym_9368⟩ ⟨y, aux_sym_2778, y2⟩
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := sum_ne_zero_lem_7 h t ![c + x, c + x, e + y, -(e + y)] (fun i => by
      fin_cases i
      exacts [aux_sym_9368, aux_sym_9368, y2, (h.aux_sym_2332.even _).trans_ne y2]) 2
    refine ⟨y - x + b, ?_, ?_⟩
    · rw [smul_add, smul_sub]
      exact add_mem (sub_mem aux_sym_2778 x1) aux_sym_8407
    · convert aux_sym_6691 using 2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      module
  have s' : ∀ a, 8 • a ∈ AuxStruct291 n → ∃ b, 4 • b ∈ AuxStruct291 n ∧ θ (a + b) ≠ 0 := fun a l => by
    obtain ⟨c, e⟩ := MvpolyMatrixNs52.aux_mem_lem_2344 z (MvpolyMatrixNs52.up d l)
    obtain ⟨c', c1, c2⟩ := s c
    refine ⟨aux_sym_9366 c' - a, ?_, by rwa [add_sub_cancel]⟩
    convert sub_mem c1 (nsmul_mem e 4) using 1
    module
  obtain ⟨f, f1, f2⟩ : P 0 := by
    obtain ⟨b, -, o⟩ := s' 0 (by simp)
    exact sub_self (0 + b) ▸ aux_sym_6682 (p0 o) (p0 o)
  rw [zero_add] at f2
  have p2 : ∀ {b}, 2 • b ∈ AuxStruct291 n → P b := fun {b} l =>
    ⟨f - b, smul_sub 2 f b ▸ sub_mem f1 l, by rwa [add_sub_cancel]⟩
  have aux_sym_2364 : ∀ {b}, 4 • b ∈ AuxStruct291 n → P b := fun {b} l => by
    obtain ⟨x, x1, aux_sym_9368⟩ := s' ((2 : ℚ)⁻¹ • b) (by convert l using 1; module)
    convert aux_sym_6682 (aux_sym_6682 (p0 aux_sym_9368) (p2 (b := 2 • x) (by convert x1 using 1; module))) (p0 aux_sym_9368) using 1
    module
  have hf : ∀ {a}, P (2 • a) → P a := by
    rintro a ⟨x, x1, aux_sym_9368⟩
    have := sum_ne_zero_lem_7 h t ![2 • a + x, f, -f, f] (fun i => by
      fin_cases i
      exacts [aux_sym_9368, f2, (h.aux_sym_2332.even _).trans_ne f2, f2]) 0
    convert aux_sym_6682 (aux_sym_2364 (b := (2 : ℚ)⁻¹ • (x - f)) (by convert sub_mem x1 f1 using 1; module)) this using 1
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    module
  rintro a ⟨j, l⟩
  induction j generalizing a with
  | zero => exact p2 (nsmul_mem (by simpa using l) 2)
  | succ j ih => exact hf (ih _ (by rwa [← mul_smul, ← pow_succ]))

end aux_sym_4240.K

end
