import Proofs.WittSubspace.OneWittSubspaceNs76

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.One.CoreArithmeticNs2672
open NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module Arithmetic2.WittSubspaceNs82 Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

private theorem core_arithmetic_le_lem_6724 (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast le_tsub_add

private theorem core_arithmetic_le_lem_5956 {r : ℕ} (f : WittSubspaceNs76 r) (s l m : ℕ) :
    (MatrixLinearNs1090 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e) - (f.e + (m + 1)) ≤ f.wittSubspaceDef_534 s l m ∧
      (f.wittSubspaceDef_534 s l m : ℝ) ≤ MatrixLinearNs1090 m * (f.e * l) := by
  constructor
  · have h₁ := core_arithmetic_le_lem_6724 (MatrixLinearNs1090 m * ((f.e - 1) * l - s * f.e)) (f.e + m + 1)
    have h₂ := core_arithmetic_le_lem_6724 ((f.e - 1) * l) (s * f.e)
    have h₃ := mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_6724 f.e 1) (Nat.cast_nonneg (α := ℝ) l)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one] at h₁
    rw [Nat.cast_mul, Nat.cast_mul] at h₂
    rw [Nat.cast_one] at h₃
    have h₄ := mul_le_mul_of_nonneg_left ((sub_le_sub_right h₃ ((s : ℝ) * f.e)).trans h₂) (Nat.cast_nonneg (α := ℝ) (MatrixLinearNs1090 m))
    unfold WittSubspaceNs76.wittSubspaceDef_534
    linarith
  · exact_mod_cast (Nat.sub_le _ _).trans
      (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))))

private theorem abs_le_lem_1178 {r : ℕ} (hr : 1 ≤ r) (f : WittSubspaceNs76 r) : 1 ≤ f.e := by
  obtain ⟨j, _ | i⟩ := f
  · exact hr
  · exact Nat.le_add_left _ _

private theorem core_arithmetic_le_lem_3226 {T r l n o y g : ℝ} (hn : 0 ≤ n) (hT : n + 1 ≤ T) (hr : 1 ≤ r) (hl₀ : 0 ≤ l) (hl : l ≤ 83 * r)
    (hy : 0 ≤ y) (h₁ : r * y ≤ o) (h₂ : o ≤ r * y + r) (h₃ : r ^ 2 ≤ o) (hg : T * ((r - 1) * l - 61 * r) - (r + n) ≤ g) :
    T * (l - 228) * o ≤ g * y := by
  have hyo : y ≤ o := by nlinarith
  have a₁ : l * o ≤ l * (r * y) + 83 * o := by nlinarith [mul_le_mul_of_nonneg_left h₂ hl₀]
  have a₂ : l * y ≤ 83 * o := by nlinarith [mul_le_mul_of_nonneg_right hl hy]
  have a₃ : (r + n) * y ≤ T * o := by nlinarith [mul_le_mul_of_nonneg_left hyo hn, mul_le_mul_of_nonneg_right hT (hy.trans hyo)]
  have a₄ : T * ((l - 227) * o) ≤ T * (((r - 1) * l - 61 * r) * y) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hg hy]

private theorem core_arithmetic_le_lem_4220 {T l n o g : ℝ} (hn : 0 ≤ n) (hT : n + 1 ≤ T) (ho : 1 ≤ o)
    (hg : T * ((o - 1) * l - 61 * o) - (o + n) ≤ g) : T * (l - 228) * o - T * l ≤ g := by
  have a₁ := mul_le_mul_of_nonneg_right hT (zero_le_one.trans ho)
  have a₂ := mul_le_mul_of_nonneg_left ho hn
  linarith

private theorem abs_le_lem_2068 {T r l n g x C : ℝ} (hn : 0 ≤ n) (hT : n + 1 ≤ T) (hr : 1 ≤ r) (hl₀ : 228 ≤ l)
    (hl : l ≤ 83 * r) (hx : 0 ≤ x) (hC : 0 ≤ C) (lo : T * ((r - 1) * l - 61 * r) - (r + n) ≤ g) (hi : g ≤ T * (r * l)) :
    T * (l - 228) * x - 2 * r * C ≤ g * x / r - 2 * r * C ∧ |g * x / r - 2 * r * C| ≤ T * l * x + 2 * r * C := by
  have r₀ : 0 < r := by linarith
  have T₀ : 0 ≤ T := by linarith
  have a₁ : T * (l - 228) * x ≤ g * x / r := by
    rw [le_div_iff₀ r₀, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hx
    linarith [mul_le_mul_of_nonneg_right hT r₀.le, mul_le_mul_of_nonneg_left hl T₀, mul_le_mul_of_nonneg_left hr hn]
  have a₂ : g * x / r ≤ T * l * x := by
    rw [div_le_iff₀ r₀, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hx
  have a₃ : 0 ≤ T * (l - 228) * x := mul_nonneg (mul_nonneg T₀ (by linarith)) hx
  have a₄ : 0 ≤ r * C := by positivity
  exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

private theorem matrix_linear_le_lem_2 {T r l n C k θ : ℝ} (hT : 0 ≤ T) (hr : 1 ≤ r) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hC : C = T * (n * (2 * (l + 61)))) (hk : 20 * r ^ 2 * C ≤ k) (hθ : 1 ≤ θ) : T * l * (3 * θ) + 2 * r * C ≤ k * θ := by
  have c₁ : T * l ≤ C := hC ▸ mul_le_mul_of_nonneg_left (by nlinarith) hT
  have c₀ : 0 ≤ C := (mul_nonneg hT hl).trans c₁
  have c₂ := mul_le_mul_of_nonneg_right (show 3 + 2 * r ≤ 20 * r ^ 2 by nlinarith) c₀
  linarith [mul_le_mul_of_nonneg_right (c₂.trans hk) (zero_le_one.trans hθ),
    mul_le_mul_of_nonneg_right c₁ (zero_le_one.trans hθ), mul_le_mul_of_nonneg_left hθ (show 0 ≤ r * C by positivity)]

private theorem matrix_linear_le_lem_536 {u r l n h ν N L : ℝ} (hu : 1 ≤ u) (hr : r = 18 * u) (hl : l = 1488 * u) (hn : 0 ≤ n)
    (hL : 4 * L ≤ ν) (hν : r ≤ ν) (size : r * (r ^ 2 + n) * ν ≤ h) (hN : N ≤ (1 - 1 / u) * h) :
    (2 * (l + 61) + 1) * (h + ν) ≤
      (l - 228) * (3 * h - 20) - l * N - (n * (2 * (l + 61)) + l * r ^ 2) * L - 2 * r * (n * (2 * (l + 61))) := by
  have r₀ : 18 ≤ r := by linarith
  have h_step_hyp_23374 : 0 ≤ ν := by linarith
  have l₁ : l + 61 ≤ 87 * r := by linarith
  have b₀ : 0 ≤ r * n * ν := by positivity
  have b₁ : 0 ≤ r ^ 3 * ν := by positivity
  have b₂ : r ^ 3 * ν + r * n * ν ≤ h := by linarith
  have a₁ : l * N ≤ (l - 1488) * h := by
    have : l * ((1 - 1 / u) * h) = (l - 1488) * h := by
      rw [hl]
      field_simp
    exact (mul_le_mul_of_nonneg_left hN (by linarith)).trans this.le
  have a₂ : (n * (2 * (l + 61)) + l * r ^ 2) * L ≤ 44 * h := by
    have c₁ : n * (2 * (l + 61)) + l * r ^ 2 ≤ 174 * (r * n) + 87 * r ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left l₁ hn, mul_le_mul_of_nonneg_right (show l ≤ 87 * r by linarith) (sq_nonneg r)]
    have c₀ : 0 ≤ n * (2 * (l + 61)) + l * r ^ 2 := by
      have : 0 ≤ l := by linarith
      positivity
    have c₂ := mul_le_mul_of_nonneg_left (show L ≤ ν / 4 by linarith) c₀
    have c₃ := mul_le_mul_of_nonneg_right c₁ (show 0 ≤ ν / 4 by linarith)
    linarith
  have a₃ : 2 * r * (n * (2 * (l + 61))) ≤ 348 * h := by
    have c₁ := mul_le_mul_of_nonneg_left (show l + 61 ≤ 87 * ν by linarith) (show 0 ≤ r * n by positivity)
    linarith
  have a₄ : 324 * (r * ν) ≤ h := by
    have c₁ := mul_le_mul_of_nonneg_right (show 324 ≤ r ^ 2 by nlinarith) (show 0 ≤ r * ν by positivity)
    linarith
  have a₅ : (2 * (l + 61) + 1) * ν ≤ 175 * (r * ν) := by
    have c₁ := mul_le_mul_of_nonneg_right (show 2 * (l + 61) + 1 ≤ 175 * r by linarith) h_step_hyp_23374
    linarith
  have a₆ : 18 * r ≤ r * ν := by nlinarith
  linarith

theorem core_arithmetic_le_lem_6788 (t : ℕ) (F : Type) [Field F] [NumberField F] : (IsConvexMeasureLePred64 t : ℝ) ≤ idealFinrankLogDef_2 (order t) F := by
  have h₁ : IsConvexMeasureLePred64 t ≤ order t := by
    have := Nat.lt_pow_self (n := (computable_eq_lem_26 t + wittSubspaceDef_62 3 + 1) / 2) (show 1 < 4 by norm_num)
    have hl : computable_eq_lem_26 t = 1488 * (t + 1) := by
      show 6 * (t + 1) * (3 + 1) * (61 + 1) = _
      ring
    unfold order wittSubspaceDef_748 IsConvexMeasureLePred64 wittSubspaceDef_336
    omega
  have h₂ : (IsConvexMeasureLePred64 t : ℝ) ≤ (order t : ℝ) ^ 3 := by exact_mod_cast h₁.trans (Nat.le_self_pow three_ne_zero _)
  have h₃ : 0 ≤ discrFinrankLogDef_4 F := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
  have h₄ := Real.log_natCast_nonneg (finrank ℚ F)
  have h₅ : (0 : ℝ) ≤ (order t : ℝ) ^ 3 := by positivity
  have h₆ : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + discrFinrankLogDef_4 F := by nlinarith
  unfold idealFinrankLogDef_2
  nlinarith [mul_le_mul_of_nonneg_left h₆ h₅]

theorem core_arithmetic_prop_of_sum_lem_84 {P Q : Type} [Fintype Q] (t : ℕ) {S₀ S : Finset P} (sub : S ⊆ S₀) (o δ y : P → ℕ)
    (cls : P → WittSubspaceNs76 (IsConvexMeasureLePred64 t)) (μ : P → ℝ) (j : Q → Fin 3) (mult h_sum_hyp_164 : Q → ℝ) {d h ν N L : ℝ} (hμ : ∀ v, 0 ≤ μ v)
    (h_step_hyp_6248 : ∀ v, 0 ≤ mult v) (hd : ∑ v, mult v = d) (h_eventually_hyp_130 : ∀ v, 0 ≤ h_sum_hyp_164 v)
    (abs_le_lem_984 : ∀ v ∈ S, (cls v).e = o v ∧ y v = 1 ∨ (cls v).e = IsConvexMeasureLePred64 t ∧ y v = o v / IsConvexMeasureLePred64 t ∧ IsConvexMeasureLePred64 t ^ 2 ≤ o v)
    (dropped : ∀ v ∈ S₀, v ∉ S → o v ≤ IsConvexMeasureLePred64 t ^ 2 * δ v)
    (lower : d * (3 * h - 20) ≤ ∑ v ∈ S₀, o v * μ v + ∑ v, mult v * h_sum_hyp_164 v)
    (upper : ∑ v ∈ S₀, o v * μ v + ∑ v, mult v * h_sum_hyp_164 v ≤ d * (3 * (h + ν)))
    (sum_mem_of_ideal_lem_10 : ∑ v ∈ S₀, μ v ≤ d * N) (abelian_heights_lt_lem_46 : ∑ v ∈ S₀, δ v * μ v ≤ d * L) (hL : 4 * L ≤ ν) (hν : (IsConvexMeasureLePred64 t : ℝ) ≤ ν)
    (size : artin_galois_eq_lem_56 t * ν ≤ h) (hN : N ≤ (1 - 1 / (t + 1)) * h) :
    let g : WittSubspaceNs76 (IsConvexMeasureLePred64 t) → ℕ := fun f => f.wittSubspaceDef_534 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t))
    let C : ℕ := wittSubspaceDef_902 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t))
    let V : Q → ℝ := fun v => g (j v, none) * h_sum_hyp_164 v / IsConvexMeasureLePred64 t - 2 * IsConvexMeasureLePred64 t * C
    ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * μ v + ∑ v, mult v * |V v| ≤ d * ((degree_2 t : ℝ) ^ 3 * (h + ν)) ∧
      d * (((IsCoeffNatDegTotDegLePred (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) : ℕ) + 4) * (h + ν)) ≤
        ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - (C * δ v : ℕ)) * μ v + ∑ v, mult v * V v := by
  classical
  intro g C V
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = t + 1 := ⟨_, rfl⟩
  have u₁ : 1 ≤ u := hu ▸ le_add_of_nonneg_left (Nat.cast_nonneg t)
  have r₁ : 1 ≤ IsConvexMeasureLePred64 t := by unfold IsConvexMeasureLePred64 wittSubspaceDef_336; omega
  have hr : (IsConvexMeasureLePred64 t : ℝ) = 18 * u := by rw [hu, IsConvexMeasureLePred64, wittSubspaceDef_336]; push_cast; ring
  have hl : (computable_eq_lem_26 t : ℝ) = 1488 * u := by
    rw [hu, show computable_eq_lem_26 t = 6 * (t + 1) * (3 + 1) * (61 + 1) from rfl]; push_cast; ring
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (wittSubspaceDef_748 3 (computable_eq_lem_26 t) : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = MatrixLinearNs1090 (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) := ⟨_, rfl⟩
  have n₁ : 1 ≤ n := hn ▸ le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h_step_hyp_63446 : T = 8 * n ^ 2 := by rw [hT, hn, MatrixLinearNs1090]; push_cast; ring
  have T₁ : n + 1 ≤ T := by nlinarith
  have h_le_hyp_8124 : 4 ≤ T := by nlinarith
  have hs : ((wittSubspaceDef_768 3 : ℕ) : ℝ) = 61 := by rw [show wittSubspaceDef_768 3 = 61 from rfl]; norm_num
  have hD : ((IsCoeffNatDegTotDegLePred (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) : ℕ) : ℝ) = T * (2 * (computable_eq_lem_26 t + 61)) := by
    rw [IsCoeffNatDegTotDegLePred, hT, ← hs]; push_cast; ring
  have hC : (C : ℝ) = T * (n * (2 * (computable_eq_lem_26 t + 61))) := by
    rw [show C = (wittSubspaceDef_748 3 (computable_eq_lem_26 t) + 1) * IsCoeffNatDegTotDegLePred (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) from rfl,
      Nat.cast_mul, hD, hn]
    push_cast; ring
  have hk : 20 * (IsConvexMeasureLePred64 t : ℝ) ^ 2 * C ≤ degree_2 t := by exact_mod_cast Nat.le_add_right _ _
  have h_eq_hyp_4880 : (artin_galois_eq_lem_56 t : ℝ) = IsConvexMeasureLePred64 t * (IsConvexMeasureLePred64 t ^ 2 + n) := by rw [artin_galois_eq_lem_56, order, hn]; push_cast; ring
  have hg : ∀ f, T * (((f.e : ℝ) - 1) * computable_eq_lem_26 t - 61 * f.e) - (f.e + n) ≤ g f ∧ (g f : ℝ) ≤ T * (f.e * computable_eq_lem_26 t) :=
    fun f => by rw [hT, hn, ← hs]; exact core_arithmetic_le_lem_5956 f _ _ _
  have hg' : ∀ v, T * (((IsConvexMeasureLePred64 t : ℝ) - 1) * computable_eq_lem_26 t - 61 * IsConvexMeasureLePred64 t) - (IsConvexMeasureLePred64 t + n) ≤ g (j v, none) ∧
      (g (j v, none) : ℝ) ≤ T * (IsConvexMeasureLePred64 t * computable_eq_lem_26 t) := fun v => hg (j v, none)
  have hV : ∀ v, V v = g (j v, none) * h_sum_hyp_164 v / IsConvexMeasureLePred64 t - 2 * IsConvexMeasureLePred64 t * C := fun _ => rfl
  have fin : ∀ v ∈ S, T * (computable_eq_lem_26 t - 228) * o v - T * computable_eq_lem_26 t ≤ ((g (cls v) * y v : ℕ) : ℝ) ∧
      ((g (cls v) * y v : ℕ) : ℝ) ≤ T * computable_eq_lem_26 t * o v := fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨lo, hi⟩ := hg (cls v)
    have l₀ : (0 : ℝ) ≤ T * computable_eq_lem_26 t := by positivity
    rw [Nat.cast_mul]
    rcases abs_le_lem_984 v core_arithmetic_eq_lem_15176 with ⟨he, hy⟩ | ⟨he, hy, ho⟩
    · have o₁ : (1 : ℝ) ≤ o v := by exact_mod_cast he ▸ abs_le_lem_1178 r₁ (cls v)
      rw [he] at lo hi
      rw [hy, Nat.cast_one, mul_one]
      exact ⟨core_arithmetic_le_lem_4220 (zero_le_one.trans n₁) T₁ o₁ lo, by linarith⟩
    · rw [he] at lo hi
      have a₁ : (IsConvexMeasureLePred64 t : ℝ) * y v ≤ o v := by exact_mod_cast hy ▸ Nat.mul_div_le _ _
      have a₂ : (o v : ℝ) ≤ IsConvexMeasureLePred64 t * y v + IsConvexMeasureLePred64 t := by
        exact_mod_cast hy ▸ (Nat.lt_mul_div_succ (o v) r₁).le.trans (Nat.mul_succ _ _).le
      have a₃ := core_arithmetic_le_lem_3226 (by linarith) T₁ (by linarith) (Nat.cast_nonneg _) (by linarith) (Nat.cast_nonneg _) a₁ a₂
        (by exact_mod_cast ho) lo
      have a₄ := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (y v))
      have a₅ := mul_le_mul_of_nonneg_left a₁ l₀
      exact ⟨by linarith, by linarith⟩
  have drop : ∀ v ∈ S₀, v ∉ S → (o v : ℝ) ≤ IsConvexMeasureLePred64 t ^ 2 * δ v := fun v core_arithmetic_eq_lem_15176 hv' => by exact_mod_cast dropped v core_arithmetic_eq_lem_15176 hv'
  rw [hD]
  rw [h_eq_hyp_4880] at size
  rw [← hu] at hN
  simp only [Nat.cast_mul C]
  clear_value V C g
  generalize (IsConvexMeasureLePred64 t : ℝ) = r at hr hk hg' hV drop hν size
  generalize (computable_eq_lem_26 t : ℝ) = l at hl hC hg' fin ⊢
  have r₀ : 0 < r := by linarith
  have l₀ : 228 ≤ l := by linarith
  have d₀ : 0 ≤ d := hd ▸ Finset.sum_nonneg fun v _ => h_step_hyp_6248 v
  have C₀ : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have CoreArithmeticNs1994 : 0 ≤ T * l := by positivity
  have inf : ∀ v, T * (l - 228) * h_sum_hyp_164 v - 2 * r * C ≤ V v ∧ |V v| ≤ T * l * h_sum_hyp_164 v + 2 * r * C := fun v =>
    hV v ▸ abs_le_lem_2068 (zero_le_one.trans n₁) T₁ (by linarith) l₀ (by linarith) (h_eventually_hyp_130 v) C₀ (hg' v).1 (hg' v).2
  have h_step_hyp_23374 : 0 ≤ ν := r₀.le.trans hν
  have h₀ : 0 ≤ h := le_trans (by positivity) size
  clear hg hg' hV hD h_eq_hyp_4880 h_step_hyp_63446 hT hn hs hu
  constructor
  · have s₁ : ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * μ v ≤ T * l * ∑ v ∈ S₀, o v * μ v := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun v _ _ =>
        mul_nonneg CoreArithmeticNs1994 (mul_nonneg (Nat.cast_nonneg _) (hμ v)))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (fin v core_arithmetic_eq_lem_15176).2 (hμ v)
    have s₂ : ∑ v, mult v * |V v| ≤ T * l * ∑ v, mult v * h_sum_hyp_164 v + 2 * r * C * d := by
      rw [← hd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by linarith [mul_le_mul_of_nonneg_left (inf v).2 (h_step_hyp_6248 v)]
    have s₃ := mul_le_mul_of_nonneg_left upper CoreArithmeticNs1994
    have c₁ : (degree_2 t : ℝ) ≤ (degree_2 t : ℝ) ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero _
    have c₂ := matrix_linear_le_lem_2 (θ := h + ν) (by linarith) (by linarith) (by linarith) n₁ hC (hk.trans c₁) (by linarith)
    linarith [mul_le_mul_of_nonneg_left c₂ d₀]
  · have α₀ : 0 ≤ T * (l - 228) := mul_nonneg (by linarith) (by linarith)
    have β₀ : 0 ≤ C + T * l * r ^ 2 := by positivity
    have s₁ : T * (l - 228) * ∑ v ∈ S₀, o v * μ v - T * l * ∑ v ∈ S₀, μ v - (C + T * l * r ^ 2) * ∑ v ∈ S₀, δ v * μ v ≤
        ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - C * δ v) * μ v := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sdiff sub]
      refine (add_le_add (Finset.sum_nonpos fun v core_arithmetic_eq_lem_15176 => ?_) (Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_)).trans (zero_add _).le
      · obtain ⟨core_arithmetic_eq_lem_15176, hv'⟩ := Finset.mem_sdiff.1 core_arithmetic_eq_lem_15176
        have a₁ := mul_le_mul_of_nonneg_left (drop v core_arithmetic_eq_lem_15176 hv') CoreArithmeticNs1994
        have a₂ : 0 ≤ T * o v := mul_nonneg (by linarith) (Nat.cast_nonneg _)
        have a₃ : (0 : ℝ) ≤ C * δ v := by positivity
        have a₄ : T * (l - 228) * o v - T * l - (C + T * l * r ^ 2) * δ v ≤ 0 := by linarith
        linarith [mul_nonpos_of_nonpos_of_nonneg a₄ (hμ v)]
      · have a₁ : 0 ≤ T * l * r ^ 2 * δ v * μ v := mul_nonneg (by positivity) (hμ v)
        linarith [mul_le_mul_of_nonneg_right (fin v core_arithmetic_eq_lem_15176).1 (hμ v)]
    have s₂ : T * (l - 228) * ∑ v, mult v * h_sum_hyp_164 v - 2 * r * C * d ≤ ∑ v, mult v * V v := by
      rw [← hd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => by linarith [mul_le_mul_of_nonneg_left (inf v).1 (h_step_hyp_6248 v)]
    have s₃ := mul_le_mul_of_nonneg_left lower α₀
    have s₄ := mul_le_mul_of_nonneg_left sum_mem_of_ideal_lem_10 CoreArithmeticNs1994
    have s₅ := mul_le_mul_of_nonneg_left abelian_heights_lt_lem_46 β₀
    have c₁ := mul_le_mul_of_nonneg_left (matrix_linear_le_lem_536 u₁ hr hl (by linarith) hL hν size hN) (show 0 ≤ T by linarith)
    have c₂ : (T * (2 * (l + 61)) + 4) * (h + ν) ≤
        T * (l - 228) * (3 * h - 20) - T * l * N - (C + T * l * r ^ 2) * L - 2 * r * C := by
      rw [hC]
      linarith [mul_le_mul_of_nonneg_right h_le_hyp_8124 (show 0 ≤ h + ν by linarith)]
    linarith [mul_le_mul_of_nonneg_left c₂ d₀]

end Arithmetic2.Flat.One.CoreArithmeticNs2672
