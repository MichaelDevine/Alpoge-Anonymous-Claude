module
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.Galois.GaloisNumberFieldFinsetDefs2
public import Proofs.Measure.MeasureIntegralGalois4
public import Proofs.General.ExpLogLe28
public import Proofs.NumberField.NumberFieldPrimeFilterLe
public import Proofs.General.ExpLogLe21
public import Proofs.Galois.GaloisNumberFieldExpLe9
public import Proofs.Galois.GaloisNumberFieldFinrankLe14
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Topology.EventuallyFilterLogLe11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure ExpLogFinsetStruct (w : AuxNs1686 L) (c c' aux_sym_9789 cH m : ℕ) (q₀ : Nat.Primes) where
  sc : AuxStruct286
  sc₁ : AuxStruct286
  g : aux_sym_6503
  Lp : ℕ
  ℓ : ℝ
  T' : ℝ
  Qs : Finset Nat.Primes
  N₀ : ℕ
  e : ℕ → ℕ
  v₁ : ℕ
  aux_sym_3147 : ℕ → ℕ
  aux_sym_9753 : ℕ
  n_eq : sc.n = 2 * m
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  fld_74 : N₀ = ∏ Q ∈ Qs, (Q : ℕ)
  fld_1219 : ∀ n, aux_sym_3147 n = w.m0 * N₀ * 2 ^ e n * v₁
  fld_713 : aux_sym_9753 = aux_sym_3147 (2 * m)
  fld_1226 : ∀ n, 0 < aux_sym_3147 n
  fld_106 : v₁ = ⌈sc.T ^ aux_sym_9789⌉₊
  fld_2973 : ∀ n ≤ 2 * m, sc.T ^ aux_sym_9789 * (q₀ : ℝ) ^ (((n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ 2 ^ e n
  aux_sym_3812 : ∀ n ≤ 2 * m, e n ≤ e (2 * m)
  fld_578 : ∀ n ≤ 2 * m,
    Real.log (w.m0 * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q₀ / (Fintype.card w.D : ℝ) + (2 * aux_sym_9789 + 3) * ℓ
  fld_1553 : c' ≤ m
  fld_2106 : 2 ≤ ℓ
  aux_sym_3345 : sc.Y ≤ 4 * sc.lo
  fld_111 : w.AuxNs3444 c' sc g
  aux_sym_5715 : w.aux_sym_9065 ≤ ℓ
  aux_sym_433 : Real.log sc.Y ≤ ℓ
  fld_2246 : ℓ ≤ m
  fld_1123 : ℓ ^ c ≤ m
  fld_1681 : g.η ≤ ((m : ℝ) ^ c')⁻¹
  fld_1398 : (m : ℝ) ^ c' ≤ Real.exp (Lp * g.η)
  exp_fld_14 : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  fld_403 : (m : ℝ) ^ c' ≤ sc.T
  fld_769 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ aux_sym_9753
  log_fld_24 : Real.log aux_sym_9753 ≤ m * ℓ ^ 2
  fld_1450 : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ aux_sym_3147 n ∧ Real.exp (ℓ ^ c) ≤ aux_sym_3147 n
  fld_2764 : w.AuxNs3444 aux_sym_9789 sc g
  fld_2507 : sc.T⁻¹ ≤ g.η
  fld_364 : (q₀ : ℕ) ∈ primeDef_167 L
  fld_2985 : (q₀ : ℝ) ≤ sc.T
  aux_sym_8480 : g.K ≤ 2 * Lp
  exp_fld_15 : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  exp_fld_12 : q₀ * (1 - 6 / (m : ℝ)) ≤ Real.exp (Lp * g.η) ∧ Real.exp (Lp * g.η) ≤ q₀ * (1 - 4 / (m : ℝ))
  fld_956 : ∀ Q ∈ Qs, aux_sym_8606 L Q
  fld_344 : ∀ Q ∈ Qs, ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 < Q ∧ (Q : ℝ) ≤ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2
  card_fld_3 : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w.D ≤ sc.T
  fld_2682 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (aux_sym_9789 * (2 * m + 2)) ≤ N₀
  card_fld : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ sc.T
  aux_sym_5563 : (m : ℝ) ^ (c' * aux_sym_9789) ≤ g.β
  aux_sym_5031 : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * Real.log aux_sym_9753 +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  exp_fld_6 : 2 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  fld_475 : sc.T ≤ T'
  fld_2441 : T'⁻¹ ≤ sc.e
  fld_2398 : w.AuxNs5751 cH sc g T'
  fld_2012 : (g.β * T') ^ cH ≤ sc.G
  fld_409 : sc.τ ≤ (T' ^ cH)⁻¹
  fld_1092 : g.β⁻¹ ≤ sc.τ
  fld_1411 : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ aux_sym_9753
  fld_1088 : ∀ n ≤ 2 * m, sc.Y * (g.β * T') ^ cH ≤ aux_sym_3147 n
  log_fld_48 : Real.log q₀ ≤ Lp * g.η + 7 / m
  fld_373 : g.η ≤ (m : ℝ)⁻¹
  aux_sym_4668 : Real.log sc.T ≤ ℓ
  log_fld_23 : Real.log (g.β * sc.T) ≤ ℓ
  exp_fld_10 : 2 ≤ Real.exp (Lp * g.η)
  fld_272 : 32 * c * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2

set_option maxHeartbeats 800000 in
theorem eventually_filter_le_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : galoisNumberFieldDef_2 L)
    (c c' aux_sym_9789 cH : ℕ) (hc : 1 ≤ c) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ B : ℕ, ∃ D : ℝ, ∀ᶠ m : ℕ in Filter.atTop, ∀ q₀ : Nat.Primes,
      (q₀ : ℕ) ∈ primeDef_167 L → (m : ℝ) ^ (2 * A - 1) ≤ q₀ → (q₀ : ℝ) ≤ (m : ℝ) ^ (2 * B) →
      ∃ (w : AuxNs1686 L) (P : ExpLogFinsetStruct w c c' aux_sym_9789 cH m q₀), P.ℓ ≤ D * Real.log m := by
  obtain ⟨aux_sym_5214, h_step_40507⟩ : ∃ n : ℕ, n = Module.finrank ℚ L := ⟨_, rfl⟩
  have aux_sym_1538 : 1 ≤ aux_sym_5214 := h_step_40507 ▸ Module.finrank_pos; obtain ⟨aux_sym_8546, h_step_10671⟩ : ∃ n : ℕ, n = c' + aux_sym_9789 + 1 := ⟨_, rfl⟩
  obtain ⟨h_step_27130, h_step_6508⟩ : ∃ n : ℕ, n = 4 * (aux_sym_8546 + 1) + aux_sym_8546 * cH + c' * aux_sym_9789 + c' + aux_sym_9789 := ⟨_, rfl⟩
  obtain ⟨W, h_step_2235⟩ : ∃ n : ℕ, n = (h_step_27130 + aux_sym_8546) * (c' + aux_sym_9789 + cH) := ⟨_, rfl⟩
  obtain ⟨aux_sym_3305, hBg⟩ : ∃ n : ℕ, n = W + h_step_27130 + c + c' + 5 := ⟨_, rfl⟩
  obtain ⟨h_step_54841, h_step_10824⟩ : ∃ n : ℕ, n = aux_sym_8546 * cH + aux_sym_8546 := ⟨_, rfl⟩
  obtain ⟨aux_sym_7014, aux_sym_10234⟩ : ∃ n : ℕ, n = h_step_54841 * (aux_sym_5214 + 1) := ⟨_, rfl⟩
  obtain ⟨aux_sym_2634, hz3⟩ : ∃ n : ℕ, n = h_step_54841 * (3 * aux_sym_5214) := ⟨_, rfl⟩
  obtain ⟨aux_sym_6603, h_step_10556⟩ : ∃ n : ℕ, n = h_step_54841 * (4 * aux_sym_5214 + 1) := ⟨_, rfl⟩
  have h_step_45696 : aux_sym_7014 ≤ aux_sym_6603 := by rw [aux_sym_10234, h_step_10556]; exact Nat.mul_le_mul_left _ (by omega)
  have h_step_50340 : aux_sym_2634 ≤ aux_sym_6603 := by rw [hz3, h_step_10556]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨h_step_48257, h_step_1369⟩ : ∃ n : ℕ, n = (aux_sym_3305 + aux_sym_8546) * 20 + aux_sym_6603 + 1 := ⟨_, rfl⟩
  have aux_sym_6200 : (h_step_27130 + 1) * c' ≤ W := by rw [h_step_2235]; exact Nat.mul_le_mul (by omega) (by omega)
  have aux_sym_4620 : (h_step_27130 + 1) * aux_sym_9789 ≤ W := by rw [h_step_2235]; exact Nat.mul_le_mul (by omega) (by omega)
  have h_step_44292 : (h_step_27130 + aux_sym_8546) * cH ≤ W := by rw [h_step_2235]; exact Nat.mul_le_mul (by omega) (by omega)
  have hA1 : 1 ≤ aux_sym_8546 := by omega
  obtain ⟨h_step_38951, C, aux_sym_9176, h_step_12496⟩ :=
    finrank_eventually_le_of_galois_lem_2 L (A := (h_step_48257 : ℝ)) (by exact_mod_cast (by omega : 0 < h_step_48257))
  obtain ⟨w, h_step_52511⟩ := hW C; obtain ⟨aux_sym_9070, hBt⟩ : ∃ n : ℕ, n = ⌈h_step_38951⌉₊ := ⟨_, rfl⟩
  obtain ⟨Z₀, h_step_50784⟩ := log_finset_le_of_number_field_lem L
  refine ⟨c + c' + 3, by omega, fun B => ?_⟩
  obtain ⟨aux_sym_1120, h_step_6004⟩ : ∃ n : ℕ, n = (4 * B + 5) * aux_sym_5214 + 2 * B + c + c' + 8 := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ n : ℕ, n = aux_sym_1120 * (h_step_27130 + 1) := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ n : ℕ, n = aux_sym_1120 * (aux_sym_9070 + 1 + W) := ⟨_, rfl⟩
  obtain ⟨aux_sym_10647, h_step_30864⟩ : ∃ n : ℕ, n = p1 + p2 + aux_sym_1120 + 4 * B + 2 * aux_sym_9789 + 20 := ⟨_, rfl⟩
  refine ⟨aux_sym_10647, ?_⟩
  have h_step_41367 : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ aux_sym_1120) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by omega : aux_sym_1120 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h_step_41367.eventually (h_step_12496 w h_step_52511), eventually_filter_le_lem_38 (aux_sym_10647 : ℝ) c,
    Filter.eventually_ge_atTop (200 + 8 * c + c' + aux_sym_5214 + ⌈w.aux_sym_9065 ^ 10⌉₊ + ⌈C⌉₊ + ⌈Z₀⌉₊ + 8 * w.m0 +
      ⌈Real.exp w.aux_sym_9065⌉₊)] with m hxm hlc hmN
  intro q₀ hsplit h_step_1242 h_step_20304
  have h_step_31074 : (200 : ℝ) ≤ m := by exact_mod_cast (by omega : 200 ≤ m)
  have h_step_48011 : 8 * (c : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * c ≤ m)
  have h_step_10467 : c' ≤ m := by omega
  have hdm : (aux_sym_5214 : ℝ) ≤ m := by exact_mod_cast (by omega : aux_sym_5214 ≤ m)
  have h_step_4273 : w.aux_sym_9065 ^ 10 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈w.aux_sym_9065 ^ 10⌉₊ ≤ m))
  have aux_sym_10051 : C ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C⌉₊ ≤ m))
  have h_step_28257 : Z₀ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Z₀⌉₊ ≤ m))
  have h_step_38547 : Real.exp w.aux_sym_9065 ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp w.aux_sym_9065⌉₊ ≤ m))
  have h_step_39196 : 8 * (w.m0 : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * w.m0 ≤ m)
  have hu1 : (1 : ℝ) ≤ m := by linarith only [h_step_31074]
  have hu0 : (0 : ℝ) < m := by linarith only [h_step_31074]
  have h_step_33229 : ∀ n : ℕ, (1 : ℝ) ≤ (m : ℝ) ^ n := fun n => one_le_pow₀ hu1
  have h_step_4220 : ∀ n : ℕ, (0 : ℝ) < (m : ℝ) ^ n := fun n => pow_pos hu0 n
  have h_step_18142 : ∀ i j : ℕ, i ≤ j → (m : ℝ) ^ i ≤ (m : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have h_step_12595 : 1 ≤ Real.log m := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9, h_step_31074])
  have h_step_14865 : (4 : ℝ) ≤ m := by linarith only [h_step_31074]
  have h_step_34174 : 4 * (m : ℝ) * m ≤ (m : ℝ) ^ 4 := ExpLogNs28.aux_le_lem_2889 h_step_14865
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (m : ℝ) ^ aux_sym_1120 := ⟨_, rfl⟩
  rw [← hT] at hxm
  have aux_sym_9572 : 1 ≤ T := by rw [hT]; exact h_step_33229 aux_sym_1120
  have aux_sym_4786 : 0 < T := by linarith only [aux_sym_9572]
  have h_step_24761 : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ aux_sym_9572 h
  have h_step_41466 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos aux_sym_4786 n
  have h_step_55376 : ∀ n : ℕ, 1 ≤ T ^ n := fun n => one_le_pow₀ aux_sym_9572
  have h_step_3958 : ∀ n : ℕ, n ≤ aux_sym_1120 → (m : ℝ) ^ n ≤ T := fun n h => by rw [hT]; exact h_step_18142 n aux_sym_1120 h
  have h_step_55653 : (m : ℝ) ≤ T := by have := h_step_3958 1 (by omega); rwa [pow_one] at this
  have h_step_45209 : 200 ≤ T := by linarith only [h_step_31074, h_step_55653]
  have h_step_27005 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := h_step_24761 1 n h; rwa [pow_one] at this
  have h_step_5110 : (m : ℝ) ^ 3 ≤ T := h_step_3958 3 (by omega); have h_step_48990 : (m : ℝ) ^ 4 ≤ T := h_step_3958 4 (by omega)
  have aux_sym_2439 : (0 : ℝ) < q₀ := by exact_mod_cast q₀.2.pos
  have h_step_8620 : (1 : ℝ) ≤ q₀ := by exact_mod_cast q₀.2.one_lt.le
  have h_step_38262 : (q₀ : ℝ) ≤ T := h_step_20304.trans (h_step_3958 _ (by omega))
  have h_step_40694 : (m : ℝ) ^ (c + c' + 4) ≤ ((q₀ : ℕ) : ℝ) := (h_step_18142 _ _ (by omega)).trans h_step_1242
  have h_step_31768 : 0 ≤ Real.log q₀ := Real.log_nonneg h_step_8620
  have h_step_9512 : Real.log q₀ ≤ ((2 * B : ℕ) : ℝ) * Real.log m := by
    have := Real.log_le_log aux_sym_2439 h_step_20304; rwa [Real.log_pow] at this
  have h_step_25915 : 50 * (m : ℝ) ^ (c' + 1) ≤ T := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (50 : ℝ) ≤ m) (h_step_4220 (c' + 1)).le
    have h2 : (m : ℝ) * (m : ℝ) ^ (c' + 1) = (m : ℝ) ^ (c' + 2) := by ring
    have h3 := h_step_3958 (c' + 2) (by omega)
    linarith only [h1, h2, h3]
  obtain ⟨η, Lp, K, h_step_25833, h_step_5704, h_step_49961, h_step_2896, h_step_39700, h_step_33581, h_step_18870, h_step_714, h_step_20532, h_step_36179, h_step_55032, hKL, htop, h_step_38017,
    h_step_52823⟩ := exp_log_le_lem_55 c c' h_step_31074 h_step_25915 h_step_40694
  have h_step_4308 : 0 < Real.exp (Lp * η) := Real.exp_pos _
  have h_step_12015 : Real.exp (Lp * η) ≤ q₀ :=
    h_step_714.trans (mul_le_of_le_one_right aux_sym_2439.le (by have h := one_div_pos.2 aux_sym_4786; linarith only [h]))
  have h_step_25955 : Real.exp (Lp * η) ≤ T := h_step_12015.trans h_step_38262
  have aux_sym_2947 : Real.exp (Lp * η) ≤ 2 * (m : ℝ) ^ (2 * B) := by linarith only [h_step_12015, h_step_20304, h_step_4220 (2 * B)]
  obtain ⟨h_step_41230, h_step_2236⟩ := ExpLogNs28.le_of_log_lem_50 (E := Real.exp (K * η)) (K := (K : ℝ)) h_step_31074 aux_sym_2439 h_step_20304
    (h_step_3958 _ (by omega)) (h_step_3958 _ (by omega)) h_step_38017 h_step_52823
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (aux_sym_10647 : ℝ) * Real.log m := ⟨_, rfl⟩
  have h_step_29045 : ∀ N : ℕ, N ≤ aux_sym_10647 → (N : ℝ) * Real.log m ≤ ℓ := fun N h => by
    rw [hℓ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith only [h_step_12595])
  have h_step_49588 : ∀ N : ℕ, N ≤ aux_sym_10647 → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg N) h_step_12595).trans (h_step_29045 N h)
  have h_step_44469 : 2 ≤ ℓ := by have := h_step_49588 2 (by omega); push_cast at this; linarith only [this]
  have h_step_47870 : 1 ≤ ℓ := by linarith only [h_step_44469]
  have h_step_6812 : 0 ≤ ℓ := by linarith only [h_step_47870]
  have h_step_1867 : ℓ ^ c ≤ m := by rw [hℓ]; exact hlc
  have h_step_24648 : ℓ ≤ ℓ ^ c := le_self_pow₀ h_step_47870 (by omega); have h_step_7696 : ℓ ≤ m := h_step_24648.trans h_step_1867
  have h_step_1156 : (2 * aux_sym_9789 + 11 : ℝ) ≤ ℓ := by
    have := h_step_49588 (2 * aux_sym_9789 + 11) (by omega); push_cast at this; linarith only [this]
  have h_step_51481 : Real.log m ≤ ℓ := by have := h_step_29045 1 (by omega); rwa [Nat.cast_one, one_mul] at this
  have h_step_8293 : Real.log q₀ ≤ ℓ := h_step_9512.trans (h_step_29045 _ (by omega))
  have h_step_7567 : ∀ j : ℕ, aux_sym_1120 * j ≤ aux_sym_10647 → Real.log (T ^ j) ≤ ℓ := fun j hj => by
    rw [hT, ← pow_mul, Real.log_pow]; exact h_step_29045 _ hj
  have h_step_8625 : Real.log T ≤ ℓ := by have := h_step_7567 1 (by omega); rwa [pow_one] at this
  have h_step_56032 : Real.log (T ^ h_step_27130 * T) ≤ ℓ := by rw [← pow_succ]; exact h_step_7567 _ (by omega)
  have h_step_48406 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := ExpLogNs28.aux_le_lem_8391 h_step_6812 h_step_7696
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = (T ^ h_step_54841)⁻¹ := ⟨_, rfl⟩
  have hζ1 : ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (h_step_55376 h_step_54841)
  have h_step_53762 : T ^ (-((h_step_48257 : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [hζ, ← h_step_40507]; exact ExpLogNs28.aux_le_lem_7693 aux_sym_9572 aux_sym_1538 (by omega)
  obtain ⟨w', ω, aux_sym_9424, h_step_26303, h_step_31237, h_step_35194, h_step_54713, h_step_23028, h_step_27448, h_step_28351, hΛ⟩ := hxm ζ h_step_53762 hζ1
  rw [Real.rpow_natCast] at h_step_54713
  rw [← h_step_40507] at hΛ
  have hYW : T ^ W ≤ (aux_sym_9424 : ℝ) := (h_step_24761 W h_step_48257 (by omega)).trans h_step_54713; have h_step_29289 : 1 ≤ T ^ W := h_step_55376 W
  have h_step_5522 : (1 : ℝ) ≤ aux_sym_9424 := h_step_29289.trans hYW
  obtain ⟨h_step_47660, h_step_30399, h_step_56092⟩ := ExpLogNs28.aux_le_lem_5255 (W := W) (aux_sym_9070 := aux_sym_9070) (by linarith only [h_step_45209]) h_step_5522 h_step_23028
    (by rw [hBt]; exact Nat.le_ceil h_step_38951)
  have h_step_9253 : (1 : ℝ) ≤ 2 * aux_sym_9424 := by linarith only [h_step_5522]
  have h_step_20436 : Real.log (2 * (aux_sym_9424 : ℝ) * T ^ W) ≤ ℓ :=
    (Real.log_le_log h_step_47660 h_step_30399).trans (h_step_7567 _ (by omega))
  have h_step_8188 : Real.log (2 * (aux_sym_9424 : ℝ)) ≤ ℓ :=
    (Real.log_le_log (by linarith only [h_step_9253]) h_step_56092).trans h_step_20436
  have h_step_10355 : T ^ ((aux_sym_3305 + aux_sym_8546) * 20) ≤ ω.Λ := by
    rw [hζ, inv_pow, ← pow_mul, ← aux_sym_10234] at hΛ
    exact ExpLogNs28.aux_sym_4994 aux_sym_9572 aux_sym_9176 (aux_sym_10051.trans h_step_55653) (by omega) h_step_54713 hΛ
  have h_step_56121 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (aux_sym_9424 : ℝ)) ≤ T := by
    push_cast; exact ExpLogNs28.aux_le_lem_8502 (by linarith only [h_step_31074]) (h_step_8188.trans h_step_7696) h_step_5110
  have h_step_33276 : T ^ W ≤ T ^ aux_sym_3305 := h_step_24761 _ _ (by omega)
  have h_step_24800 : T ^ W ≤ ω.Λ := (h_step_24761 _ _ (by omega)).trans h_step_10355
  have h_step_45000 : w'.aux_sym_9065 ^ 10 ≤ T := by rw [h_step_31237]; exact h_step_4273.trans h_step_55653
  rw [hζ] at h_step_27448
  obtain ⟨sc, sc₁, g, h_step_52853, h_step_35295, h_step_54245, h_step_3586, h_step_31049, h_step_20654, h_step_19086, h_step_30931, h_step_31824, h_step_40022, h_step_53592, h_step_17385, h_step_7975, h_step_33630,
    h_step_25026, h_step_42335, h_step_17464, h_step_27380, h_step_18697, h_step_10817, h_step_4520⟩ := GaloisNumberFieldNs92.le_of_galois_number_field_lem_3 (h_step_27130 := h_step_27130) (aux_sym_3305 := aux_sym_3305) (W := W) (h_step_54841 := h_step_54841) w' ω h_step_45209 hA1
    (by omega) (by omega) (by omega) (by omega : 1 ≤ m) h_step_28351 h_step_56121
    (by linarith only [h_step_8188, h_step_7696, h_step_55653]) h_step_10355 h_step_25833 h_step_5704 h_step_2236 h_step_41230 hYW h_step_24800 h_step_27448 h_step_45000
  have hP1 : (T ^ h_step_27130 * T) ^ c' ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_step_24761 _ _ aux_sym_6200
  have hP2 : (T ^ h_step_27130 * T) ^ aux_sym_9789 ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_step_24761 _ _ aux_sym_4620
  have h_step_9506 : (T ^ h_step_27130 * T ^ aux_sym_8546) ^ cH ≤ T ^ W := by rw [← pow_add, ← pow_mul]; exact h_step_24761 _ _ h_step_44292
  have h_step_8167 : T ≤ T ^ aux_sym_8546 := h_step_27005 aux_sym_8546 hA1
  have h_step_14758 : (T ^ aux_sym_8546) ^ cH ≤ T ^ h_step_27130 := by rw [← pow_mul]; exact h_step_24761 _ _ (by omega)
  have h_step_50104 : w'.AuxNs5751 cH sc g (T ^ aux_sym_8546) :=
    h_step_10817 cH (T ^ aux_sym_8546) h_step_8167 h_step_14758 h_step_9506
      (by rw [← pow_mul]; exact inv_anti₀ (h_step_41466 _) (h_step_24761 _ _ (by omega)))
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : ℝ, Z = ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨h_step_49947, h_step_21280⟩ := ExpLogNs28.aux_le_lem_6786 h_step_14865 h_step_8620 h_step_20304
  rw [← aux_sym_5944] at h_step_49947 h_step_21280
  have h_step_38147 : (m : ℝ) ≤ Z := by
    have := h_step_18142 1 4 (by omega); rw [pow_one] at this; exact this.trans h_step_49947
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (2 * (aux_sym_9424 : ℝ) * T ^ W) ^ (2 * m + 2) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_step_9253 h_step_29289)
  have h_step_19400 : Real.log X ≤ (2 * m + 2) * ℓ := by
    rw [hX, Real.log_pow]; push_cast
    exact mul_le_mul_of_nonneg_left h_step_20436 (by positivity)
  have h_step_51102 : Real.log X ≤ Z := ExpLogNs28.aux_le_lem_3053 h_step_14865 h_step_7696 h_step_19400 h_step_49947
  obtain ⟨Qs, hQs, h_step_34582, hNX⟩ := h_step_50784 Z X (h_step_28257.trans h_step_38147) hX1 h_step_51102
  obtain ⟨N₀, hN₀⟩ : ∃ n : ℕ, n = ∏ Q ∈ Qs, (Q : ℕ) := ⟨_, rfl⟩
  rw [← hN₀] at h_step_34582 hNX
  have h_step_38419 : 0 < N₀ := by rw [hN₀]; exact Finset.prod_pos fun Q _ => Q.2.pos
  have h_step_35389 : (0 : ℝ) < N₀ := by exact_mod_cast h_step_38419
  obtain ⟨h_step_13230, h_step_29014, h_step_24989, aux_sym_4200⟩ :=
    ExpLogNs28.exp_le_lem_302 (N := (N₀ : ℝ)) aux_sym_9572 h_step_5522 (by rw [← hX]; exact h_step_34582)
  have h_step_28748 : Real.exp (ℓ ^ c) ≤ N₀ := aux_sym_4200 _ h_step_1867
  have hcard : (Fintype.card w'.D : ℝ) = aux_sym_5214 := by exact_mod_cast w'.finrank_card_eq_lem.trans h_step_40507.symm
  have h_step_32069 : (1 : ℝ) ≤ Fintype.card w'.D := by rw [hcard]; exact_mod_cast aux_sym_1538
  have h_step_55619 : (1 : ℝ) ≤ w'.m0 := by exact_mod_cast w'.fld_2853.fld_2322
  have h_step_31278 : Real.log (8 * (w'.m0 : ℝ)) ≤ ℓ :=
    (Real.log_le_log (by linarith only [h_step_55619]) (by rw [h_step_35194]; exact h_step_39196)).trans h_step_51481
  obtain ⟨e, v₁, aux_sym_3147, hv₁, h_step_290, h_step_16110, h_step_12282, h_step_32785, h_step_45476, h_step_20606, h_step_29616⟩ :=
    ExpLogNs28.log_le_lem_491 (a := aux_sym_9789) h_step_32069 aux_sym_9572 h_step_8620 w'.fld_2853.fld_2322 h_step_38419 h_step_31278 h_step_8625
  obtain ⟨aux_sym_9753, h_step_40234⟩ : ∃ n : ℕ, n = aux_sym_3147 (2 * m) := ⟨_, rfl⟩
  have h_step_17355 : (N₀ : ℝ) ≤ aux_sym_9753 := by rw [h_step_40234]; exact h_step_20606 _
  have h_step_54082 : (1 : ℝ) ≤ aux_sym_9753 := (by exact_mod_cast h_step_38419 : (1 : ℝ) ≤ N₀).trans h_step_17355
  have h_step_49680 : Real.log aux_sym_9753 ≤ m * ℓ ^ 2 := by
    have aux_sym_10642 : (0 : ℝ) < v₁ := by rw [hv₁]; exact_mod_cast Nat.ceil_pos.2 (h_step_41466 aux_sym_9789)
    have h_step_3163 : (0 : ℝ) < (w'.m0 : ℝ) * 2 ^ e (2 * m) * v₁ :=
      mul_pos (mul_pos (by linarith only [h_step_55619]) (by positivity)) aux_sym_10642
    have h3 := h_step_45476 (2 * m)
    push_cast at h3
    rw [h_step_40234, h_step_29616]
    exact ExpLogNs28.log_le_lem_802 h_step_35389 h_step_3163 (by linarith only [h_step_49947, h_step_4220 4]) hX1 h_step_32069 hNX h_step_21280
      (by rw [Real.log_pow]; exact h_step_29045 _ (by omega)) h_step_19400 h_step_31768 h_step_8293 hu1 h3 h_step_1156
  have h_step_50462 : 0 ≤ Real.log aux_sym_9753 := Real.log_nonneg h_step_54082
  have h_step_53870 : Real.log aux_sym_9753 ≤ T := (h_step_49680.trans h_step_48406).trans h_step_5110
  have h_step_52855 : (Fintype.card w'.D : ℝ) * (m * ℓ ^ 2) ≤ T := by
    rw [hcard]
    have h1 := mul_le_mul hdm h_step_48406 (by positivity) hu0.le
    have h2 : (m : ℝ) * (m : ℝ) ^ 3 = (m : ℝ) ^ 4 := by ring
    linarith only [h1, h2, h_step_48990]
  have h_step_10079 : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w'.D ≤ T := by
    rw [← aux_sym_5944, w'.finrank_card_eq_lem, ← h_step_40507]
    calc (4 * Z) ^ aux_sym_5214 ≤ ((m : ℝ) ^ (4 * B + 5)) ^ aux_sym_5214 :=
          pow_le_pow_left₀ (by linarith only [h_step_49947, h_step_4220 4]) h_step_21280 aux_sym_5214
      _ = (m : ℝ) ^ ((4 * B + 5) * aux_sym_5214) := by rw [← pow_mul]
      _ ≤ T := h_step_3958 _ (by omega)
  have h_step_41320 : 32 * (c : ℝ) * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 := by
    rw [← aux_sym_5944]
    have := mul_le_mul_of_nonneg_right h_step_48011 hu0.le
    linarith only [this, h_step_34174, h_step_49947]
  have h_step_42609 : w.aux_sym_9065 ≤ ℓ := by
    calc w.aux_sym_9065 = Real.log (Real.exp w.aux_sym_9065) := (Real.log_exp _).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos _) h_step_38547
      _ ≤ ℓ := h_step_51481
  have h_step_16801 : ∀ j : ℕ, 0 ≤ (T ^ h_step_27130 * T) ^ j := fun j => (pow_pos (mul_pos (h_step_41466 h_step_27130) aux_sym_4786) j).le
  have h_step_42298 : 0 ≤ (T ^ h_step_27130 * T ^ aux_sym_8546) ^ cH := (pow_pos (mul_pos (h_step_41466 h_step_27130) (h_step_41466 aux_sym_8546)) cH).le
  refine ⟨w', {
      sc := sc, sc₁ := sc₁, g := g, Lp := Lp, ℓ := ℓ, T' := T ^ aux_sym_8546, Qs := Qs, N₀ := N₀, e := e,
      v₁ := v₁, aux_sym_3147 := aux_sym_3147, aux_sym_9753 := aux_sym_9753,
      n_eq := h_step_35295, n₁ := h_step_40022, ω₁ := h_step_31824.trans h_step_52853.symm, T₁ := h_step_53592.trans h_step_54245.symm,
      e₁ := h_step_17385.trans h_step_3586.symm, τ₁ := h_step_7975.trans h_step_31049.symm, G₁ := h_step_33630.trans h_step_20654.symm,
      lo₁ := h_step_25026.trans h_step_19086.symm, Y₁ := h_step_42335.trans h_step_30931.symm,
      fld_74 := hN₀, fld_1219 := h_step_290, fld_713 := h_step_40234, fld_1226 := h_step_16110, fld_106 := by rw [h_step_54245]; exact hv₁,
      fld_2973 := fun n _ => by rw [h_step_54245]; exact h_step_12282 n, aux_sym_3812 := fun n hn => h_step_32785 hn,
      fld_578 := fun n _ => h_step_45476 n, fld_1553 := h_step_10467, fld_2106 := h_step_44469,
      aux_sym_3345 := by rw [h_step_30931, h_step_19086]; linarith only [h_step_5522], fld_111 := h_step_4520 c' (by omega) hP1,
      aux_sym_5715 := by rw [h_step_31237]; exact h_step_42609, aux_sym_433 := by rw [h_step_30931]; exact h_step_8188, fld_2246 := h_step_7696, fld_1123 := h_step_1867,
      fld_1681 := by rw [h_step_27380]; exact h_step_49961, fld_1398 := by rw [h_step_27380]; exact h_step_36179,
      exp_fld_14 := by
        rw [h_step_17464, h_step_27380, h_step_18697]
        calc 4 * ((m : ℝ) ^ 2 * (T ^ h_step_27130 * Real.exp (Lp * η) * (m : ℝ) ^ c)) =
              T ^ h_step_27130 * (4 * (m : ℝ) ^ (c + 2) * Real.exp (Lp * η)) := by ring
          _ ≤ T ^ h_step_27130 * Real.exp (K * η) := mul_le_mul_of_nonneg_left htop (h_step_41466 h_step_27130).le,
      fld_403 := by rw [h_step_54245]; exact h_step_3958 c' (by omega),
      fld_769 := by rw [h_step_30931, h_step_17464, h_step_54245]; exact (h_step_29014 _ (h_step_16801 c') hP1).trans h_step_17355, log_fld_24 := h_step_49680,
      fld_1450 := fun n _ => by
        rw [h_step_30931, h_step_17464, h_step_54245]
        exact ⟨(h_step_24989 _ (h_step_16801 c') hP1).trans (h_step_20606 n), h_step_28748.trans (h_step_20606 n)⟩,
      fld_2764 := h_step_4520 aux_sym_9789 (by omega) hP2, fld_2507 := by rw [h_step_54245, h_step_27380]; exact h_step_39700, fld_364 := hsplit,
      fld_2985 := by rw [h_step_54245]; exact h_step_38262, aux_sym_8480 := by rw [h_step_18697]; exact hKL, exp_fld_15 := by rw [h_step_27380, h_step_54245]; exact h_step_714,
      exp_fld_12 := by rw [h_step_27380]; exact ⟨h_step_33581, h_step_18870⟩, fld_956 := fun Q hQ => (hQs Q hQ).1,
      fld_344 := fun Q hQ => by rw [← aux_sym_5944]; exact ⟨(hQs Q hQ).2.1, (hQs Q hQ).2.2⟩,
      card_fld_3 := by rw [h_step_54245]; exact h_step_10079,
      fld_2682 := by
        rw [h_step_30931, h_step_17464, h_step_54245, pow_mul (T ^ h_step_27130 * T) aux_sym_9789]
        exact h_step_13230 _ (pow_nonneg (h_step_16801 aux_sym_9789) _) (pow_le_pow_left₀ (h_step_16801 aux_sym_9789) hP2 _),
      card_fld := by rw [h_step_54245]; exact h_step_52855,
      aux_sym_5563 := by
        rw [h_step_17464]; exact (pow_le_pow_left₀ hu0.le h_step_55653 _).trans (h_step_24761 _ _ (by omega)),
      aux_sym_5031 := by
        rw [h_step_17464, h_step_27380, h_step_20654]
        exact (aux_le_lem_8972 hu0.le h_step_55653 (by linarith only [h_step_45209]) h_step_4308.le h_step_25955 h_step_50462 h_step_53870 h_step_6812
          (h_step_1867.trans h_step_55653)).trans (h_step_24761 _ aux_sym_3305 (by omega)),
      depth_le := by
        rw [h_step_17464, h_step_27380, h_step_54245]
        exact aux_le_lem_2447 (a := 2 * B) (by have h := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith only [h_step_48011, h]) hu0 (h_step_41466 h_step_27130).le h_step_4308.le aux_sym_2947 (h_step_3958 _ (by omega)),
      exp_fld_6 := by
        rw [h_step_17464, h_step_27380, h_step_54245]
        exact ExpLogNs28.aux_le_lem_449 h_step_14865 (h_step_41466 h_step_27130).le h_step_4308.le aux_sym_2947 (h_step_3958 _ (by omega)),
      fld_475 := by rw [h_step_54245]; exact h_step_8167, fld_2441 := by rw [h_step_3586], fld_2398 := h_step_50104,
      fld_2012 := by rw [h_step_17464, h_step_20654]; exact h_step_9506.trans h_step_33276,
      fld_409 := by rw [h_step_31049]; exact inv_anti₀ (pow_pos (h_step_41466 aux_sym_8546) cH) h_step_14758, fld_1092 := by rw [h_step_17464, h_step_31049],
      fld_1411 := by rw [h_step_30931, h_step_17464]; exact (h_step_29014 _ h_step_42298 h_step_9506).trans h_step_17355,
      fld_1088 := fun n _ => by rw [h_step_30931, h_step_17464]; exact (h_step_24989 _ h_step_42298 h_step_9506).trans (h_step_20606 n),
      log_fld_48 := by rw [h_step_27380]; exact h_step_20532, fld_373 := by rw [h_step_27380]; exact h_step_2896,
      aux_sym_4668 := by rw [h_step_54245]; exact h_step_8625, log_fld_23 := by rw [h_step_17464, h_step_54245]; exact h_step_56032,
      exp_fld_10 := by rw [h_step_27380]; exact h_step_55032,
      fld_272 := h_step_41320 }, hℓ.le⟩

end aux_sym_9833.Field.AuxNs305
