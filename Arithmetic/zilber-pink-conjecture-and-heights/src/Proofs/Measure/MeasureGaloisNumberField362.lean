module
public import Proofs.Measure.MeasureGaloisNumberField339
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Galois.GaloisNumberFieldAlgHomLe70
public import Proofs.Finset.LogFinsetCardNonempty2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_nnreal_lem_421 {g : aux_sym_6503} {T : ℝ} {a : ℕ → ℝ → ℝ≥0} (h : g.AuxNs4445 a) : (logDef_70 g T).AuxNs4445 a := by
  obtain ⟨h1, h2⟩ := h
  have aux_sym_9193 : ∀ {i j : ℕ} {μ : ℝ}, j < i → μ ∈ g.aux_sym_2084 i → μ ∉ g.aux_sym_2084 j := by
    intro i j μ hji hi hj
    obtain ⟨hi1, -⟩ := hi
    obtain ⟨-, hj2⟩ := hj
    have hle : g.β * Real.exp (((j : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hji) g.fld_2681.le)) g.fld_2271.le
    linarith
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i (lt_of_lt_of_le hi (Nat.le_add_right _ _))⟩
  by_cases h_step_47289 : i < g.K
  · exact h1 m i h_step_47289 μ hμ μ' hμ'
  · have z : ∀ ν ∈ g.aux_sym_2084 i, a m ν = 0 := fun ν hν => h2 m ν fun j hj => aux_sym_9193 (by omega) hν
    rw [z μ hμ, z μ' hμ']

set_option maxHeartbeats 800000 in
theorem alg_hom_log_le_lem_5 (hH : expNnrealDef_4 L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) :
    ∃ cH : ℕ, c₂ ≤ cH ∧ ∀ cF : ℕ, cH + 10 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
      ∀ (w : AuxNs1686 L) (sc sc₂ : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g → sc.T⁻¹ ≤ g.η →
        auxDef_13731 w sc sc₂ g c₂ cF →
        ∃ sc₁ : AuxStruct286, (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) ∧ sc₁.T = sc₂.T ∧
          sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧ sc.e ≤ sc₁.e ∧ sc.G ≤ sc₁.G ∧
          sc₂.T ^ 3 * sc₁.G ≤ sc₂.G ∧ Real.log (sc₁.G / sc₁.e) ≤ sc₂.T ∧
          ∀ (aux_sym_5829 : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], AuxNs5949 sc.n a →
            (logDef_70 g sc.T).AuxNs4445 a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ q →
            (Fintype.card w.D : ℝ) * Real.log q ≤ sc₂.T →
            ∃ J : w.AuxNs3805 sc₁ aux_sym_5829 q a, ∀ X, AuxNs2909 X → w.aux_sym_49 (J.Y X) (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := by
  obtain ⟨c, hc⟩ := hH (c₂ + 10)
  refine ⟨c + c₂, by omega, fun cF hcF => ⟨600 * (c + 2 * c₂ + 10) + 700, fun c' hc' w sc sc₂ g hR hη hI => ?_⟩⟩
  obtain ⟨⟨hω, hn, hlo, hY, aux_sym_10464⟩, -, ⟨-, h_step_52821, h_step_15918⟩, h_step_52825, h_step_20788, h_step_2433⟩ := hI
  obtain ⟨⟨⟨heR, -⟩, -, -, h_step_49283, h_step_38957, h_step_34540, h_step_54150, h_step_12496, h_step_52429⟩, -, h_step_28634, aux_sym_10160⟩ := hR
  obtain ⟨⟨-, hK2, h_step_813, -, h_step_21650, -⟩, -⟩ := h_step_2433
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_3905 : sc.T ≤ sc₂.T := by rw [aux_sym_10464]; exact le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_39943 : (100 : ℝ) ≤ sc₂.T := sc₂.aux_sym_5686
  have h_step_22415 : (1 : ℝ) ≤ sc₂.T := by linarith
  have h_step_55458 : (0 : ℝ) < sc₂.T := by linarith
  have h_step_38528 : ∀ k : ℕ, sc₂.T ^ k = sc.T ^ (30 * k) := fun k => by rw [aux_sym_10464, ← pow_mul]
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_8439 : (1 : ℝ) < g.β := (one_lt_pow₀ (by linarith) (by omega)).trans_le h_step_49283
  have h_step_45916 : (0 : ℝ) < g.β := g.fld_2271
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_47136 : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le h_step_10953 h_step_22415
  have h_step_54982 : (1 : ℝ) < g.β * sc₂.T := h_step_8439.trans_le (le_mul_of_one_le_right h_step_45916.le h_step_22415)
  have h_step_5640 : ∀ k : ℕ, (g.β * sc₂.T) ^ k ≤ (g.β * sc.T) ^ (30 * k) := fun k => by
    rw [pow_mul, aux_sym_10464]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 (by norm_num)) (by positivity)
  have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_10381]
  have he1 : sc.e ≤ (sc₂.T ^ (c₂ + 10))⁻¹ :=
    heR.trans (inv_anti₀ (by positivity) (by rw [h_step_38528]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)))
  have h_step_27734 : sc₂.T ≤ max sc.G (g.β * sc₂.T ^ (c + c₂)) :=
    le_max_of_le_right ((le_self_pow₀ h_step_22415 (by omega)).trans (le_mul_of_one_le_left (by positivity) h_step_10953))
  have h_step_7478 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 / sc₂.T := by
    rw [one_div]; exact inv_anti₀ h_step_55458 (le_self_pow₀ h_step_22415 (by omega))
  have hτ_le : sc₂.τ ≤ ((sc₂.T ^ (c₂ + 10))⁻¹ / sc₂.T) ^ 4 := by
    have h4 : ((sc₂.T ^ (c₂ + 10))⁻¹ / sc₂.T) ^ 4 = (sc₂.T ^ (4 * c₂ + 44))⁻¹ := by
      field_simp; ring
    rw [h4]; exact h_step_15918
  have h_step_54253 : (max sc.G (g.β * sc₂.T ^ (c + c₂)) / (sc₂.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G (g.β * sc₂.T ^ (c + c₂)) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have hb : g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10) ≤ (g.β * sc₂.T) ^ (c + 2 * c₂ + 10) := by
        have : g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10) = g.β * sc₂.T ^ (c + 2 * c₂ + 10) := by ring
        rw [this, mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 (by omega)) (by positivity)
      calc (g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10)) ^ 20 ≤ ((g.β * sc₂.T) ^ (c + 2 * c₂ + 10)) ^ 20 :=
            pow_le_pow_left₀ (by positivity) hb 20
        _ ≤ ((g.β * sc.T) ^ (30 * (c + 2 * c₂ + 10))) ^ 20 := pow_le_pow_left₀ (by positivity) (h_step_5640 _) 20
        _ = (g.β * sc.T) ^ (600 * (c + 2 * c₂ + 10)) := by rw [← pow_mul]; ring_nf
        _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_step_17974 (by omega)
        _ ≤ sc.ω.Λ := h_step_34540
    · rw [max_eq_left h]
      calc (sc.G / (sc₂.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ (sc.G / sc.e) ^ 20 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left h_step_41509 sc.aux_sym_1729 he1) 20
        _ ≤ sc.ω.Λ := sc.fld_1990
  obtain ⟨sc₁, h_step_31824, h_step_40022, h_step_25026, h_step_42335, h_step_53592, h_step_7975, h_step_17385, h_step_33630⟩ : ∃ sc₁ : AuxStruct286, sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧
      sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧
      sc₁.G = max sc.G (g.β * sc₂.T ^ (c + c₂)) :=
    ⟨{ ω := sc.ω, n := sc.n, T := sc₂.T, e := (sc₂.T ^ (c₂ + 10))⁻¹, τ := sc₂.τ,
       G := max sc.G (g.β * sc₂.T ^ (c + c₂)), lo := sc.lo, Y := sc.Y, aux_sym_7862 := sc.aux_sym_7862,
       aux_sym_1418 := sc.aux_sym_1418, log_fld_46 := sc.log_fld_46.trans h_step_3905, aux_sym_5686 := h_step_39943, aux_sym_10381 := h_step_27734,
       aux_sym_1729 := by positivity, aux_sym_2272 := h_step_7478, aux_sym_3445 := sc₂.aux_sym_3445, fld_2523 := hτ_le, fld_1990 := h_step_54253 },
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨sc₁, ⟨h_step_31824, h_step_40022, h_step_25026, h_step_42335⟩, h_step_53592, h_step_7975, h_step_17385, by rw [h_step_17385]; exact he1, by rw [h_step_33630]; exact le_max_left _ _,
    ?_, ?_, ?_⟩
  · rw [h_step_33630, mul_max_of_nonneg _ _ (by positivity)]
    refine max_le ?_ ?_
    · calc sc₂.T ^ 3 * sc.G ≤ sc₂.T ^ 10 * sc.G :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_step_22415 (by norm_num)) h_step_41509
        _ ≤ sc₂.G := h_step_52825
    · calc sc₂.T ^ 3 * (g.β * sc₂.T ^ (c + c₂)) = g.β * sc₂.T ^ (c + c₂ + 3) := by ring
        _ ≤ g.β ^ cF * sc₂.T ^ cF :=
            mul_le_mul (le_self_pow₀ h_step_10953 (by omega)) (pow_le_pow_right₀ h_step_22415 (by omega)) (by positivity)
              (by positivity)
        _ = (g.β * sc₂.T) ^ cF := (mul_pow _ _ _).symm
        _ ≤ sc₂.G := h_step_20788
  · have := AuxStruct286.log_le_lem_726 sc₁
    rwa [h_step_53592] at this
  intro aux_sym_5829 a q _ ha h_step_23016 hle aux_sym_903 hq
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have hc1 : 1 ≤ w.aux_sym_9065 := aux_sym_1538.trans hdc
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ sc₂.T :=
    hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans (aux_sym_10160.trans h_step_3905))
  have aux_sym_2439 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_step_31768 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_step_7959 : Real.log q ≤ sc₂.T := le_trans (le_mul_of_one_le_left h_step_31768 aux_sym_1538) hq
  have h_step_33655 : 0 ≤ sc.Y := by linarith [AuxStruct286.aux_le_lem_6323 sc]
  have hq' : (q : ℝ) ≤ Real.exp sc₁.T := by rw [h_step_53592]; exact (Real.log_le_iff_le_exp aux_sym_2439).1 h_step_7959
  have h_step_9610 : sc₁.Y ^ sc₁.n * ((logDef_70 g sc.T).β * sc₁.T) ^ c ≤ q := by
    rw [h_step_42335, h_step_40022, h_step_53592]
    show sc.Y ^ sc.n * (g.β * sc₂.T) ^ c ≤ q
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_47136 (by omega)) (pow_nonneg h_step_33655 _)) aux_sym_903
  have h_step_10059 : sc₂.T ^ c ≤ sc.T ^ c' := by rw [h_step_38528]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have hζ : (sc.T ^ c')⁻¹ ≤ (sc₂.T ^ c)⁻¹ := inv_anti₀ (by positivity) h_step_10059
  have hW : w.AuxNs5751 c sc₁ (logDef_70 g sc.T) sc₁.T := by
    simp only [AuxNs1686.AuxNs5751, aux_sym_4585, h_step_53592, h_step_25026, h_step_31824, h_step_42335]
    refine ⟨⟨hK2, h_step_813, h_step_10059.trans h_step_49283, (h_step_5640 c).trans ((pow_le_pow_right₀ h_step_17974 (by omega)).trans h_step_38957),
      (h_step_5640 c).trans ((pow_le_pow_right₀ h_step_17974 (by omega)).trans h_step_34540), h_step_54150, ?_, h_step_52429⟩,
      AuxNs1686.AuxNs1736.mono w hζ h_step_28634, aux_sym_10160.trans h_step_3905⟩
    intro P hP
    obtain ⟨h1, h2⟩ := h_step_12496 P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  obtain ⟨ζ⟩ := hc w aux_sym_5829 sc₁ (logDef_70 g sc.T) hW a q (by rw [h_step_40022]; exact ha) h_step_23016 hle h_step_9610 hq'
  have he : (sc₁.T ^ (c₂ + 10))⁻¹ ≤ sc₁.e := le_of_eq (by rw [h_step_53592, h_step_17385])
  have hτ : sc₁.τ ≤ (sc₁.T ^ (4 * (c₂ + 10) + 4))⁻¹ := by
    rw [h_step_7975, h_step_53592, show 4 * (c₂ + 10) + 4 = 4 * c₂ + 44 by ring]; exact h_step_15918
  have h_step_13241 : sc₂.T ^ c ≤ g.β * sc₂.T ^ (c + c₂) :=
    (pow_le_pow_right₀ h_step_22415 (by omega)).trans (le_mul_of_one_le_left (by positivity) h_step_10953)
  obtain ⟨h_step_19323, h_step_6134⟩ := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxStruct96.mono w ζ (R' := sc₁.G) (B' := sc₁.G) (e' := sc₁.e) (τ' := sc₁.τ)
    (ε' := sc₁.e) (by rw [h_step_53592, h_step_33630]; exact le_max_of_le_right h_step_13241)
    (by rw [h_step_53592, h_step_33630]; exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h_step_22415 (by omega)) h_step_45916.le)) he hτ he
  obtain ⟨h_step_19682, h_step_30234⟩ := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxStruct96.mono w ζ (R' := sc₂.T ^ (c + c₂)) (B' := g.β * sc₂.T ^ (c + c₂))
    (e' := sc₁.e) (τ' := (sc₁.T ^ (4 * (c₂ + 10) + 4))⁻¹) (ε' := sc₁.e)
    (by rw [h_step_53592]; exact pow_le_pow_right₀ h_step_22415 (by omega))
    (by rw [h_step_53592]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_22415 (by omega)) h_step_45916.le) he le_rfl he
  have h_step_2198 : (g.β * sc₂.T) ^ c₂ ≤ sc.lo := by rw [← hlo]; exact h_step_21650
  have hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc₁.lo := by
    intro m μ hμ
    obtain ⟨i, hi, h_step_27829⟩ : ∃ i < (logDef_70 g sc.T).K, μ ∈ (logDef_70 g sc.T).aux_sym_2084 i := by
      by_contra aux_sym_8036
      push_neg at aux_sym_8036
      exact hμ (h_step_23016.2 m μ aux_sym_8036)
    obtain ⟨h_step_19882, h_step_33373⟩ := h_step_27829
    rw [h_step_25026]
    refine ⟨?_, ?_⟩
    · have e1 : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp (by have := g.fld_2681; positivity)
      calc (1 : ℝ) < g.β := h_step_8439
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right h_step_45916.le e1
        _ < μ := h_step_19882
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := h_step_33373
        _ ≤ g.β * sc₂.T := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_of_lt hi) g.fld_2681.le)).trans h_step_813) h_step_45916.le
        _ < (g.β * sc₂.T) ^ c₂ := lt_self_pow₀ h_step_54982 (by omega)
        _ ≤ sc.lo := h_step_2198
  have h_step_24901 : 10 * (Fintype.card w.D : ℝ) * sc₁.Y ^ sc₁.n ≤ sc₁.τ * q := by
    rw [h_step_42335, h_step_40022, h_step_7975]
    have h_step_42554 : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * sc₂.T) ^ (c + c₂) := by
      have h_step_54443 : 10 ≤ g.β * sc₂.T := by
        have := le_mul_of_one_le_left h_step_55458.le h_step_10953
        linarith
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * sc₂.T * g.β := by gcongr
        _ = 10 * (g.β * sc₂.T) := by ring
        _ ≤ (g.β * sc₂.T) * (g.β * sc₂.T) := mul_le_mul_of_nonneg_right h_step_54443 (by positivity)
        _ = (g.β * sc₂.T) ^ 2 := by ring
        _ ≤ (g.β * sc₂.T) ^ (c + c₂) := pow_le_pow_right₀ h_step_47136 (by omega)
    calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * sc₂.T) ^ (c + c₂) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc₂.T) ^ (c + c₂)) := by ring
      _ ≤ sc₂.τ * q := mul_le_mul h_step_52821 aux_sym_903 (by positivity) sc₂.aux_sym_3445.le
  refine ⟨{ toAuxStruct96 := h_step_19323, aux_sym_1790 := by rw [h_step_31824]; exact aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs1736.aux_sym_1790 w h_step_28634,
            aux_sym_3831 := by rw [h_step_40022]; exact ha, le_one := hle, supp := hsupp, «hat» := h_step_24901,
            log_fld_15 := by rw [h_step_53592]; exact hq }, fun X hX => ?_⟩
  show w.aux_sym_49 (h_step_19323.Y X) (sc₂.T ^ (c + c₂)) (g.β * sc₂.T ^ (c + c₂)) sc₁.e
  rw [h_step_6134, ← h_step_30234]
  exact h_step_19682.approx X hX

end aux_sym_9833.Field.AuxNs305.AuxNs6869
