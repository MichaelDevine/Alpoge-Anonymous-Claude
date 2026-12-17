module

public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.Finset.ExpLogNnreal10
public import Proofs.Galois.GaloisNumberFieldFinsetDefs
public import Proofs.Measure.MeasureGaloisNumberFieldNonempty2
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Galois.GaloisNumberFieldFinrankLe9
public import Proofs.Measure.MeasureGaloisNumberFieldLe302

@[expose] public section

namespace aux_sym_10207.AuxNs404

open aux_sym_9833 aux_sym_9833.Field.AuxNs305

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem eventually_filter_le_lem_117 (w₀ : AuxNs1686 L) (c c' : ℕ) (hc : 2 ≤ c) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∃ (w : AuxNs1686 L) (sc : AuxStruct286) (h : ℝ),
      w.toAuxStruct6 = w₀.toAuxStruct6 ∧ sc.T = x ^ c ∧ sc.e = (sc.T ^ c)⁻¹ ∧ sc.τ = (sc.e / sc.T) ^ 4 ∧
      1 ≤ h ∧ h ≤ x ^ B ∧ (∀ h' : ℝ, h ≤ h' → h' ≤ h * x → GaloisNumberFieldLogStruct w c B x sc h') ∧
      ∀ g : aux_sym_6503, h ≤ g.β → g.β ≤ h * x → (g.K : ℝ) ≤ sc.T → Real.exp (g.K * g.η) ≤ sc.T →
        w.AuxNs5751 c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ g.β⁻¹ ≤ sc.τ := by
  exact GaloisNumberFieldNs39.eventually_filter_le_lem_117 L w₀ c c' hc

theorem aux_lem_30695 {w : AuxNs1686 L} {c c' : ℕ} {B x : ℝ} {sc : AuxStruct286} {h : ℝ} (hc : c' ≤ c)
    (hx : 1 ≤ x) (hs : GaloisNumberFieldLogStruct w c B x sc h) : GaloisNumberFieldLogStruct w c' B x sc h := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_5406 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
  have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) aux_sym_5406
  have h_step_23650 : 1 ≤ h := (one_le_pow₀ aux_sym_9572).trans hs.fld_2143
  have h_step_36435 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have hp2 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_36435 hc
  have aux_sym_4939 : 1 ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
  refine ⟨⟨(pow_le_pow_right₀ hx hc).trans hs.aux_sym_5686, hs.n_eq, hs.aux_sym_2272.trans hinv, hs.fld_2017, hs.fld_1323,
    aux_sym_5406.trans hs.fld_2143, hp2.trans hs.aux_sym_4805, hp2.trans hs.fld_1990, hs.fld_1650, ?_, hs.aux_sym_3345, hs.log_fld_51, hp2.trans hs.fld_2759,
    (pow_le_pow_right₀ aux_sym_4939 hc).trans hs.fld_1383⟩, aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs1736.mono w hinv hs.fld_916, hs.aux_sym_5715⟩
  intro P hP
  exact ⟨(hs.thin P hP).1,
    (hs.thin P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem alg_hom_log_le_lem (hH : expNnrealDef_4 L) (c₁ : ℕ) : ∃ c' : ℕ, ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503),
    (sc.T ^ c₁)⁻¹ ≤ sc.e → w.AuxNs5751 c' sc g sc.T → (g.β * sc.T) ^ c' ≤ sc.G →
    sc.τ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → NNReal) (q : ℕ) [NeZero q],
      (∀ τ, AuxNs5949 sc.n (a τ)) → (∀ τ, g.AuxNs4445 (a τ)) → (∀ τ m μ, a τ m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q → 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q →
      (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T → Nonempty (w.AuxNs3532 sc q a) := by
  obtain ⟨cH, h_step_3871⟩ := hH c₁
  refine ⟨cH + 40, ?_⟩
  intro w sc g h_step_14050 hW hG hτ h_step_37521 a q _ ha h_step_23016 hle aux_sym_903 h_step_24901 hq
  have h_step_49552 : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have aux_sym_4786 : 0 < sc.T := by linarith
  obtain ⟨⟨hK, h_step_27655, h_step_54648, hlo, hΛ, -, -, -⟩, h_step_49311, aux_sym_10160⟩ := id hW
  have h_step_10953 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < sc.T) (by omega)).trans_le h_step_54648
  have h_step_45884 : 1 < g.β * sc.T := by nlinarith
  have h_step_16801 : 0 < g.β * sc.T := by linarith
  have h_step_46027 : (g.β * sc.T) ^ cH ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ h_step_45884.le (by omega)
  have aux_sym_5665 : sc.T ^ cH ≤ sc.T ^ (cH + 40) := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_12965 : sc.T ^ (cH + 40) ≤ (g.β * sc.T) ^ (cH + 40) :=
    pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_10953.le) _
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have aux_sym_2439 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_step_31768 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_step_7959 : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left h_step_31768 aux_sym_1538) hq
  have hq' : (q : ℝ) ≤ Real.exp sc.T := (Real.log_le_iff_le_exp aux_sym_2439).1 h_step_7959
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.aux_sym_7862 P hP).2
  have hW' : w.AuxNs5751 cH sc g sc.T := AuxNs1686.AuxNs5751.aux_lem_21635 w hW aux_sym_9572 (by omega)
  have h_step_9610 : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left h_step_46027 (pow_nonneg hY _)).trans aux_sym_903
  have hR : sc.T ^ cH ≤ sc.G := aux_sym_5665.trans (h_step_12965.trans hG)
  have hB : g.β * sc.T ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ h_step_10953.le (by omega)) aux_sym_5665 (by positivity) (by positivity)
  have h_step_6888 : w.AuxStruct101 sc.ω := AuxNs1686.AuxNs1736.aux_sym_1790 w h_step_49311
  have hsupp : ∀ aux_sym_5829 m μ, a aux_sym_5829 m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    intro aux_sym_5829 m μ hμ
    obtain ⟨i, hi, h_step_27829⟩ : ∃ i < g.K, μ ∈ g.aux_sym_2084 i := by
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      exact hμ ((h_step_23016 aux_sym_5829).2 m μ aux_sym_8036)
    obtain ⟨h_step_19882, h_step_33373⟩ := h_step_27829
    have hη := g.fld_2681
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_step_33373
      _ ≤ g.β * sc.T := by gcongr; exact e2.trans h_step_27655
      _ < (g.β * sc.T) ^ (cH + 40) := lt_self_pow₀ h_step_45884 (by omega)
      _ ≤ sc.lo := hlo
  have aux_sym_3124 : ∀ aux_sym_5829 : L ≃ₐ[ℚ] L, Nonempty (w.AuxNs3805 sc aux_sym_5829 q (a aux_sym_5829)) := by
    intro aux_sym_5829
    obtain ⟨J⟩ := h_step_3871 w aux_sym_5829 sc g hW' (a aux_sym_5829) q (ha aux_sym_5829) (h_step_23016 aux_sym_5829) (hle aux_sym_5829) h_step_9610 hq'
    obtain ⟨J', -⟩ := AuxNs1686.AuxStruct96.mono w J hR hB h_step_14050 hτ h_step_14050
    exact ⟨⟨J', h_step_6888, ha aux_sym_5829, hle aux_sym_5829, hsupp aux_sym_5829, h_step_24901, hq⟩⟩
  exact ⟨fun aux_sym_5829 => Classical.choice (aux_sym_3124 aux_sym_5829)⟩

theorem aux_le_lem_8006 (g : aux_sym_6503) {m : ℕ} (f : ℤ → ℕ) (hfm : ∀ i, f i ≤ m)
    (hf : ∀ i, f i ≠ 0 → 0 ≤ i ∧ i < g.K) :
    AuxNs5949 m (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 f) g.β g.η) ∧ g.AuxNs4445 (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 f) g.β g.η) ∧
      ∀ j μ, aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 f) g.β g.η j μ ≤ 1 := by
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have h_step_15526 : ∀ (μ : ℝ), 0 < μ → ∀ i : ℕ,
      μ ∈ g.aux_sym_2084 i ↔ ⌈Real.log (μ / g.β) / g.η⌉ = (i : ℤ) + 1 := by
    intro μ hμ i
    have hq : 0 < μ / g.β := div_pos hμ hβ
    rw [Int.ceil_eq_iff, aux_sym_6503.aux_sym_2084, Set.mem_Ioc]
    push_cast
    rw [add_sub_cancel_right, lt_div_iff₀ hη, div_le_iff₀ hη]
    have e1 : g.β * Real.exp (i * g.η) < μ ↔ (i : ℝ) * g.η < Real.log (μ / g.β) := by
      rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hβ, mul_comm (Real.exp _) g.β]
    have e2 : μ ≤ g.β * Real.exp ((i + 1) * g.η) ↔ Real.log (μ / g.β) ≤ ((i : ℝ) + 1) * g.η := by
      rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hβ, mul_comm (Real.exp _) g.β]
    rw [e1, e2]
  have h_step_51973 : ∀ i : ℕ, ∀ μ ∈ g.aux_sym_2084 i, 0 < μ := fun i μ hμ =>
    lt_trans (mul_pos hβ (Real.exp_pos _)) hμ.1
  have h_step_32082 : ∀ j (i : ℕ), ∀ μ ∈ g.aux_sym_2084 i,
      aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 f) g.β g.η j μ = if j < f i then 1 else 0 := by
    intro j i μ hμ
    have h0 := h_step_51973 i μ hμ
    have hc := (h_step_15526 μ h0 i).1 hμ
    simp only [aux_sym_2427.aux_sym_3831, aux_sym_2427.aux_decl_583, if_pos h0, hc, add_sub_cancel_right]
  have h_step_22578 : ∀ j μ, (∀ i < g.K, μ ∉ g.aux_sym_2084 i) → aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 f) g.β g.η j μ = 0 := by
    intro j μ hμ
    unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
    split_ifs with h0 hj
    · exfalso
      set k : ℤ := ⌈Real.log (μ / g.β) / g.η⌉ - 1 with hk
      have aux_sym_706 : f k ≠ 0 := by omega
      obtain ⟨aux_sym_6142, h_step_54400⟩ := hf k aux_sym_706
      have aux_sym_11025 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg aux_sym_6142
      refine hμ k.toNat (by omega) ((h_step_15526 μ h0 k.toNat).2 ?_)
      rw [aux_sym_11025, hk]
      ring
    · rfl
    · rfl
  refine ⟨⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i _ μ hμ μ' hμ' => ?_,
    fun j μ hμ => h_step_22578 j μ hμ⟩, fun j μ => ?_⟩
  · unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable (fun k : ℤ => if j < f (k - 1) then (1 : NNReal) else 0)).comp
      (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const _)).div_const _))
  · unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
    split_ifs <;> simp
  · unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
    split_ifs <;> first | exact le_rfl | exact zero_le_one | exact zero_le _ | omega
  · funext μ
    unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
    split_ifs with h0 hj
    · have := hfm (⌈Real.log (μ / g.β) / g.η⌉ - 1)
      omega
    · rfl
    · rfl
  · rw [h_step_32082 j i μ hμ, h_step_32082 j i μ' hμ']
  · unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
    split_ifs <;> simp

