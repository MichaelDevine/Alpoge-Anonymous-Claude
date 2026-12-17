module
public import Proofs.Measure.MeasureGaloisNumberFieldEq17
public import Proofs.Measure.MeasurableMeasureIntegrableEq32
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldLe229

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2255.MeasureGaloisNs200
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section AuxNs6424

variable {E : AuxNs3964 L}

theorem aux_le_lem_8799 (sc : AuxStruct286) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.aux_sym_7409
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
  linarith [(sc.aux_sym_7862 P hP).2]

theorem aux_le_lem_9399 (E : AuxNs3964 L) : 1 ≤ E.Υ := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero)

theorem aux_le_lem_1192 (E : AuxNs3964 L) : (5 : ℝ) ≤ E.Z := by
  have hc : Fintype.card E.w.D = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis E.w.b]
  have hd : 1 ≤ Fintype.card E.w.D := by
    rw [hc]
    exact Nat.card_pos
  have h5 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.aux_sym_10850
  calc (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := h5
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ (by linarith) (by omega)
    _ ≤ E.Z := E.pow_le

theorem exp_le_lem_288 (E : AuxNs3964 L) : Real.exp (E.Z ^ 2) ≤ (E.top : ℝ) := by
  have aux_sym_5944 := aux_le_lem_1192 E
  have hP : (3 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
    have := E.aux_sym_10850
    exact_mod_cast (by omega : 3 ≤ (E.p.1.P : ℕ))
  have h_step_24191 : E.Z ^ 2 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) (Nat.le_ceil _)
  calc Real.exp (E.Z ^ 2) ≤ Real.exp (⌈E.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.2 h_step_24191
    _ = Real.exp 1 ^ ⌈E.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
    _ = (E.top : ℝ) := by
        simp only [AuxNs3964.top, Nat.cast_pow]

theorem aux_le_lem_5931 (F : E.AuxNs6642) : F.q * E.Υ ≤ E.top := by
  have h : ((F.q * E.Υ : ℕ) : ℝ) ≤ (E.top : ℝ) := by
    push_cast
    exact F.aux_sym_2672.trans (exp_le_lem_288 E)
  exact_mod_cast h

theorem aux_lem_14758 (E : AuxNs3964 L) {m r q : ℕ} (h : E.AuxNs421 m r q) : E.AuxNs421 m r E.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_step_2954 : 1 ≤ E.Υ := aux_le_lem_9399 E
  have hq : q ≤ E.top := by
    rcases h3 with h3 | h3
    · exact le_trans (Nat.le_mul_of_pos_right q h_step_2954) h3
    · exact h3.le
  exact ⟨le_trans h1 (by exact_mod_cast hq), le_trans h2 hq, Or.inr rfl⟩

theorem aux_lem_5434 (F : E.AuxNs6642) : E.AuxNs421 F.m (2 * F.r) F.q := by
  obtain ⟨h1, h2, h3⟩ := F.side
  have h_step_2954 : 1 ≤ E.Υ := aux_le_lem_9399 E
  have h_step_44419 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_step_2954
  have hY : 0 ≤ E.sc.Y ^ F.m := pow_nonneg (zero_le_one.trans (aux_le_lem_8799 E.sc)) _
  refine ⟨le_trans ?_ h1, le_trans ?_ h2, h3⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_44419 (by norm_num)) hY
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_step_2954 (by norm_num))

theorem aux_lem_17850 (F : E.AuxNs6642) : E.AuxNs421 F.m (2 * F.r) F.q₁ := by
  obtain ⟨h1, h2, -⟩ := F.side
  have h_step_2954 : 1 ≤ E.Υ := aux_le_lem_9399 E
  have h_step_15745 : 0 < E.Υ := h_step_2954
  have h_step_10218 : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have hqt := aux_le_lem_5931 F
  refine ⟨?_, ?_, Or.inl (h_step_10218.trans ((Nat.le_mul_of_pos_right _ h_step_2954).trans hqt))⟩
  · have hy : (1 : ℝ) ≤ E.sc.Y ^ F.m := one_le_pow₀ (aux_le_lem_8799 E.sc)
    rcases Nat.eq_or_lt_of_le h_step_2954 with h | h
    · have hq : F.q₁ = F.q := by rw [F.q₁_eq, ← h, Nat.div_one]
      have h_step_48525 : (E.Υ : ℝ) = 1 := by exact_mod_cast h.symm
      rw [hq, h_step_48525]
      rw [h_step_48525] at h1
      simpa using h1
    · have hu : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h
      have hdm := Nat.div_add_mod F.q E.Υ
      have hml := Nat.mod_lt F.q h_step_15745
      have hlt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
        rw [F.q₁_eq]
        have : F.q < (F.q / E.Υ + 1) * E.Υ := by
          rw [add_mul, one_mul, mul_comm]
          omega
        exact_mod_cast this
      set y := E.sc.Y ^ F.m
      set u := (E.Υ : ℝ)
      have h3 : y * u ^ 3 < F.q₁ + 1 := by
        have hmul : y * u ^ 3 * u < ((F.q₁ : ℝ) + 1) * u := by
          calc y * u ^ 3 * u = y * u ^ 4 := by ring
            _ ≤ (F.q : ℝ) := h1
            _ < _ := hlt
        exact lt_of_mul_lt_mul_right hmul (by linarith)
      have hu2 : 4 ≤ u ^ 2 := by nlinarith
      have h_step_241 : 1 ≤ y * u ^ 2 := by nlinarith
      have aux_sym_5024 : y * u ^ 2 + 1 ≤ y * u ^ 3 := by
        have : y * u ^ 3 = y * u ^ 2 * u := by ring
        rw [this]
        nlinarith
      linarith
  · rw [F.q₁_eq, Nat.le_div_iff_mul_le h_step_15745]
    calc E.P ^ (2 * F.r) * E.Υ ^ 2 * E.Υ = E.P ^ (2 * F.r) * E.Υ ^ 3 := by ring
      _ ≤ E.P ^ (2 * F.r) * E.Υ ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_step_2954 (by norm_num))
      _ ≤ F.q := h2

end AuxNs6424

section aux_sym_6503

variable {E : AuxNs3964 L}

theorem aux_lt_lem_622 (F : E.AuxNs6642) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.fld_423
  have hq : 0 < (E.aux_sym_7328 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.aux_sym_5094; omega) hm
  show F.i < F.i + (E.aux_sym_7328 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.aux_sym_7328 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem aux_lem_6557 (F : E.AuxNs6642) : aux_sym_4209.aux_sym_7508 E.g F.m F.aux_sym_5344 := by
  unfold AuxNs6642.aux_sym_5344
  refine AuxNs5495.MeasurableMeasureNs74.aux_lem_32151 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · simp only [AuxNs3964.algHomDef_224]
    split_ifs
    · exact (Real.toNNReal_le_toNNReal (div_le_one_of_le₀ (F.fld_1136 k) E.A.coe_nonneg)).trans_eq
        Real.toNNReal_one
    · exact zero_le_one
  · simp only [AuxNs3964.algHomDef_224]
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, by have := hc.2; omega⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.fld_670 (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · simp only [AuxNs3964.algHomDef_224]
    rw [if_neg]
    rintro ⟨_, h⟩
    have := F.r_le
    omega

theorem aux_lem_12328 (F : E.AuxNs6642) : aux_sym_4209.aux_sym_7508 E.g F.m F.c := by
  unfold AuxNs6642.c
  refine AuxNs5495.MeasurableMeasureNs74.aux_lem_32151 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact AuxNs5495.MeasurableMeasureNs74.le_of_alg_hom_lem_36 E F.r (fun _ _ k => F.fld_1136 k) τ j k
  · split_ifs
    · exact le_rfl
    · exact AuxNs5495.MeasurableMeasureNs74.le_of_alg_hom_lem_27 E F.r (fun _ _ => F.fld_670) τ j k
  · split_ifs
    · rfl
    · exact AuxNs5495.MeasurableMeasureNs74.eq_zero_of_alg_hom_lem_14 E _ (F.r_le.trans hk) τ j

theorem aux_lem_30997 (F : E.AuxNs6642) : aux_sym_4209.aux_sym_7508 E.g F.m F.aux_decl_54 := by
  unfold AuxNs6642.aux_decl_54
  refine AuxNs5495.MeasurableMeasureNs74.aux_lem_32151 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · exact AuxNs5495.MeasurableMeasureNs74.le_of_alg_hom_lem_36 E F.r (fun _ _ k => F.fld_1136 k) τ j k
  · exact AuxNs5495.MeasurableMeasureNs74.le_of_alg_hom_lem_27 E F.r (fun _ _ => F.fld_670) τ j k
  · exact AuxNs5495.MeasurableMeasureNs74.eq_zero_of_alg_hom_lem_14 E _ (F.r_le.trans hk) τ j

theorem aux_sym_2173 (F : E.AuxNs6642) : aux_sym_4209.aux_sym_7508 E.g F.m F.y := by
  refine AuxNs3630.aux_sym_7704 E (fun τ j => ?_)
  simp only [aux_sym_7240]
  split_ifs
  · exact F.aux_sym_1246.trans F.r_le
  · exact Nat.zero_le _

theorem aux_lem_33306 (F : E.AuxNs6642) : aux_sym_4209.aux_sym_7508 E.g F.m F.s := by
  refine AuxNs3630.aux_sym_7704 E (fun τ j => ?_)
  have hV := aux_lt_lem_622 F
  have hf := F.aux_sym_1246
  have hr := F.r_le
  simp only [Pi.add_apply, aux_sym_7240]
  split_ifs with h1 h2 <;> omega

end aux_sym_6503

theorem aux_le_lem_1443 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    (∀ a ∈ [F.y, F.s, F.aux_sym_5344, F.aux_decl_54, F.c], ∀ q ∈ [F.q, F.q₁, E.top], E.AuxNs2627 F.m a q) ∧
      (∀ q ∈ [F.q, F.q₁, E.top], E.AuxNs421 F.m (2 * F.r) q) ∧ F.q * E.Υ ≤ E.top ∧ F.q₁ * E.Υ ≤ E.top := by
  obtain ⟨c₁, h₁⟩ := AuxNs4475.aux_le_lem_1625 (L := L)
  refine ⟨c₁, fun E hE F => ?_⟩
  have h_step_2954 := aux_le_lem_9399 E
  have hqt : F.q * E.Υ ≤ E.top := aux_le_lem_5931 F
  have h_step_10218 : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have h_step_31998 : F.q₁ * E.Υ ≤ E.top := h_step_10218.trans ((Nat.le_mul_of_pos_right _ h_step_2954).trans hqt)
  have h_step_8642 : F.q₁ ≤ E.top := (Nat.le_mul_of_pos_right _ h_step_2954).trans h_step_31998
  have sq := aux_lem_5434 F
  have sq₁ := aux_lem_17850 F
  have st := aux_lem_14758 E sq
  have h_step_34073 : ∀ a, aux_sym_4209.aux_sym_7508 E.g F.m a → E.AuxNs2627 F.m a F.q := fun a ha =>
    ⟨F.fld_1701, F.m_le_n, F.fld_90, ha, F.adm⟩
  have hon : ∀ a ∈ [F.y, F.s, F.aux_sym_5344, F.aux_decl_54, F.c], aux_sym_4209.aux_sym_7508 E.g F.m a := by
    intro a ha
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact aux_sym_2173 F
    · exact aux_lem_33306 F
    · exact aux_lem_6557 F
    · exact aux_lem_30997 F
    · exact aux_lem_12328 F
  refine ⟨fun a ha q hq => ?_, fun q hq => ?_, hqt, h_step_31998⟩
  · have h0 := h_step_34073 a (hon a ha)
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h0
    · exact h₁ E hE F.m (2 * F.r) F.q F.q₁ a h0 sq₁ h_step_8642
    · exact h₁ E hE F.m (2 * F.r) F.q E.top a h0 st le_rfl
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact sq
    · exact sq₁
    · exact st

theorem of_nnreal_lem_219 {E : AuxNs3964 L} {m : ℕ} {a : aux_sym_4209 L} (h : aux_sym_4209.aux_sym_7508 E.g m a) {t : ℝ≥0} (ht : t ≤ 1) :
    aux_sym_4209.aux_sym_7508 E.g m (t • a) := by
  intro τ
  obtain ⟨h1, h2, h3⟩ := h τ
  refine ⟨?_, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩, fun k μ => ?_⟩
  · unfold AuxNs5949 at h1 ⊢
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := h1
    refine ⟨fun k => ?_, ⟨B, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
    · simp only [Pi.smul_apply]
      exact (hm k).const_smul t
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left bot_le ht).trans (hB k μ)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd k μ) bot_le
    · simp only [Pi.smul_apply, hz k hk, _root_.smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, h2.1 k i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul, h2.2 k μ hμ, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_one' ht (h3 k μ)

end aux_sym_10207.AuxNs3964.AuxNs2255.MeasureGaloisNs200

end
