module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberField71
public import Proofs.Measure.MeasureGaloisNumberField97

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open aux_sym_10207.AuxNs205.MeasureGaloisNs107 in
theorem finset_of_nnreal_card_lem {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c cH c'' c' : ℕ} {B : ℝ}
    (h_step_39626 : algHomExpNnrealDef_2 L (c + 10) cH) (S : AuxStruct10 w sc c cH c'' c' B) {ν : Type} [Fintype ν] [DecidableEq ν]
    (m : ℕ) (a : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q i)) (κ : ν → ℝ≥0)
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (ht : ∀ i, AuxNs5212 w sc c B m (a i)) (hq : ∀ i, aux_sym_7570 w sc m (q i))
    (hX : ∀ i, AuxNs2909 (X i)) (hκ : ∀ i, κ i ≤ 1) :
    w.AuxNs6522 (AuxStruct286.depth sc m) (fun p => κ p.1 • a p.1 p.2) (fun i => w.algHomDef_175 1 (X i))
      (aux_sym_4518 Finset.univ fun i => κ i • MeasureGaloisNs107.aux_sym_3555 h_step_39626 S (a i) (q i) (X i)) := by
  classical
  have hT := S.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨aux_sym_1538, hdc, h_step_14040⟩ := S.aux_lem_451
  have h_step_35407 : 0 ≤ w.aux_sym_9065 := by linarith
  have h_step_52168 : ∀ i, aux_sym_8606 w sc c B (a i) (q i) := fun i => aux_sym_6136 (ht i) (hq i)
  have h_step_18904 : ∀ i β, AuxNs5949 (AuxStruct286.depth sc m).n (a i β) := fun i β => by
    rw [AuxStruct286.aux_eq_lem_8452 (ht i).1 (ht i).2.1]
    obtain ⟨-, -, g, -, -, h_step_23016⟩ := ht i
    exact (h_step_23016 β).1
  have hω : w.AuxStruct101 (AuxStruct286.depth sc m).ω := S.thin.aux_sym_1790
  obtain ⟨-, -, -, -, h_step_51753⟩ := LogNs5.aux_le_lem_6696 hT S.fld_802 S.hc S.aux_sym_1661 S.hc' S.fld_2631
  have aux_sym_2955 := LogNs5.log_le_lem_494 hT S.fld_802 aux_sym_1538 hdc h_step_14040 S.aux_sym_1661 S.hc' S.fld_2631
  have h_step_23820 : (0 : ℝ) ≤ (sc.T ^ (c + 10))⁻¹ := by positivity
  have h_step_13241 : (100 : ℝ) ≤ sc.T ^ (c + 10) := hT.trans (le_self_pow₀ aux_sym_9572 (by omega))
  have h_step_54970 : (sc.T ^ (c + 10))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) h_step_13241
  have aux_sym_5952 : ∀ p : ν × (L ≃ₐ[ℚ] L), ∃ J : w.AuxStruct96 (AuxStruct286.depth sc m).ω p.2 (q p.1) (AuxStruct286.depth sc m).n
      (κ p.1 • a p.1 p.2) (2 * (sc.T ^ cH + 2))
      (B * sc.T ^ cH + w.aux_sym_9065 * (sc.T ^ cH + 2) * Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹))
      (31 * (sc.T ^ (c + 10))⁻¹) (AuxStruct286.depth sc m).τ (31 * (sc.T ^ (c + 10))⁻¹),
      ∀ Z, J.Y Z = κ p.1 • (aux_sym_3864 h_step_39626 S (h_step_52168 p.1) p.2).Y Z := by
    rintro ⟨i, β⟩
    obtain ⟨aux_sym_6704, hJ1⟩ := MeasureGaloisNs180.eq_of_alg_hom_nnreal_lem_7 w (of_alg_hom_lem_122 (h_step_52168 i) β) (aux_le_lem_61 (h_step_52168 i) (ht i) (hq i))
      (aux_sym_3864 h_step_39626 S (h_step_52168 i) β)
    obtain ⟨aux_sym_2033, hJ2⟩ := MeasureGaloisNs180.log_eq_of_alg_hom_nnreal_lem w (e₁ := (sc.T ^ (c + 10))⁻¹) aux_sym_6704 (h_step_18904 i β) (κ i) (hκ i) hω
      h_step_23820 (one_le_pow₀ aux_sym_9572) (by have := S.fld_802; positivity) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)) (by positivity) aux_sym_2955
    obtain ⟨aux_sym_8014, aux_sym_9446⟩ := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxStruct96.mono w (R' := 2 * (sc.T ^ cH + 2))
      (B' := B * sc.T ^ cH + w.aux_sym_9065 * (sc.T ^ cH + 2) * Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹))
      (e' := 31 * (sc.T ^ (c + 10))⁻¹) (τ' := (AuxStruct286.depth sc m).τ) (ε' := 31 * (sc.T ^ (c + 10))⁻¹) aux_sym_2033
      le_rfl le_rfl (by linarith) (by show sc.τ ≤ _; rw [S.τ_eq]; exact h_step_51753) (by linarith)
    exact ⟨aux_sym_8014, fun Z => by rw [aux_sym_9446, hJ2 Z, hJ1]⟩
  choose J hJY using aux_sym_5952
  let a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun p => κ p.1 • a p.1 p.2
  let aux_sym_4525 : Finset (ν × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun p => a' p ≠ 0
  have ha0 : ∀ p ∉ aux_sym_4525, a' p = 0 := fun p hp => by simpa [aux_sym_4525] using hp
  have hs : ∀ p, AuxNs5949 (AuxStruct286.depth sc m).n (a' p) := fun p => (h_step_18904 p.1 p.2).smul (κ p.1)
  have hN : (aux_sym_4525.card : ℝ) ≤ sc.T ^ 2 := by
    have h1 : aux_sym_4525.card ≤ Fintype.card (ν × (L ≃ₐ[ℚ] L)) := Finset.card_le_univ _
    rw [Fintype.card_prod, alg_hom_card_eq_lem_7] at h1
    calc (aux_sym_4525.card : ℝ) ≤ ((Fintype.card ν * Fintype.card w.D : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (Fintype.card ν : ℝ) * Fintype.card w.D := by push_cast; ring
      _ ≤ sc.T * sc.T := mul_le_mul hν (hdc.trans h_step_14040) (by positivity) (by linarith)
      _ = sc.T ^ 2 := by ring
  obtain ⟨hε, he⟩ := LogNs5.aux_le_lem_8879 (c := c) hT S.hc (Nat.cast_nonneg _) hN
  have h_step_21392 : (1 : ℝ) ≤ 2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹ := by
    rw [div_inv_eq_mul]
    have h1 := one_le_pow₀ (n := cH) aux_sym_9572
    have h2 := one_le_pow₀ (n := c + 10) aux_sym_9572
    nlinarith
  have hB₀ : 0 ≤ B * sc.T ^ cH + w.aux_sym_9065 * (sc.T ^ cH + 2) *
      Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹) := by
    have := S.fld_802
    exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg h_step_35407 (by positivity)) (Real.log_nonneg h_step_21392))
  have aux_sym_6778 := MeasureGaloisNs163.finset_mem_of_alg_hom_nnreal_lem w (sc := AuxStruct286.depth sc m) hω aux_sym_4525 ha0 hs (fun p => J p.1)
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.T) cH; linarith) hB₀ (by positivity) (by linarith)
    (by show _ + sc.e / 2 ≤ _; rw [S.aux_sym_3761]; exact hε) (by show _ ≤ sc.e; rw [S.aux_sym_3761]; exact he)
    (fun h1 => by
      show MeasureGaloisNs163.logDef_21 _ _ _ _ _ _ sc.e sc.G sc.ω.Λ
      rw [S.aux_sym_3761, S.aux_sym_6103]
      exact LogNs5.log_lem_36 hT S.fld_802 aux_sym_1538 hdc h_step_14040 (by exact_mod_cast h1) hN S.aux_sym_1661 S.hc' S.fld_2631)
    X hX
  have aux_sym_2202 : (aux_sym_4518 Finset.univ fun i => κ i • MeasureGaloisNs107.aux_sym_3555 h_step_39626 S (a i) (q i) (X i)) =
      aux_sym_4518 Finset.univ fun γ => aux_sym_4518 Finset.univ fun τ' =>
        if h : (γ, τ') ∈ aux_sym_4525 then (J (γ, τ')).Y (X γ) else 0 := by
    congr 1
    funext γ
    rw [aux_lem_6856 h_step_39626 S (h_step_52168 γ), aux_sym_4249.aux_sym_1256.aux_sym_4366.aux_sym_670]
    congr 1
    funext τ'
    by_cases hl : (γ, τ') ∈ aux_sym_4525
    · rw [dif_pos hl, hJY (γ, τ')]
      have aux_sym_8036 : a γ τ' ≠ 0 := by
        intro h0
        simp only [aux_sym_4525, a', Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact hl (by rw [h0, _root_.smul_zero])
      rw [if_neg aux_sym_8036]
    · rw [dif_neg hl]
      have h0 : κ γ = 0 ∨ a γ τ' = 0 := by
        simp only [aux_sym_4525, a', Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hl
        exact smul_eq_zero.1 hl
      rcases h0 with hk | ha
      · rw [hk, aux_sym_4249.aux_sym_10020.nnreal_eq_zero_lem_2]
      · rw [if_pos ha, aux_sym_4249.aux_sym_10020.eq_zero_of_nnreal_lem]
  rw [aux_sym_2202]
  exact aux_sym_6778

open aux_sym_10207.AuxNs205.MeasureGaloisNs107 in
def auxDef_6069 {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c cH c'' c' : ℕ} {B : ℝ} (h_step_39626 : algHomExpNnrealDef_2 L (c + 10) cH)
    (S : AuxStruct10 w sc c cH c'' c' B) : AuxNs205 w sc c B where
  aux_sym_3555 := MeasureGaloisNs107.aux_sym_3555 h_step_39626 S
  eqv := by intro m q _ a ht hq; exact aux_sym_6490 h_step_39626 S ht hq
  aux_sym_3123 := by intro m q _ a X ht hq hX; exact aux_sym_6980 h_step_39626 S X ht hq hX
  fix := by intro m q _ a X ht hq hX; exact aux_sym_5263 h_step_39626 S X ht hq hX
  approx := by intro m q _ a X ht hq hX; exact aux_sym_10835 h_step_39626 S X ht hq hX
  zero := by intro q _ X; exact aux_sym_2736 h_step_39626 S q X
  fld_2934 := by
    intro ν _ _ m a q _ X κ hν ht hq hX hκ
    exact finset_of_nnreal_card_lem h_step_39626 S m a q X κ hν ht hq hX hκ

theorem log_le_lem_567 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) (c : ℕ) (hc : 1 ≤ c) : ∃ c' : ℕ, c ≤ c' ∧
    ∀ (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (aux_sym_7801 : AuxStruct286) (T' : ℝ) (n' : ℕ) (B : ℝ),
      w.AuxNs1736 aux_sym_7801.ω ⌊aux_sym_7801.lo⌋₊ (aux_sym_7801.T ^ c')⁻¹ → aux_sym_7801.Y ≤ 2 * aux_sym_7801.lo → aux_sym_7801.lo = (⌊aux_sym_7801.lo⌋₊ : ℝ) →
      100 ≤ T' → w.aux_sym_9065 ^ 10 ≤ T' → T' ^ c' ≤ aux_sym_7801.T → 1 ≤ n' → (n' : ℝ) * Real.log aux_sym_7801.Y ≤ T' →
      1 ≤ B → B ^ c' ≤ aux_sym_7801.lo → (B * T') ^ c' ≤ aux_sym_7801.ω.Λ →
      ∃ (c'' : ℕ) (sc : AuxStruct286), c'' ≤ c' ∧ sc.ω = aux_sym_7801.ω ∧ sc.lo = aux_sym_7801.lo ∧ sc.Y = aux_sym_7801.Y ∧ sc.n = n' ∧
        sc.T = T' ∧ sc.e = (T' ^ c)⁻¹ ∧ sc.τ = (T' ^ c'')⁻¹ ∧ sc.G = B * T' ^ c'' ∧
        Nonempty (AuxNs205 w sc c B) := by
  obtain ⟨cH, h_step_39626⟩ := hH (c + 10)
  refine ⟨21 * ((2 * cH + 5 * c + 50) + c), by omega, ?_⟩
  intro w aux_sym_7801 T' n' B h_step_12496 hY hlo hT aux_sym_10160 h_step_23329 hn h_step_55190 hB h_step_29988 hΛ
  have aux_sym_9572 : (1 : ℝ) ≤ T' := by linarith
  have aux_sym_4786 : (0 : ℝ) < T' := by linarith
  obtain ⟨hs1, aux_sym_4074, h_step_49251, h_step_6837, -⟩ := LogNs5.aux_le_lem_6696 (c'' := 2 * cH + 5 * c + 50) hT hB hc le_rfl
    le_rfl hΛ
  let sc : AuxStruct286 := ⟨aux_sym_7801.ω, n', T', (T' ^ c)⁻¹, (T' ^ (2 * cH + 5 * c + 50))⁻¹, B * T' ^ (2 * cH + 5 * c + 50),
    aux_sym_7801.lo, aux_sym_7801.Y, aux_sym_7801.aux_sym_7862, hn, h_step_55190, hT, h_step_6837, inv_pos.2 (pow_pos aux_sym_4786 _), hs1, inv_pos.2 (pow_pos aux_sym_4786 _),
    aux_sym_4074, h_step_49251⟩
  have h_step_14888 : 1 ≤ 21 * ((2 * cH + 5 * c + 50) + c) := by omega
  have h_step_48590 : cH ≤ 21 * ((2 * cH + 5 * c + 50) + c) := by omega
  have h_step_53037 : T' ^ cH ≤ aux_sym_7801.T ^ (21 * ((2 * cH + 5 * c + 50) + c)) := by
    have h1 : T' ^ cH ≤ T' ^ (21 * ((2 * cH + 5 * c + 50) + c)) := pow_le_pow_right₀ aux_sym_9572 h_step_48590
    have h2 : (1 : ℝ) ≤ aux_sym_7801.T := (one_le_pow₀ aux_sym_9572).trans h_step_23329
    exact (h1.trans h_step_23329).trans (le_self_pow₀ h2 (by omega))
  have S : MeasureGaloisNs107.AuxStruct10 w sc c cH (2 * cH + 5 * c + 50) (21 * ((2 * cH + 5 * c + 50) + c)) B :=
    { hc := hc, aux_sym_5686 := hT, aux_sym_5715 := aux_sym_10160
      thin := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs1736.mono w (inv_anti₀ (pow_pos aux_sym_4786 _) h_step_53037) h_step_12496
      fld_1650 := hlo, aux_sym_3345 := hY, fld_802 := hB, fld_1514 := h_step_29988, fld_2631 := hΛ, aux_sym_3761 := rfl, τ_eq := rfl, aux_sym_6103 := rfl
      aux_sym_1661 := le_rfl, hc' := le_rfl }
  exact ⟨2 * cH + 5 * c + 50, sc, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨auxDef_6069 h_step_39626 S⟩⟩

end aux_sym_10207.AuxNs205
