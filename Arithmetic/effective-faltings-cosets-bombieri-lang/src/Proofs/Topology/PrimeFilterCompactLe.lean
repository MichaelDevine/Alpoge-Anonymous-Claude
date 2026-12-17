module

public import Proofs.Topology.FilterExpLog5
import Proofs.Topology.PrimeFilterExpLe3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V : Type} {aux_sym_10136 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (aux_sym_10136 v)] [∀ v, Fintype (Wo v)]

private theorem compact_le_of_list_lem (C : MinimalFlatLiouvilleBundle) (L : List (AuxNs835 AuxNs119)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  refine (C.closed.inter ?_).isCompact
  change IsClosed {G : Flat | ∀ l ∈ L, G.val l ≤ C.F.val l + δ}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.aux_sym_380 l) continuous_const

omit [DecidableEq V] in
private theorem norm_sum_lt_lem_2 (y : V → AuxNs119) : 0 < 1 + ∑ u, ‖y u‖ := by positivity

private theorem norm_sum_le_lem_19 (y : V → AuxNs119) (m : ℕ) (s : aux_sym_311 V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • AuxNs1352.auxDef_9585 y m s‖ ≤ 1 := by
  have hρ := norm_sum_lt_lem_2 y
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
  exact (norm_sum_le_lem_26 y s.1).trans (by gcongr; linarith)

private theorem aux_le_lem_7412 {M B φ D n₁ ν C σ γ a κ : ℝ} (hM : 0 < M) (aux_sym_9596 : M ≤ B) (hφ : φ * M ≤ D * B) (h_step_1004 : 0 ≤ φ)
    (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ) (hγ : a + γ = (1 - κ) * σ) (hm : |C| * D * n₁ + σ ≤ γ * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have h_step_12390 : 0 ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ B := hM.le.trans aux_sym_9596
  have h1 : C * (φ * (ν * n₁)) ≤ |C| * (φ * (ν * n₁)) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ |C| * (ν * n₁))
  have h3 := mul_le_mul_of_nonneg_right (aux_sym_9596.trans (le_mul_of_one_le_left hB hν)) hσ
  have h4 := mul_le_mul_of_nonneg_left hm (mul_nonneg h_step_12390 hB)
  have h5 : |C| * (φ * (ν * n₁)) + σ ≤ ν * B * γ := le_of_mul_le_mul_right (by linarith) hM
  rw [mul_right_comm (1 - κ), ← hγ]
  linarith

private theorem aux_le_lem_6361 {A f aux_sym_10411 ε e e' : ℝ} (hA : 0 < A) (hε : 0 < ε) (aux_sym_3898 : 8 * ε ≤ aux_sym_10411) (hf : aux_sym_10411 ≤ f)
    (he : e ≤ ε * A) (aux_sym_7719 : e' ≤ ε * A) : ¬A * (f - 2 * ε) - e ≤ max (A * (f - aux_sym_10411 + ε) + e') 0 := by
  have h1 := mul_le_mul_of_nonneg_left aux_sym_3898 hA.le
  have h2 := mul_le_mul_of_nonneg_left hf hA.le
  have h3 := mul_pos hA hε
  rw [not_le, max_lt_iff]
  constructor <;> linarith

theorem log_sum_le_of_prime_lem (C : MinimalFlatLiouvilleBundle) [Nonempty V] {T : (∀ v, aux_sym_10136 v × Wo v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → AuxNs119) {ord : V → ℕ} {h : ℝ} (hh : AuxNs3219 T ord h) {h_step_565 c : ℝ} (aux_sym_6897 : 0 < h_step_565)
    (h_step_7003 : AuxNs5263 T y (C.F.val (aux_sym_2072 T y) - h_step_565) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, aux_sym_10136 v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (aux_sym_2072 (U ℓ) y) ≤ C.F.val (aux_sym_2072 T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.aux_sym_9435 y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
    sum_nonneg fun ℓ _ => mul_nonneg (b ℓ).cast_nonneg (Real.log_natCast_nonneg ℓ)
  by_cases aux_sym_3246 : ∀ ℓ ∈ S, U ℓ = 0
  · have := AuxNs1352.log_sum_le_of_prime_lem_4 hT h0 hh hS fun ℓ hℓ x => by simpa [aux_sym_3246 ℓ hℓ] using (hU ℓ hℓ).2.1 x
    linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R]
  by_contra hcon
  have hg : 0 ≤ Flat.aux_sym_9435 y * Real.log 4 := mul_nonneg (aux_sym_7701 y) (Real.log_nonneg (by norm_num))
  have h_step_25833 : 0 < η := (mul_pos_iff_of_pos_left hκ.1).1 (hg.trans_lt hη)
  have hf : κ * η - Flat.aux_sym_9435 y * Real.log 4 ≤ C.F.val (aux_sym_2072 T y) := by
    obtain ⟨ℓ, hℓ, aux_sym_8036⟩ := by simpa only [not_forall] using aux_sym_3246
    linarith [(hU ℓ hℓ).2.2 aux_sym_8036, C.F.aux_sym_189 (aux_sym_2072 (U ℓ) y), mul_le_of_le_one_left h_step_25833.le hκ.2.le]
  obtain ⟨ε, hε, h_step_38142, aux_sym_3898⟩ : ∃ ε > 0, ε ≤ h_step_565 ∧ 8 * ε ≤ κ * η - Flat.aux_sym_9435 y * Real.log 4 :=
    ⟨min h_step_565 ((κ * η - Flat.aux_sym_9435 y * Real.log 4) / 8), lt_min aux_sym_6897 (by linarith), min_le_left _ _,
      by linarith [min_le_right h_step_565 ((κ * η - Flat.aux_sym_9435 y * Real.log 4) / 8)]⟩
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.norm_list_le_lem_2 (aux_sym_2072 T y) hε
  have hρ := norm_sum_lt_lem_2 y
  have hn₁ := AuxNs1352.aux_le_lem_10146 (aux_sym_10136 := aux_sym_10136) (Wo := Wo)
  have hd : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨C₀, hC⟩ := C.liouville L δ (ε / (Fintype.card V ^ 2 * (1 + ∑ u, ‖y u‖) * AuxNs1352.logCardSumDef_6 aux_sym_10136 Wo)) hL hδ
    (by positivity)
  have hγ := sub_pos.2 (not_le.1 hcon)
  obtain ⟨m, hm⟩ := exists_nat_ge ((|C₀| * Fintype.card V ^ 2 * AuxNs1352.logCardSumDef_6 aux_sym_10136 Wo + ∑ ℓ ∈ S, b ℓ * Real.log ℓ) /
    ((1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀' hγ] at hm
  obtain ⟨r, h_step_20693, h_step_24295, hcov⟩ := AuxNs1352.aux_lem_19667 h0 y hR hc (compact_le_of_list_lem C L δ) (s := C.F.val (aux_sym_2072 T y) - 2 * ε)
    (fun G hG => h_step_7003 G (by linarith [hiso G hG.1 hG.2])) (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hdvd, hν, hr, aux_sym_5417⟩ := AuxNs1352.log_le_lem_179 (Flat.aux_sym_9435 (AuxNs1352.auxDef_9585 y m)) hε h_step_24295 r
  obtain ⟨a, ha, aux_sym_1515⟩ := hcov ν hdvd
  obtain ⟨i₀, -⟩ := aux_sym_1515 C.F ⟨C.mem, fun _ _ => le_add_of_nonneg_right hδ.le⟩
  have hM : (0 : ℝ) < m + 1 := by positivity
  have aux_sym_9596 : (m + 1 : ℝ) ≤ (m + 1) ^ Fintype.card V := le_self_pow₀ (by simp) Fintype.card_ne_zero
  have h_step_31800 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hφ : (Fintype.card (aux_sym_311 V m) : ℝ) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
    exact_mod_cast card_le_lem_90 (V := V) m
  have hφ1 : (1 : ℝ) ≤ Fintype.card (aux_sym_311 V m) := by exact_mod_cast Fintype.card_pos
  set t : ℝ := ((m + 1) * (1 + ∑ u, ‖y u‖))⁻¹ with ht
  have aux_sym_9449 : 0 < t := by positivity
  obtain ⟨H, happ⟩ := AuxNs1352.log_card_exists_of_prime_lem (C.aux_sym_5556 _ C.mem) hT h0 y hh hR hS hU h_step_25833.le ⟨hκ.1.le, hκ.2.le⟩
    (fun i => (ha i).1) aux_sym_9449.le aux_sym_5417 (aux_le_lem_7412 (C := C₀) hM aux_sym_9596 hφ (by positivity) (by positivity) h_step_31800 hσ
      (add_sub_cancel _ _) (hm.trans (mul_le_mul_of_nonneg_left (by linarith) hγ.le)))
  have key := hC _ _ (t * ν * (m + 1) ^ Fintype.card V * (C.F.val (aux_sym_2072 T y) - 2 * ε)) _ _ S
    (Integral.aux_sym_3244 fun i => by obtain ⟨u, θ, hθ, he⟩ := (ha i).1; exact he ▸ aux_lem_15708 hT hθ)
    ((AuxNs2818.aux_lem_6773 a i₀).aux_sym_81.aux_sym_356 (ha i₀).2) (norm_sum_le_lem_19 y m)
    (one_le_mul_of_one_le_of_one_le hφ1 (one_le_mul_of_one_le_of_one_le h_step_31800 hn₁)) (AuxNs1352.card_lem_69 a hr _) hS
    (fun G hG h_step_52494 => by
      obtain ⟨i, hi⟩ := aux_sym_1515 G ⟨hG, h_step_52494⟩
      refine le_trans ?_ (C.aux_sym_5556 G hG (aux_sym_2072 (aux_sym_3244 a) (AuxNs1352.auxDef_9585 y m)) t aux_sym_9449.le).ge
      rw [mul_assoc, mul_assoc, ← mul_assoc (ν : ℝ)]
      exact mul_le_mul_of_nonneg_left (hi.trans (G.aux_le_lem_919 a _ i)) aux_sym_9449.le) happ
  refine aux_le_lem_6361 (A := t * ν * (m + 1) ^ Fintype.card V) (by positivity) hε aux_sym_3898 hf ?_
    (e' := t * (Flat.aux_sym_9435 (AuxNs1352.auxDef_9585 y m) * Real.log (Fintype.card (Fin r)))) ?_ (key.trans_eq (by congr 1; ring))
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ht]
    have := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ ε * ν * AuxNs1352.logCardSumDef_6 aux_sym_10136 Wo / (m + 1))
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> field_simp
  · have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
      rw [Fintype.card_fin]
      exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hr.trans ν.le_succ)
    have h2 := (mul_le_mul_of_nonneg_left h1 (aux_sym_7701 _)).trans (aux_sym_5417 ν le_rfl)
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ ε * ν) (le_trans (by simp) aux_sym_9596)
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) aux_sym_9449.le).trans_eq (by ring)

end aux_sym_4249.AuxNs65
