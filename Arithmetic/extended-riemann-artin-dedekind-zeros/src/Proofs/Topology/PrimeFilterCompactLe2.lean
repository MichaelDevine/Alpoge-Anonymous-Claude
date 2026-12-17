module

public import Proofs.Topology.FilterExpLog16
import Proofs.Topology.PrimeFilterExpLe6

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V : Type} {aux_sym_10136 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (aux_sym_10136 v)]
  [∀ v, Fintype (Wo v)]

private theorem compact_le_of_list_lem (C : MinimalFlatLiouvilleBundle) (L : List (AuxNs835 AuxNs119)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  show IsCompact (C.K ∩ {G | ∀ l ∈ L, G.val l ≤ C.F.val l + δ})
  refine (C.closed.inter ?_).isCompact
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ =>
    isClosed_le (Flat.aux_sym_380 l) continuous_const

private theorem norm_sum_le_lem_19 (y : V → AuxNs119) (m : ℕ) (s : aux_sym_311 V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • AuxNs1352.auxDef_9585 y m s‖ ≤ 1 := by
  have h : 0 < ((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖) := by positivity
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
  exact (norm_sum_le_lem_26 y s.1).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private theorem aux_le_lem_7412 {M B φ D n₁ ν C σ a κ : ℝ} (hM : 0 < M) (aux_sym_9596 : M ≤ B)
    (hφ : φ * M ≤ D * B) (h_step_1004 : 0 ≤ φ) (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ)
    (hm : |C| * D * n₁ + σ ≤ ((1 - κ) * σ - a) * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have hB : 0 ≤ B := hM.le.trans aux_sym_9596
  have h_step_12390 : 0 ≤ ν := by linarith
  refine le_of_mul_le_mul_right ?_ hM
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) hφ (mul_nonneg h_step_1004 hM.le)
    (abs_nonneg C)) (mul_nonneg h_step_12390 hn), mul_le_mul_of_nonneg_left hm (mul_nonneg h_step_12390 hB),
    mul_le_mul_of_nonneg_left aux_sym_9596 hσ, mul_le_mul_of_nonneg_left hν (mul_nonneg hσ hB)]

private theorem aux_le_lem_6361 {t ν B D ϱ n φ M f w k ε V l : ℝ} (ht : t = (M * ϱ)⁻¹) (hM : 1 ≤ M)
    (h_step_2350 : 0 < ϱ) (hn : 0 < n) (hD : 0 < D) (hν : 1 ≤ ν) (hB : 1 ≤ B) (hε : 0 < ε)
    (hg : 8 * ε ≤ k - w) (hf : k - w ≤ f) (hφ : φ * M ≤ D ^ 2 * B) (hL : V * l ≤ ε * ν) :
    ¬t * (ν * B * (f - 2 * ε)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) ≤
      max (t * (ν * B * (f + w - k + ε) + V * l)) 0 := by
  intro h
  have aux_sym_9449 : 0 < t := ht ▸ inv_pos.2 (mul_pos (by linarith) h_step_2350)
  have hA : 0 < t * (ν * B) := mul_pos aux_sym_9449 (by nlinarith)
  have he : ε * (t * (ν * B)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) =
      ε * ν * t / D ^ 2 * (D ^ 2 * B - φ * M) := by
    subst ht
    field_simp
  have := mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hε.le (by linarith : 0 ≤ ν)) aux_sym_9449.le)
    (sq_nonneg D)) (sub_nonneg.2 hφ)
  have := mul_le_mul_of_nonneg_left (hL.trans (le_mul_of_one_le_right (by nlinarith) hB)) aux_sym_9449.le
  rcases le_max_iff.1 h with h | h <;>
    nlinarith [mul_pos hA hε, mul_le_mul_of_nonneg_left hg hA.le,
      mul_le_mul_of_nonneg_left hf hA.le]

theorem log_sum_le_of_prime_lem (C : MinimalFlatLiouvilleBundle) [Nonempty V] {T : (∀ v, aux_sym_10136 v × Wo v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (y : V → AuxNs119) {ord : V → ℕ} {h : ℝ} (hh : AuxNs3219 T ord h)
    {h_step_565 c : ℝ} (aux_sym_6897 : 0 < h_step_565) (h_step_7003 : AuxNs5263 T y (C.F.val (aux_sym_2072 T y) - h_step_565) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, aux_sym_10136 v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (aux_sym_2072 (U ℓ) y) ≤ C.F.val (aux_sym_2072 T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.aux_sym_9435 y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ := by positivity
  by_cases h_step_23455 : ∀ ℓ ∈ S, U ℓ = 0
  · linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R,
      AuxNs1352.log_sum_le_of_prime_lem_4 hT h0 hh hS (b := b) fun ℓ hℓ x => by
        simpa [h_step_23455 ℓ hℓ] using (hU ℓ hℓ).2.1 x]
  push_neg at h_step_23455
  obtain ⟨h_step_2559, h_step_41150, hU₀⟩ := h_step_23455
  by_contra hlt
  push_neg at hlt
  have hV := mul_nonneg (aux_sym_7701 y) (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le
  have h_step_25833 : 0 < η := pos_of_mul_pos_right (by linarith) hκ.1.le
  have hf : κ * η - Flat.aux_sym_9435 y * Real.log 4 ≤ C.F.val (aux_sym_2072 T y) := by
    linarith [(hU h_step_2559 h_step_41150).2.2 hU₀, C.F.toAuxStruct18.aux_sym_189 (aux_sym_2072 (U h_step_2559) y),
      mul_le_mul_of_nonneg_right hκ.2.le h_step_25833.le]
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (lt_min aux_sym_6897 (div_pos (sub_pos.2 hη) (by norm_num : (0 : ℝ) < 8)))
  obtain ⟨h_step_38142, h_step_12429⟩ := lt_min_iff.1 hε'
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.norm_list_le_lem_2 (aux_sym_2072 T y) hε
  have hn₁ : 1 ≤ AuxNs1352.logCardSumDef_6 aux_sym_10136 Wo := AuxNs1352.aux_le_lem_10146
  obtain ⟨K₀, hK⟩ := C.liouville L δ
    (ε / ((Fintype.card V : ℝ) ^ 2 * (1 + ∑ u, ‖y u‖) * AuxNs1352.logCardSumDef_6 aux_sym_10136 Wo)) hL hδ
    (div_pos hε (mul_pos (by positivity) (by linarith)))
  obtain ⟨m, hm⟩ := exists_nat_ge ((|K₀| * (Fintype.card V : ℝ) ^ 2 * AuxNs1352.logCardSumDef_6 aux_sym_10136 Wo +
    ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ) /
      ((1 - κ) * ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀ (by linarith)] at hm
  obtain ⟨r, h_step_20693, h_step_24295, hcov⟩ := AuxNs1352.aux_lem_19667 h0 y hR hc (compact_le_of_list_lem C L δ)
    (fun G hG => h_step_7003 G (by linarith [hiso G hG.1 hG.2])) (s := C.F.val (aux_sym_2072 T y) - 2 * ε)
    (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, h_step_26934, h_step_46049, h_step_52044, aux_sym_5417⟩ :=
    AuxNs1352.log_le_lem_179 (Flat.aux_sym_9435 (AuxNs1352.auxDef_9585 y m)) hε h_step_24295 r
  obtain ⟨a, ha, h_step_29285⟩ := hcov ν h_step_26934
  obtain ⟨i₀, -⟩ := h_step_29285 C.F ⟨C.mem, fun l _ => by linarith⟩
  haveI : Nonempty (aux_sym_311 V m) := let v := Classical.arbitrary V
    ⟨⟨(fun _ => Fin.last m, v), fun ⟨q, hq⟩ =>
      Fin.castSucc_ne_last (q v) (by simpa [auxDef_4628] using congrFun hq v)⟩⟩
  obtain ⟨t, ht, h_step_40009⟩ : ∃ t : ℝ, 0 < t ∧ t = (((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ :=
    ⟨_, by positivity, rfl⟩
  have h_step_31800 : (1 : ℝ) ≤ ν := by exact_mod_cast h_step_46049
  have hM : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left m.cast_nonneg
  have hφ : (Fintype.card (aux_sym_311 V m) : ℝ) * ((m : ℝ) + 1) ≤
      (Fintype.card V : ℝ) ^ 2 * ((m : ℝ) + 1) ^ Fintype.card V := by
    exact_mod_cast card_le_lem_90 m
  obtain ⟨H, hH⟩ := AuxNs1352.log_card_exists_of_prime_lem (C.aux_sym_5556 _ C.mem) hT h0 y hh hR hS hU h_step_25833.le
    (Set.Ioo_subset_Icc_self hκ) (fun i => (ha i).1) ht.le aux_sym_5417
    (aux_le_lem_7412 (C := K₀) (n₁ := AuxNs1352.logCardSumDef_6 aux_sym_10136 Wo) (a := h + Real.log R) (by positivity)
      (le_self_pow₀ hM Fintype.card_pos.ne') hφ (by positivity) (by linarith) h_step_31800 hσ (by linarith))
  have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
    rw [Fintype.card_fin]
    exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast h_step_52044.trans ν.le_succ)
  refine aux_le_lem_6361 h_step_40009 hM (by positivity) (by linarith) (by positivity) h_step_31800 (one_le_pow₀ hM)
    hε (by linarith) hf hφ ((mul_le_mul_of_nonneg_left h1 (aux_sym_7701 _)).trans (aux_sym_5417 ν le_rfl))
    (hK _ _ _ _ H S (by exact Integral.aux_sym_3244 fun i =>
                let ⟨_, _, hθ, e⟩ := (ha i).1; e ▸ aux_lem_15708 hT hθ)
      (by exact (AuxNs2818.aux_lem_6773 a i₀).aux_sym_81.aux_sym_356 (ha i₀).2)
      (fun u => by rw [h_step_40009]; exact norm_sum_le_lem_19 y m u)
      (by exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 Fintype.card_pos)
            (one_le_mul_of_one_le_of_one_le h_step_31800 hn₁))
      (AuxNs1352.card_lem_69 a h_step_52044 fun s => t • AuxNs1352.auxDef_9585 y m s) hS
      (fun G hG h_step_52494 => ?_) hH)
  obtain ⟨i, hi⟩ := h_step_29285 G ⟨hG, h_step_52494⟩
  exact (mul_le_mul_of_nonneg_left hi ht.le).trans
    ((C.aux_sym_5556 G hG _ t ht.le).symm.trans_le (G.toAuxStruct18.aux_le_lem_919 a _ i))

end aux_sym_4249.AuxNs65
