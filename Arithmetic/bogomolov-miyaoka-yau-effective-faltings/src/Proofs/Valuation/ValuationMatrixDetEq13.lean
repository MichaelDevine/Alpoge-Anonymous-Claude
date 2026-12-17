import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

namespace AuxNs3518

theorem aux_eq_lem_11266 {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] (v : Valuation k ℝ≥0)
    (N : Matrix ι ι k) (h : ∀ i j, v (N i j - if i = j then 1 else 0) < 1) : v N.det = 1 := by
  have hd : ∀ i, v (N i i) = 1 := fun i => by
    have h1 : v (N i i - 1) < 1 := by simpa using h i i
    have e : N i i = (N i i - 1) + 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right v (by rwa [map_one]), map_one]
  have hoff : ∀ i j, i ≠ j → v (N i j) < 1 := fun i j hij => by
    simpa [hij] using h i j
  have hle : ∀ i j, v (N i j) ≤ 1 := fun i j => by
    by_cases hij : i = j
    · subst hij; exact (hd i).le
    · exact (hoff i j hij).le
  have h_step_12352 : v (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm ι), Equiv.Perm.sign σ • ∏ i, N (σ i) i) < 1 := by
    refine Valuation.map_sum_lt v one_ne_zero fun σ hσ => ?_
    have hσ1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra hc
      exact hσ1 (Equiv.ext fun i => by_contra fun h => hc ⟨i, h⟩)
    have hp : v (∏ j, N (σ j) j) < 1 := by
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (Finset.prod_le_one fun j _ => hle _ _))
        (hoff _ _ hi)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs] using hp
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1),
    Valuation.map_add_eq_of_lt_left v ?_]
  · simp [map_prod, hd]
  · simpa [map_prod, hd] using h_step_12352

theorem aux_le_lem_104 {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] (v : Valuation k ℝ≥0) (N : Matrix ι ι k)
    (u w : ι → ℝ≥0) (h : ∀ i j, v (N i j) ≤ u i * w j) : v N.det ≤ (∏ i, u i) * ∏ j, w j := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le v fun σ _ => ?_
  have hp : v (∏ i, N (σ i) i) ≤ (∏ i, u i) * ∏ j, w j := by
    rw [map_prod, ← Equiv.prod_comp σ u, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs] using hp

end AuxNs3518

open AuxNs3518 in
theorem aux_lem_13586 : AuxNs3518 := by
  intro _T hML h_step_27164 h_step_14710 L Ω F _ _ _ _ _ _ t hB X b S M hM P hP n G c κ hκ h_step_9480 hc hG
  have hball : ∀ q, q ∈ aux_decl_65 X b.1 2 ↔ ∀ β, q * M.gen X β ^ 2 ∈ M.AuxStruct4 β :=
    (h_step_27164 L Ω F t hB X b S M hM 2).1
  have h_step_31574 : ∀ β : P, ∃ η : F, η ∈ aux_decl_65 X b.1 2 ∧ ∀ β' : P,
      M.ev β' (η * M.gen X β' ^ 2) = if β = β' then 1 else 0 := by
    intro β
    obtain ⟨η, h1, h2, h3⟩ := hP.free β β.2
    refine ⟨η, ⟨h1, h2⟩, fun β' => ?_⟩
    simp only [AuxStruct285.ev]
    rw [h3 β' β'.2]
    by_cases h_step_51704 : β = β'
    · subst h_step_51704; simp
    · have hbb' : ¬ (β' : S.aux_sym_10325) = β := fun e => h_step_51704 (Subtype.ext e.symm)
      simp [h_step_51704, hbb']
  choose η h_step_20871 h_step_19185 using h_step_31574
  have h_step_50466 : ∀ β : P, ∃ H : Fin n → Ω, (∀ j, b.1 (H j) ≤ 1) ∧ ∑ j, H j • G j = κ • η β := by
    intro β
    have h1 := hG _ (h_step_20871 β)
    rw [aux_eq_lem_9179, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨H, hH⟩ := h1
    exact ⟨fun j => H j, fun j => (H j).2, hH⟩
  choose H h_step_6656 h_step_43708 using h_step_50466
  have h_step_47938 : ∀ β : P, ∃ l : F →ₗ[Ω] Ω, ∀ a ∈ M.AuxStruct4 β, b.1 (l a - algebraMap L Ω (M.ev β a)) < 1 ∧
      (auxDef_5431 M β a ↔ b.1 (l a) ≤ M.v (S.aux_sym_2786 β).1 (M.par β)) := fun β => by
    obtain ⟨l, -, hl⟩ := h_step_14710 L Ω F t hB X b S M hM β (hP.sub β.2)
    exact ⟨l, hl⟩
  choose l hl using h_step_47938
  let A : Matrix P (Fin n) Ω := fun β j => H β j
  let B : Matrix (Fin n) P Ω := fun j β' => l β' (G j * M.gen X β' ^ 2)
  let N : Matrix P P Ω := fun β β' => l β' (η β * M.gen X β' ^ 2)
  have hAB : A * B = κ • N := by
    ext β β'
    show ∑ j, H β j * l β' (G j * M.gen X β' ^ 2) = κ * l β' (η β * M.gen X β' ^ 2)
    symm
    calc κ * l β' (η β * M.gen X β' ^ 2) = l β' ((κ • η β) * M.gen X β' ^ 2) := by
          rw [smul_mul_assoc, map_smul, smul_eq_mul]
      _ = ∑ j, l β' ((H β j • G j) * M.gen X β' ^ 2) := by
          rw [← h_step_43708 β, Finset.sum_mul, map_sum]
      _ = ∑ j, H β j * l β' (G j * M.gen X β' ^ 2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_mul_assoc, map_smul, smul_eq_mul]
  have hN : b.1 N.det = 1 := by
    refine aux_eq_lem_11266 b.1 N fun β β' => ?_
    have hO := (hball _).1 (h_step_20871 β) β'
    have h1 := (hl β' _ hO).1
    rw [h_step_19185 β β'] at h1
    by_cases h_step_51704 : β = β'
    · simpa [N, h_step_51704] using h1
    · simpa [N, h_step_51704] using h1
  have aux_sym_6395 : (A * B).det ≠ 0 := by
    rw [hAB, Matrix.det_smul]
    refine mul_ne_zero (pow_ne_zero _ hκ) fun h0 => ?_
    rw [h0, map_zero] at hN
    exact zero_ne_one hN
  obtain ⟨σ, hσ, hle⟩ := hML Ω P (Fin n) b.1 A B (fun β j => h_step_6656 β j) aux_sym_6395
  rw [hAB, Matrix.det_smul, map_mul, map_pow, hN, mul_one] at hle
  have h_step_50523 : ∀ j (β' : P), b.1 (l β' (G j * M.gen X β' ^ 2)) ≤
      (b.1 (c j))⁻¹ * M.v (S.aux_sym_2786 β').1 (M.par β') := by
    intro j β'
    obtain ⟨hc0, -, aux_sym_7077⟩ := hc j
    have hmem := (iff_of_finset_lem_3 X b.1 M P _).1 aux_sym_7077
    have hO := (hball _).1 hmem.1 β'
    have aux_sym_5952 : auxDef_5431 M β' (c j • G j * M.gen X β' ^ 2) := hmem.2 β' β'.2
    have h2 := ((hl β' _ hO).2).1 aux_sym_5952
    rw [smul_mul_assoc, map_smul, smul_eq_mul, map_mul] at h2
    rw [le_inv_mul_iff₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0))]
    exact h2
  have key := hle.trans (aux_le_lem_104 b.1 (B.submatrix σ id) (fun β => (b.1 (c (σ β)))⁻¹)
    (fun β' => M.v (S.aux_sym_2786 β'.1).1 (M.par β')) fun β β' => h_step_50523 _ _)
  have h_step_12434 : 0 < ∏ β, b.1 (c (σ β)) :=
    Finset.prod_pos fun β _ => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hc _).1)
  rw [Finset.prod_inv_distrib, le_inv_mul_iff₀ h_step_12434] at key
  have hK : 0 < (b.1 κ : ℝ) := by
    exact_mod_cast pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hκ)
  have hC : ∀ j, 0 < (b.1 (c j) : ℝ) := fun j => by
    exact_mod_cast pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hc j).1)
  have aux_sym_4918 : (b.1 κ : ℝ) ^ Fintype.card P * ∏ β, (b.1 (c (σ β)) : ℝ) ≤
      ∏ β : P, (M.v (S.aux_sym_2786 β.1).1 (M.par β) : ℝ) := by
    have := key
    rw [mul_comm] at this
    exact_mod_cast this
  have hpos : 0 < (b.1 κ : ℝ) ^ Fintype.card P * ∏ β, (b.1 (c (σ β)) : ℝ) :=
    mul_pos (pow_pos hK _) (Finset.prod_pos fun β _ => hC _)
  have hT : ∀ β ∈ (Finset.univ : Finset P), (M.v (S.aux_sym_2786 β.1).1 (M.par β) : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.1 (hpos.trans_le aux_sym_4918).ne'
  have aux_sym_5417 := Real.log_le_log hpos aux_sym_4918
  rw [Real.log_mul (pow_pos hK _).ne' (Finset.prod_pos fun β _ => hC _).ne', Real.log_pow,
    Real.log_prod fun β _ => (hC _).ne', Real.log_prod hT] at aux_sym_5417
  have hpn : (Fintype.card P : ℝ) ≤ n := by
    exact_mod_cast (Fintype.card_le_of_injective σ hσ).trans (Fintype.card_fin n).le
  have h_step_10913 : 0 ≤ -Real.log (b.1 κ : ℝ) := neg_nonneg.2 (Real.log_nonpos hK.le (by exact_mod_cast h_step_9480))
  have hsub : ∑ β : P, -Real.log (b.1 (c (σ β)) : ℝ) ≤ ∑ j, -Real.log (b.1 (c j) : ℝ) := by
    have e := Finset.sum_map (Finset.univ : Finset P) ⟨σ, hσ⟩ fun j => -Real.log (b.1 (c j) : ℝ)
    simp only [Function.Embedding.coeFn_mk] at e
    rw [← e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
      neg_nonneg.2 (Real.log_nonpos (hC j).le (by exact_mod_cast (hc j).2.1))
  have hmul := mul_le_mul_of_nonneg_right hpn h_step_10913
  simp only [AuxStruct121.aux_sym_272, aux_sym_6360]
  rw [← Finset.sum_coe_sort P]
  simp only [Finset.sum_neg_distrib] at hsub ⊢
  nlinarith

end aux_sym_5167.AuxNs6225.Loc
