import Proofs.Finset.NnrealFinsetCardLe15

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open Function

section Extend

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {σ σ' : Type} [Fintype σ] [Fintype σ']

private theorem nnreal_sum_eq_lem_9 {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0)
    (F : σ' → ℝ) : ∑ x, ((extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · simp [extend_apply' _ _ _ hx]
  · rw [hf.extend_apply]

private theorem nnreal_sum_lem_2 [DecidableEq σ'] (S : AuxNs2854 d n) {f : σ → σ'} (hf : Injective
    f)
    (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    AuxNs6801.sumDef_16 S (fun x => ((extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, aux_decl_156 σ' n S.κ (Prod.map f id p) y * b y := by
  simp_rw [AuxNs6801.sumDef_16, mul_assoc, ← Finset.mul_sum]
  exact nnreal_sum_eq_lem_9 (hf.prodMap injective_id) w _

private theorem eq_of_nnreal_lem_322 [DecidableEq σ] [DecidableEq σ'] (S : AuxNs2854 d n) {f : σ → σ'}
    (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    AuxNs6801.nnrealDef_119 S (extend (Prod.map f id) w 0) 0 = AuxNs6801.nnrealDef_119 S w 0 := by
  simp only [AuxNs6801.nnrealDef_119, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [nnreal_sum_lem_2 S hf, AuxNs6801.sumDef_16]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  simp_rw [mul_comm (aux_decl_156 σ' n S.κ _ _), nnreal_sum_eq_lem_9 (hf.prodMap injective_id),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [aux_decl_156, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]
  ring

end Extend

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_eq_of_nnreal_lem_3 {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.auxDef_8140 z a = ∑ p, (a p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * z p.1) := by
  simp only [AuxNs3387.auxDef_8140, AuxNs1028.aux_sym_127, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_le_lem_6160 (h : K.AuxNs6394) {m z : ℝ} (hm : m ≤ K.Q)
    (h_step_18726 : 0 ≤ z) (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.level.κ * z ≤ K.auxDef_482 ^ 2 * (K.J / (K.Q : ℝ) ^ 11) := by
  have h_step_18868 := K.level.fld_2906
  have hκ : K.level.κ ≤ 2 / 5 * K.auxDef_482 ^ 2 := h.aux_sym_406.2.1.trans h.aux_sym_406.2.2
  have hQ := h.aux_lt_lem_1298
  calc m * K.level.κ * z
      ≤ K.Q * (2 / 5 * K.auxDef_482 ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by gcongr
    _ = K.auxDef_482 ^ 2 * ((K.Q : ℝ) ^ 1 * (K.J / (K.Q : ℝ) ^ 12)) := by ring
    _ = _ := by rw [h.aux_eq_lem_14878 K.J (a := 1) (i := 11) (j := 12) rfl]

private theorem sum_le_of_nnreal_lem (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) {ℓ : ℝ}
    (hℓ : K.auxDef_12364 - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : aux_sym_788 dep → ℝ≥0) (p : AuxStruct196 dep × Fin n) :
    (G.wt dep s t p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * auxDef_10393 K dep (auxDef_11022 K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) * ∑ y, aux_decl_156 (auxDef_689 K dep) n K.level.κ
          (Prod.map (auxDef_11022 K dep τ) id p) y * (nnrealDef_115 K dep τ y : ℝ)) +
        (G.wt dep s t p : ℝ) * (K.auxDef_482 ^ 2 * (K.J / (K.Q : ℝ) ^ 11)) := by
  obtain ⟨⟨β, b⟩, j⟩ := p
  set S := ∑ y, aux_decl_156 (auxDef_689 K dep) n K.level.κ
    (Prod.map (auxDef_11022 K dep τ) id ((β, b), j)) y * (nnrealDef_115 K dep τ y : ℝ)
  have hκ := K.level.fld_2906
  have aux_sym_5952 := h.aux_lt_lem_956.le
  have h_step_8739 : ∀ x y, 0 ≤ aux_decl_156 (auxDef_689 K dep) n K.level.κ x y := fun x y => by
    unfold aux_decl_156; split_ifs <;> positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => mul_nonneg (h_step_8739 _ _) (nnrealDef_115 K dep τ y).2
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.auxDef_12364 :=
    div_le_div_of_nonneg_left aux_sym_5952 (h.aux_lt_lem_170 13) (h.aux_le_lem_3917 (by norm_num))
  have h_step_6812 : 0 ≤ ℓ := by linarith
  by_cases hj : (j : ℕ) = G.aux_sym_788.aux_decl_404 β
  swap
  · simp [G.wt, hj]
  suffices key : (((j : ℕ) : ℝ) + 1) * K.level.κ * auxDef_10393 K dep (auxDef_11022 K dep τ (β, b)) ≤
      ℓ * S + K.auxDef_482 ^ 2 * (K.J / (K.Q : ℝ) ^ 11) by
    exact (mul_le_mul_of_nonneg_left key (G.wt dep s t ((β, b), j)).coe_nonneg).trans_eq (by ring)
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := le_trans (by exact_mod_cast j.isLt) h.aux_le_lem_6011
  obtain ⟨h_step_54353, hP0, h_step_52942, h_step_30850, hW⟩ := h.aux_sym_2227
  cases b with
  | true =>
    have hc := aux_le_lem_6160 h hm h_step_54353 (by linarith)
    exact le_add_of_nonneg_of_le (mul_nonneg h_step_6812 hS) hc
  | false =>
    obtain ⟨-, hr, -⟩ := aux_le_lem_6698 hs (G.aux_sym_788.aux_sym_73 β)
    have hr' : (auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
    set r : ℝ := (auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β) : ℝ)
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have h_step_12338 : (((j : ℕ) : ℝ) + 1) * K.level.κ * r ≤ S := by
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun y _ => mul_nonneg (h_step_8739 _ y)
        (nnrealDef_115 K dep τ y).2) (Finset.mem_univ (auxDef_11022 K dep τ (β, false), j)))
      simp [aux_lem_12731 hs, aux_decl_156, nnrealDef_150, hj, r]
    have hz : K.fld_228 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have aux_sym_4352 : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        linarith [h.aux_le_lem_4665 13]
      have h_step_11858 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        rw [← h.aux_eq_lem_14878 K.J (a := 13) (i := 47) (j := 60) rfl, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right aux_sym_4352 (div_nonneg aux_sym_5952 (h.aux_lt_lem_170 60).le)
      linarith [h.aux_le_lem_4366 aux_sym_5952 (i := 12) (j := 47) (by norm_num)]
    have h_step_2591 : 0 ≤ K.fld_228 := by linarith [div_nonneg aux_sym_5952 (h.aux_lt_lem_170 12).le]
    have hc := aux_le_lem_6160 h hm (by positivity) hz
    have h_step_24290 := mul_le_mul hℓ h_step_12338 (by positivity) h_step_6812
    rw [show auxDef_10393 K dep (auxDef_11022 K dep τ (β, false)) = K.fld_228 + r * K.auxDef_12364 from
      aux_eq_lem_3610 β hr]
    nlinarith

theorem nnreal_eq_zero_lem_14 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (N : ℕ)
    (s t : aux_sym_788 dep → ℝ≥0) (ℓ : ℝ) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hℓ : K.auxDef_12364 - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) :
    ∃ a : auxDef_689 K dep × Fin n → ℝ≥0,
      (∀ α j, a (auxDef_11022 K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧
      (∀ x, x.1 ∉ Set.range (auxDef_11022 K dep τ) → a x = 0) ∧
      AuxNs6801.nnrealDef_119 K.level a 0 ≤ N * (K.Q * K.auxDef_482) ∧
      N * (K.auxDef_8140 (auxDef_10393 K dep ∘ auxDef_11022 K dep τ) (G.wt dep s t) -
          2 * K.auxDef_10380 10 * K.auxDef_482 * K.J) ≤
        ℓ * AuxNs6801.sumDef_16 K.level
            (fun x => (a x : ℝ)) fun x => (nnrealDef_115 K dep τ x : ℝ) := by
  have hf := aux_injective_lem_316 hs
  obtain ⟨hgd, hsum⟩ := nnreal_sum_le_lem_2 h hs N s t hst
  refine ⟨extend (Prod.map (auxDef_11022 K dep τ) id) ((N : ℝ≥0) • G.wt dep s t)
    (0 : auxDef_689 K dep × Fin n → ℝ≥0),
    fun α j => (hf.prodMap injective_id).extend_apply _ _ (α, j),
    fun x hx => extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p.1, congrArg Prod.fst hp⟩, ?_, ?_⟩
  · rw [eq_of_nnreal_lem_322 K.level hf]
    refine hgd.trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg)
    nlinarith [mul_pos h.aux_lt_lem_1298 h.aux_lt_lem_508]
  · rw [nnreal_sum_lem_2 K.level hf, sum_eq_of_nnreal_lem_3]
    have hc : K.auxDef_482 ^ 2 * (K.J / (K.Q : ℝ) ^ 11) * (2 * K.Q) =
        2 * K.auxDef_10380 10 * K.auxDef_482 * K.J := by
      have := h.aux_lt_lem_1298.ne'
      rw [K.aux_eq_lem_1283]
      field_simp
    have hle := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => sum_le_of_nnreal_lem h hs hℓ s t p
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hle
    have h_step_42243 := mul_le_mul_of_nonneg_left hsum (by have := h.aux_lt_lem_956; positivity :
      0 ≤ K.auxDef_482 ^ 2 * (K.J / (K.Q : ℝ) ^ 11))
    rw [← hc]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, comp_apply,
      mul_assoc, ← Finset.mul_sum] at hle ⊢
    nlinarith [mul_le_mul_of_nonneg_left hle N.cast_nonneg,
      mul_le_mul_of_nonneg_left h_step_42243 N.cast_nonneg]

end aux_sym_4781.AuxStruct286
