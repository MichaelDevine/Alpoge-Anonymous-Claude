module
public import Proofs.Galois.GaloisNumberFieldFinrankLe15
public import Proofs.Measure.MeasureGaloisNumberField322
public import Proofs.Measure.MeasureGaloisNumberField343
public import Proofs.Finset.ExpNnrealFinsetLe2
public import Proofs.Finset.LogFinsetCardNonempty2
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Galois.GaloisNumberFieldAlgHom42

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace aux_sym_7425

open Classical in
theorem aux_le_lem_9062 (hC : distLogSqrtDef_2 L) :
    ∃ aux_sym_6769 : ℕ, ∀ {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {aux_sym_3147 : κ → ℕ}
      [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753] (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753), aux_sym_6769 ≤ c₁ → 20 * c₁ + 1 ≤ c →
    ∀ X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753, AuxNs2909 (fun o i => X i o) →
    let R₁ := (D.N * D.R * D.sc'.T) ^ aux_sym_6769
    let m₁ := (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ aux_sym_6769
    ∃ aux_sym_10926 aux_sym_2552 : w.W.M.F,
      w.IsRat aux_sym_10926 R₁ (D.N * D.aux_sym_2868 + R₁) ∧
      dist aux_sym_10926 (w.nnrealFinsetDef (fun i : κ × Fin D.N => D.aux_sym_4873 i.1) (fun i o => zmodDef_18 (aux_sym_3147 i.1) (X i o))) ≤
        4 * w.aux_sym_9065 * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) ∧
      w.aux_sym_7532 (D.ν X) aux_sym_10926 ≤ D.N * (D.aux_sym_2868 - ∑ p ∈ D.Ps ∪ D.P₂, w.logCardDef_9 p * ∑ α,
        ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)) + m₁ ∧
      w.IsRat aux_sym_2552 R₁ (D.N * D.aux_sym_2374 + R₁) ∧
      dist aux_sym_2552 (w.nnrealFinsetDef (fun i : κ × Fin D.N => D.JB i.1) X) ≤
        4 * w.aux_sym_9065 * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) ∧
      w.aux_sym_7532 (D.ν X) aux_sym_2552 ≤ D.N * (D.aux_sym_2374 - ∑ p ∈ D.Ps ∪ D.P₂, w.logCardDef_9 p * ∑ α,
        (((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)) + m₁ := by

  obtain ⟨c0, hS⟩ := hC
  refine ⟨c0 + 1, ?_⟩
  intro w c c₁ k κ _ _ aux_sym_3147 _ aux_sym_9753 _ D h_step_43568 hc X hX R₁ m₁
  obtain ⟨h_step_22505, hn', h_step_50089, hY', hT', hτ', h_step_166, -, -, aux_sym_7719, hG', h_step_11188, h_step_34429⟩ := D.inner'
  have h_step_49552 : (100 : ℝ) ≤ D.sc.T := D.sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ D.sc.T := by linarith only [h_step_49552]
  have aux_sym_4786 : (0 : ℝ) < D.sc.T := by linarith only [h_step_49552]
  have hTT' : D.sc.T ≤ D.sc'.T := by rw [hT']; exact le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_44204 : (1 : ℝ) ≤ D.sc'.T := le_trans aux_sym_9572 hTT'
  have h_step_21873 : (0 : ℝ) < D.sc'.T := by linarith only [h_step_44204]
  have h_step_54648 : D.sc.T ^ c ≤ D.g.β := D.aux_sym_7415.1.2.2.2.1
  have h_step_10953 : (1 : ℝ) ≤ D.g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_54648
  have h_step_45916 : (0 : ℝ) < D.g.β := by linarith only [h_step_10953]
  have h_step_45884 : (1 : ℝ) ≤ D.g.β * D.sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have hc1 : 1 ≤ c₁ := by omega
  have h_step_40752 : (1 : ℝ) ≤ D.sc.Y := by linarith only [D.sc.aux_le_lem_6323]
  have h_step_33655 : (0 : ℝ) ≤ D.sc.Y := by linarith only [h_step_40752]
  have h_step_41509 : (0 : ℝ) ≤ D.sc.G := by linarith only [D.sc.aux_sym_10381, h_step_49552]
  have hee : D.sc.e ≤ D.sc'.e := le_trans (le_mul_of_one_le_left D.sc.aux_sym_1729.le (one_le_pow₀ h_step_44204)) aux_sym_7719
  have h_step_35702 : D.sc.G ≤ D.sc'.G := le_trans (le_mul_of_one_le_left h_step_41509 (one_le_pow₀ h_step_44204)) hG'
  have h_step_53568 : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.aux_sym_2988
  have h_step_21815 : (100 : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.hundred
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ D.sc.T := by
    have h_step_42554 : w.aux_sym_9065 ^ 10 ≤ D.sc.T := D.aux_sym_7415.2.2.2
    have : w.aux_sym_9065 ≤ w.aux_sym_9065 ^ 10 := le_self_pow₀ (by linarith only [h_step_21815]) (by norm_num)
    linarith only [h_step_53568, this, h_step_42554]
  have aux_sym_1538 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_le_lem_2
  have h_step_33747 : D.N₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ => Q.2.ne_zero
  have h_step_16760 : w.m0 ≠ 0 := w.fld_2853.fld_2322.ne'
  have h_step_4085 : (1 : ℝ) ≤ D.v₁ := le_trans (one_le_pow₀ aux_sym_9572) D.fld_1641
  have h_step_23888 : D.v₁ ≠ 0 := by
    intro h; rw [h] at h_step_4085; norm_num at h_step_4085
  have h_step_51664 : ∀ α, aux_sym_3147 α = w.m0 * D.N₀ * D.u α * D.v₁ := D.fld_1219
  have hu0 : ∀ α, D.u α ≠ 0 := fun α h => NeZero.ne (aux_sym_3147 α) (by rw [h_step_51664 α, h]; ring)
  have h_step_34911 : ∀ α, D.v' α ≠ 0 := fun α h => NeZero.ne aux_sym_9753 (by rw [D.fld_713 α, h, mul_zero])
  haveI : NeZero w.m0 := ⟨h_step_16760⟩
  haveI : NeZero D.v₁ := ⟨h_step_23888⟩
  haveI h_step_12873 : ∀ α, NeZero (D.M α) := fun α => ⟨mul_ne_zero h_step_33747 (hu0 α)⟩
  haveI h_step_36463 : ∀ α, NeZero (D.v' α) := fun α => ⟨h_step_34911 α⟩
  have h_step_41898 : ∀ α, aux_sym_3147 α = D.Ω α * D.v₁ := fun α => by
    rw [h_step_51664 α]; simp only [aux_sym_7425.Ω, aux_sym_7425.M]; ring
  have h_step_12600 : ∀ α, 1 ≤ D.Ω α := fun α => Nat.one_le_iff_ne_zero.mpr
    (mul_ne_zero h_step_16760 (mul_ne_zero h_step_33747 (hu0 α)))
  have h_step_34252 : ∀ α, (D.N₀ : ℝ) ≤ aux_sym_3147 α := fun α => by
    have : D.N₀ ≤ aux_sym_3147 α := by
      rw [h_step_51664 α]
      calc D.N₀ ≤ w.m0 * D.N₀ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h_step_16760)
        _ ≤ w.m0 * D.N₀ * D.u α := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hu0 α))
        _ ≤ w.m0 * D.N₀ * D.u α * D.v₁ := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h_step_23888)
    exact_mod_cast this
  have h_step_18484 : ∀ α, (aux_sym_3147 α : ℝ) ≤ aux_sym_9753 := fun α => by
    have : aux_sym_3147 α ≤ aux_sym_9753 := by rw [D.fld_713 α]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (h_step_34911 α))
    exact_mod_cast this
  have h_step_34892 : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ c ≤ (D.N₀ : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884 ?_) (pow_nonneg h_step_33655 _)) D.fld_2682
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h_step_29079 : D.sc.Y ≤ D.sc.Y ^ D.sc.n := le_self_pow₀ h_step_40752 (by have := D.sc.aux_sym_1418; omega)
  have h_step_13276 : (D.g.β * D.sc'.T) ^ c0 ≤ (D.g.β * D.sc.T) ^ c := by
    rw [hT']
    have hb20 : D.g.β * D.sc.T ^ 20 ≤ (D.g.β * D.sc.T) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 (by norm_num)) (by positivity)
    exact le_trans (pow_le_pow_left₀ (by positivity) hb20 c0)
      (by rw [← pow_mul]; exact pow_le_pow_right₀ h_step_45884 (by omega))
  have h_step_3134 : D.sc'.T ^ c0 ≤ D.sc.T ^ c := by
    rw [hT', ← pow_mul]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_42554 : (10 : ℝ) * Fintype.card w.D * D.g.β ≤ (D.g.β * D.sc.T) ^ c := by
    have h2 : (D.g.β * D.sc.T) ^ 2 ≤ (D.g.β * D.sc.T) ^ c := pow_le_pow_right₀ h_step_45884 (by omega)
    have h3 : 10 * Fintype.card w.D * D.g.β ≤ (D.g.β * D.sc.T) ^ 2 := by
      have h4 : (10 : ℝ) * Fintype.card w.D * D.g.β ≤ 10 * D.sc.T * D.g.β := by gcongr
      have h5 : D.sc.T ≤ D.g.β * D.sc.T := le_mul_of_one_le_left aux_sym_4786.le h_step_10953
      have aux_sym_10106 : 10 * (D.g.β * D.sc.T) ≤ (D.g.β * D.sc.T) * (D.g.β * D.sc.T) :=
        mul_le_mul_of_nonneg_right (by linarith only [h5, h_step_49552]) (by positivity)
      calc (10 : ℝ) * Fintype.card w.D * D.g.β ≤ 10 * D.sc.T * D.g.β := h4
        _ = 10 * (D.g.β * D.sc.T) := by ring
        _ ≤ (D.g.β * D.sc.T) ^ 2 := by rw [sq]; exact aux_sym_10106
    linarith only [h2, h3]
  have h_step_40079 : ∀ x : ℝ, (D.N₀ : ℝ) ≤ x → 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n ≤ D.sc'.τ * x := by
    intro x hx
    have h_step_18680 : 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β ≤ x := by
      refine le_trans ?_ (le_trans h_step_34892 hx)
      calc 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β = D.sc.Y ^ D.sc.n * (10 * Fintype.card w.D * D.g.β) := by
            ring
        _ ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ c := mul_le_mul_of_nonneg_left h_step_42554 (pow_nonneg h_step_33655 D.sc.n)
    calc 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n
          = D.g.β⁻¹ * (10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β) := by field_simp
      _ ≤ D.sc'.τ * x := mul_le_mul h_step_166 h_step_18680 (by positivity) (le_trans (by positivity) h_step_166)
  have hA' : ∀ α, ∃ J' : w.AuxNs3805 D.aux_sym_1257 1 (aux_sym_3147 α) (D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_3831, J'.Y = (D.aux_sym_4873 α).Y := by
    intro α
    obtain ⟨J₁, hJ₁⟩ := AuxNs1686.AuxNs3805.aux_decl_337 w (D.aux_sym_4873 α) (sc' := D.aux_sym_1257)
      (D.ω₁'.trans (h_step_22505.trans D.ω₁.symm)) (D.n₁'.trans D.n₁.symm) (D.fld_640.trans (h_step_50089.trans D.lo₁.symm))
      (D.Y₁'.trans (hY'.trans D.Y₁.symm)) (by rw [D.T₁, D.T₁']; exact hTT') (by rw [D.e₁, D.e₁']; exact hee)
      (by rw [D.G₁, D.aux_sym_3778]; exact h_step_35702) (by rw [D.τ₁, D.τ₁']; exact hτ')
      (by
        rw [D.Y₁', D.n₁', D.τ₁', hY']
        have := h_step_40079 (aux_sym_3147 α) (h_step_34252 α)
        have h_step_15453 : 10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ 1 ≤ 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n := by
          rw [pow_one]; gcongr
        linarith only [this, h_step_15453])
    obtain ⟨J₂, h_step_18401⟩ := AuxNs1686.AuxNs3805.eq_of_nnreal_lem_420 w J₁ (D.g.aux_eq_lem_14381 (D.tiles α).2.2).symm
    exact ⟨J₂, h_step_18401.trans hJ₁⟩
  choose h_step_46472 h_step_24608 using hA'
  have hB' : ∀ α, ∃ J' : w.AuxNs3805 D.sc' D.σ aux_sym_9753 ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_3831, J'.Y = (D.JB α).Y := by
    intro α
    obtain ⟨J₁, hJ₁⟩ := AuxNs1686.AuxNs3805.aux_decl_337 w (D.JB α) (sc' := D.sc') h_step_22505 hn' h_step_50089 hY' hTT' hee h_step_35702 hτ'
      (by rw [hY', hn']; exact h_step_40079 aux_sym_9753 (le_trans (h_step_34252 α) (h_step_18484 α)))
    obtain ⟨J₂, h_step_18401⟩ := AuxNs1686.AuxNs3805.eq_of_nnreal_lem_420 w J₁
      ((D.aux_sym_8806 α).aux_eq_lem_8015 (le_trans (D.tiles α).2.1 (D.tiles α).2.2)).symm
    exact ⟨J₂, h_step_18401.trans hJ₁⟩
  choose h_step_19277 h_step_4498 using hB'
  have h_step_48980 : w.AuxNs3444 c0 D.aux_sym_1257 D.g :=
    AuxNs1686.AuxNs3444.mono w (by omega) (AuxNs1686.AuxNs3444.aux_lem_8318 w h_step_34429 D.ω₁' D.T₁' D.e₁' D.τ₁' D.fld_640 D.Y₁')
  have h_step_36543 : w.AuxNs3444 c0 D.sc' D.g := AuxNs1686.AuxNs3444.mono w (by omega) h_step_34429
  have h_step_50127 : D.R ≤ D.sc'.G := by
    calc D.R ≤ D.R ^ c := le_self_pow₀ D.fld_1170 (by omega)
      _ ≤ D.g.β := D.fld_1215
      _ ≤ D.g.β * D.sc'.T := le_mul_of_one_le_right h_step_45916.le h_step_44204
      _ ≤ (D.g.β * D.sc'.T) ^ c₁ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_step_10953 h_step_44204) (by omega)
      _ ≤ D.sc'.G := h_step_11188
  have h_step_6555 : D.z ≤ D.sc'.T := le_trans D.aux_sym_7790 hTT'
  have h_step_54082 : (1 : ℝ) ≤ aux_sym_9753 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne aux_sym_9753)
  have h_step_18726 : 0 ≤ D.z := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_step_54082)) D.log_card_fld_2
  have h_step_24792 : (Fintype.card κ : ℝ) ≤ D.sc'.T := le_trans D.card_le hTT'
  have h_step_9045 : ∀ α, (D.Ω α : ℝ) * D.sc'.T ^ c0 ≤ aux_sym_3147 α := fun α => by
    rw [h_step_41898 α]; push_cast
    exact mul_le_mul_of_nonneg_left (le_trans h_step_3134 D.fld_1641) (Nat.cast_nonneg _)
  have h_step_24588 : ∀ α, (D.Ω α : ℝ) * D.sc'.T ^ c0 ≤ aux_sym_9753 := fun α => le_trans (h_step_9045 α) (h_step_18484 α)
  have hPs : ∀ p ∈ D.Ps ∪ D.P₂, ((p.1.P : ℕ) : ℝ) ≤ D.sc'.T := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
      exact le_trans (le_self_pow₀ h1 w.card_lem_2.ne') (le_trans (D.fld_2683 p hp).2.2.1 hTT')
    · exact le_trans ((D.fld_1685 _ ((iff_of_finset_lem_12 D.Qs p).1 hp)).2.2.1) hTT'
  obtain ⟨π, hπ⟩ := D.aux_lem_15662 hc
  have hπ' : ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.aux_sym_7517 p ≠ ⊥ ∧ D.aux_sym_7517 p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c0 * ((Ideal.absNorm (D.aux_sym_7517 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := hπ p hp
    refine ⟨h1, h2, h3, h4, h5, aux_sym_10106, fun α => le_trans ?_ (h7 α)⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_step_44204 (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h_step_2048 : ∀ α p, D.aux_sym_4639 α p = 0 ∨ D.g.β / D.sc'.T ≤ D.aux_sym_4639 α p ∧ D.aux_sym_4639 α p ≤ D.g.β * D.sc'.T := by
    intro α p
    have aux_sym_2075 : D.g.β / D.sc'.T ≤ D.g.β / D.sc.T := div_le_div_of_nonneg_left h_step_45916.le aux_sym_4786 hTT'
    have hmul : D.g.β * D.sc.T ≤ D.g.β * D.sc'.T := mul_le_mul_of_nonneg_left hTT' h_step_45916.le
    unfold aux_sym_7425.aux_sym_4639
    split_ifs
    · rcases D.aux_sym_2501 α p with h | ⟨h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨le_trans aux_sym_2075 h3, le_trans h4 hmul⟩
    · exact Or.inr ⟨le_trans aux_sym_2075 D.fld_720, le_trans D.fld_1901 hmul⟩
    · exact Or.inl rfl
  have h_step_21284 : ∀ α p, D.aux_sym_4639 α p ≤ D.auxDef_821 p := by
    intro α p
    unfold aux_sym_7425.aux_sym_4639 aux_sym_7425.auxDef_821
    split_ifs
    · exact D.aux_sym_842 α p
    · exact le_rfl
    · exact le_rfl
  have h_step_3086 : ∀ p, 0 ≤ D.auxDef_821 p := by
    intro p
    unfold aux_sym_7425.auxDef_821
    split_ifs
    · exact D.fld_1562 p
    · exact le_trans (div_nonneg h_step_45916.le aux_sym_4786.le) D.fld_720
    · exact le_rfl
  have h_step_38920 : D.sc'.T ^ c0 ≤ D.N := le_trans (pow_le_pow_right₀ h_step_44204 (by omega)) D.aux_sym_3267
  have h_step_11470 : (D.N : ℝ) ≤ D.g.β := by
    have h1 : D.sc'.T ^ c₁ + 1 ≤ D.sc.T ^ c := by
      rw [hT', ← pow_mul]
      have h2 : (1 : ℝ) ≤ D.sc.T ^ (20 * c₁) := one_le_pow₀ aux_sym_9572
      have h3 : D.sc.T ^ (20 * c₁ + 1) ≤ D.sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
      have h4 : D.sc.T ^ (20 * c₁ + 1) = D.sc.T ^ (20 * c₁) * D.sc.T := pow_succ _ _
      nlinarith only [h2, h3, h4, h_step_49552]
    linarith only [D.aux_sym_9794, h1, h_step_54648]
  have h_step_28641 : ∀ α, Real.log (Fintype.card (w.D → ZMod (D.v' α))) ≤ D.z := by
    intro α
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) D.log_card_fld_2
    have hv1 : (1 : ℝ) ≤ D.v' α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (h_step_34911 α)
    refine Real.log_le_log (by linarith only [hv1]) ?_
    have : D.v' α ≤ aux_sym_9753 :=
      le_trans (Nat.le_mul_of_pos_left _ (NeZero.pos (aux_sym_3147 α))) (D.fld_713 α).symm.le
    exact_mod_cast this
  have h_step_34539 : ∀ _ : κ, Real.log (Fintype.card Unit) ≤ D.z := fun _ => by simp [h_step_18726]
  have h_step_46586 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (aux_sym_3147 α) ≤ D.z := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast NeZero.pos (aux_sym_3147 α)) (h_step_18484 α))
      (Nat.cast_nonneg _)) D.log_card_fld_2
  have h_step_47213 : ∀ _ : κ, (Fintype.card w.D : ℝ) * Real.log aux_sym_9753 ≤ D.z := fun _ => D.log_card_fld_2
  have h_step_31416 : ∀ α, D.aux_sym_1257.Y ^ D.aux_sym_1257.n * (D.g.β * D.aux_sym_1257.T) ^ c0 ≤ aux_sym_3147 α := by
    intro α
    rw [D.Y₁', D.n₁', D.T₁', hY', pow_one]
    exact le_trans (mul_le_mul h_step_29079 h_step_13276 (by positivity) (pow_nonneg h_step_33655 _)) (le_trans h_step_34892 (h_step_34252 α))
  have h_step_51172 : ∀ _ : κ, D.sc'.Y ^ D.sc'.n * (D.g.β * D.sc'.T) ^ c0 ≤ aux_sym_9753 := by
    intro α
    rw [hY', hn']
    exact le_trans (mul_le_mul_of_nonneg_left h_step_13276 (pow_nonneg h_step_33655 _))
      (le_trans h_step_34892 (le_trans (h_step_34252 α) (h_step_18484 α)))
  have hfA : ∀ α i, (D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).f i ≤ D.aux_sym_1257.n := by
    intro α i; rw [D.n₁']; simp only [aux_sym_6503.aux_sym_4361]; split_ifs <;> omega
  have hfB : ∀ α i, ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).f i ≤ D.sc'.n := by
    intro α i
    rw [hn']
    simp only [AuxStruct14.auxDef_13255, AuxStruct14.aux_sym_8131]
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (le_trans ((D.aux_sym_8806 α).anti (Nat.zero_le i)) (D.fld_350 α))
    · exact Nat.zero_le _
  have h_step_25824 : ∀ α, (D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).AuxNs1162 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) := by
    intro α i _ _ hf
    simp only [aux_sym_6503.aux_sym_4361] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * D.g.η ≤ (D.aux_sym_6470 α : ℝ) * D.g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi.2) D.g.fld_2681.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) h_step_45916.le
    · exact absurd rfl hf
  have h_step_28523 : ∀ α, ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).AuxNs1162 (D.g.β * Real.exp (D.iA α * D.g.η)) := by
    intro α i _ _ hf
    simp only [AuxStruct14.auxDef_13255] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * D.g.η ≤ (D.iA α : ℝ) * D.g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) D.g.fld_2681.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) h_step_45916.le
    · exact absurd rfl hf
  have h_step_43301 : AuxNs2909 fun o (k : κ × Fin D.N) =>
      ((fun k o => zmodDef_18 (aux_sym_3147 k.1) (X k o)) k o, (fun k o => auxDef_9061 (aux_sym_3147 k.1) (D.v' k.1) (X k o)) k o) :=
    zmod_lem_20 (m0 := w.m0) (v₁ := D.v₁) (M := fun k : κ × Fin D.N => D.M k.1)
      (v' := fun k : κ × Fin D.N => D.v' k.1) (aux_sym_3147 := fun k : κ × Fin D.N => aux_sym_3147 k.1)
      (fun k => by rw [h_step_51664 k.1]; simp only [aux_sym_7425.M]; ring) (fun k => D.fld_713 k.1) hX
  have h_step_6070 : AuxNs2909 fun o (k : κ × Fin D.N) => (X k o, (fun (_ : κ × Fin D.N) (_ : aux_sym_1797) => ()) k o) :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hX
      (Equiv.piCongrRight fun _ : κ × Fin D.N => (Equiv.prodPUnit (aux_sym_8728 w.D aux_sym_9753)).symm)
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := eq_of_finset_lem_71 _ _
  have hnA : ∀ p ∈ D.Ps ∪ D.P₂, (D.ν X).n p = (w.aux_sym_195 p).aux_sym_344 (aux_sym_4518 Finset.univ fun k : κ × Fin D.N =>
      (D.aux_sym_4639 k.1 p).toNNReal • aux_sym_9505 w.W (fun o => (Ideal.Quotient.mk (D.aux_sym_7517 p)
        (w.algHomDef_175 1 (fun o => zmodDef_18 (aux_sym_3147 k.1) (X k o)) o), auxDef_12181 (D.Ω k.1) (zmodDef_18 (aux_sym_3147 k.1) (X k o)),
          auxDef_9061 (aux_sym_3147 k.1) (D.v' k.1) (X k o)))) := by
    intro p hp
    rw [aux_sym_7425.ν, eq_of_finset_lem_337 _ hp]
    exact congrArg _ (D.ideal_finset_eq_lem_4 hX hp).symm
  have hnB : ∀ p ∈ D.Ps ∪ D.P₂, (D.ν X).n p = (w.aux_sym_195 p).aux_sym_344 (aux_sym_4518 Finset.univ fun k : κ × Fin D.N =>
      (D.aux_sym_4639 k.1 p).toNNReal • aux_sym_9505 w.W (fun o => (Ideal.Quotient.mk (D.aux_sym_7517 p) (w.algHomDef_175 D.σ (X k) o),
        auxDef_12181 (D.Ω k.1) (X k o), ()))) := by
    intro p hp
    rw [aux_sym_7425.ν, eq_of_finset_lem_337 _ hp]
    exact congrArg _ (D.ideal_finset_eq_lem_3 hX hp).symm
  obtain ⟨aux_sym_10926, h_step_30015, h_step_25387, h_step_17526⟩ := hS w D.aux_sym_1257 D.g h_step_48980 1 κ (by rw [D.T₁']; exact h_step_24792)
    (fun α => D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)) hfA (fun α => D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) h_step_25824
    aux_sym_3147 D.z h_step_31416 h_step_46586 (by rw [D.T₁']; exact h_step_6555) h_step_46472 D.R D.aux_sym_2868 D.ε (AuxNs5885.of_nnreal_lem_487 w h_step_24608 D.fld_2269)
    D.fld_1170 (by rw [D.aux_sym_3778]; exact h_step_50127) (by rw [D.aux_sym_3778]; exact le_trans D.fld_2223 h_step_35702) D.fld_412 D.aux_sym_4997
    D.Ω h_step_12600 (by rw [D.T₁']; exact h_step_9045) (D.Ps ∪ D.P₂) (by rw [D.T₁']; exact hPs) π D.aux_sym_7517
    (by rw [D.T₁']; exact hπ') D.aux_sym_4639 D.auxDef_821 (by rw [D.T₁']; exact h_step_2048) h_step_21284 h_step_3086 D.N
    (by rw [D.T₁']; exact h_step_38920) h_step_11470 (fun α => w.D → ZMod (D.v' α)) h_step_28641
    (fun k o => zmodDef_18 (aux_sym_3147 k.1) (X k o)) (fun k o => auxDef_9061 (aux_sym_3147 k.1) (D.v' k.1) (X k o)) h_step_43301 (D.ν X) hsupp hnA
  obtain ⟨aux_sym_2552, h_step_29248, h_step_10743, h_step_47865⟩ := hS w D.sc' D.g h_step_36543 D.σ κ h_step_24792
    (fun α => (D.aux_sym_8806 α).auxDef_13255 (D.iA α)) hfB (fun α => D.g.β * Real.exp (D.iA α * D.g.η)) h_step_28523
    (fun _ => aux_sym_9753) D.z h_step_51172 h_step_47213 h_step_6555 h_step_19277 D.R D.aux_sym_2374 D.ε (AuxNs5885.of_nnreal_lem_487 w h_step_4498 D.fld_2788)
    D.fld_1170 h_step_50127 (le_trans D.fld_1637 h_step_35702) D.fld_412 D.aux_sym_4997
    D.Ω h_step_12600 h_step_24588 (D.Ps ∪ D.P₂) hPs π D.aux_sym_7517 hπ' D.aux_sym_4639 D.auxDef_821 h_step_2048 h_step_21284 h_step_3086 D.N h_step_38920 h_step_11470
    (fun _ => Unit) h_step_34539 X (fun _ _ => ()) h_step_6070 (D.ν X) hsupp hnB
  have h_step_9579 : (1 : ℝ) ≤ D.N * D.R * D.sc'.T := by
    have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.aux_sym_2120
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 D.fld_1170) h_step_44204
  have hR₁ : (D.N * D.R * D.sc'.T) ^ c0 ≤ R₁ := pow_le_pow_right₀ h_step_9579 (Nat.le_succ _)
  have h_step_28299 : (1 : ℝ) ≤ Real.log (D.g.β * D.sc'.G) := by
    have h_step_298 : (100 : ℝ) ≤ D.sc'.G := le_trans (le_trans h_step_49552 hTT') D.sc'.aux_sym_10381
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith only [this, h_step_298, h_step_10953]
  have hm₁ : (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ c0 ≤ m₁ :=
    pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_step_9579 h_step_28299) (Nat.le_succ _)
  have h_step_33555 : w.nnrealFinsetDef (fun k : κ × Fin D.N => h_step_46472 k.1) (fun k o => zmodDef_18 (aux_sym_3147 k.1) (X k o)) =
      w.nnrealFinsetDef (fun i : κ × Fin D.N => D.aux_sym_4873 i.1) (fun i o => zmodDef_18 (aux_sym_3147 i.1) (X i o)) := by
    simp only [AuxNs1686.nnrealFinsetDef, h_step_24608]
  have h_step_8215 : w.nnrealFinsetDef (fun k : κ × Fin D.N => h_step_19277 k.1) X = w.nnrealFinsetDef (fun i : κ × Fin D.N => D.JB i.1) X := by
    simp only [AuxNs1686.nnrealFinsetDef, h_step_4498]
  rw [D.T₁'] at h_step_30015 h_step_25387 h_step_17526
  rw [D.aux_sym_3778] at h_step_17526
  rw [h_step_33555] at h_step_25387
  rw [h_step_8215] at h_step_10743
  exact ⟨aux_sym_10926, aux_sym_2552, Ext.IsRat.mono h_step_30015 hR₁ (add_le_add le_rfl hR₁), h_step_25387, le_trans h_step_17526 (add_le_add le_rfl hm₁),
    Ext.IsRat.mono h_step_29248 hR₁ (add_le_add le_rfl hR₁), h_step_10743, le_trans h_step_47865 (add_le_add le_rfl hm₁)⟩

theorem exp_le_lem_51 {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {aux_sym_3147 : κ → ℕ}
    [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753] (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753) {p : aux_sym_360 L} (hp : p ∈ D.P₂) (α : κ) :
    (1 - D.g.η) * (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η) - D.g.β * Real.exp (D.iA α * D.g.η)) ≤
        (D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) ∧
      0 ≤ ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) := by
  have hnot : p ∉ D.Ps := fun h => Finset.disjoint_left.mp D.aux_lem_27319 h hp
  have h_step_2048 : D.aux_sym_4639 α p = D.a₂ := by simp only [aux_sym_4639, if_neg hnot, if_pos hp]
  have hQ : p.1.P ∈ D.Qs := (iff_of_finset_lem_12 D.Qs p).1 hp
  have aux_sym_4786 : (0 : ℝ) < D.sc.T := by linarith only [D.sc.aux_sym_5686]
  have ha : 0 ≤ D.a₂ := le_trans (div_nonneg D.g.fld_2271.le aux_sym_4786.le) D.fld_720
  rw [h_step_2048]
  refine ⟨(exp_le_lem_77 D.g (D.tiles α).2.2 ((D.fld_1685 _ hQ).2.2.2 α) (D.exp_fld_2 α)).1, ?_⟩
  unfold AuxNs38.aux_sym_5421
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (mul_nonneg D.g.fld_2681.le (NNReal.coe_nonneg _))
    (le_min (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg D.g.fld_2271.le (Real.exp_pos _).le)) ha)

end aux_sym_7425
end aux_sym_9833.Field.AuxNs305
