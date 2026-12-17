module

public import Proofs.General.ExpLogNnrealDefs4
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasurableMeasureIntegrableEq29

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs3492.DistLogNs3

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

theorem eq_of_nnreal_lem_412 (P : aux_sym_2427) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0) (h η : ℝ) :
    aux_sym_2427.aux_sym_3831 (fun j k => f (P j k)) h η = fun j μ => f (P.aux_sym_3831 h η j μ) := by
  funext j μ
  unfold aux_sym_2427.aux_sym_3831
  split_ifs <;> simp [hf]

theorem of_nnreal_lem_316 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0)
    (hmono : Monotone f) (hle : ∀ x, x ≤ 1 → f x ≤ 1) : aux_sym_2427.AuxNs149 (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hmono.comp_antitone (h1 k), fun j k => hle _ (h2 j k), fun j k hj => by simp [h3 j k hj, hf],
    fun j k aux_sym_8036 => h4 j k ?_⟩
  intro h0
  apply aux_sym_8036
  simp [h0, hf]

theorem log_lem_49 (r : ℕ) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) (i : ℕ) :
    (logNnrealDef_4 r η k₀ i).AuxNs149 r k₀ ⌈Real.log 2 / η⌉ := by
  have hK : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hη)
  have hr0 : (0 : ℝ≥0) < 5 * (r : ℝ≥0) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [logNnrealDef_4]
    split_ifs with aux_sym_6640 aux_sym_969 hj hj'
    · gcongr
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
  · intro j k
    simp only [logNnrealDef_4]
    split_ifs
    · rw [div_le_one hr0]
      have : r - (i + j) ≤ 5 * r := by omega
      exact_mod_cast this
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
  · intro j k hj
    simp only [logNnrealDef_4]
    have : r - (i + j) = 0 := by omega
    split_ifs with aux_sym_6640 aux_sym_969 hj'
    · simp [this]
    · omega
    · rfl
    · rfl
  · intro j k aux_sym_8036
    by_contra hk
    apply aux_sym_8036
    simp only [logNnrealDef_4]
    rw [if_neg (by omega), if_neg (by omega)]

def nnrealDef_136 {w : AuxNs1686} {sc : AuxStruct286} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    (ζ : ZmodDistLogStruct2 w sc q F) : ZmodDistLogStruct2 w sc q G :=
  e ▸ ζ

theorem eq_of_nnreal_lem_325 {w : AuxNs1686} {sc : AuxStruct286} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    (ζ : ZmodDistLogStruct2 w sc q F) : (nnrealDef_136 e ζ).toAuxStruct302 = ζ.toAuxStruct302 := by
  subst e
  rfl

theorem of_nnreal_lem_396 {w : AuxNs1686} {sc : AuxStruct286} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    {ζ : ZmodDistLogStruct2 w sc q F} (hζ : aux_sym_7357.ZmodNnrealStruct ζ) : aux_sym_7357.ZmodNnrealStruct (nnrealDef_136 e ζ) := by
  subst e
  exact hζ

theorem of_nnreal_lem_118 {w : AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (c : ℝ≥0) {F G : ∀ α, AuxStruct302 w (Γ α)} {e : σ → ℝ} (h : ∀ α, aux_sym_7087 (AuxStruct302.smul c (F α)) (G α) (e α)) :
    aux_sym_7087 (AuxStruct302.smul c (AuxStruct302.aux_decl_151 F)) (AuxStruct302.aux_decl_151 G) (Real.sqrt (∑ α, e α ^ 2)) := by
  intro X hX
  have h2 := aux_sym_7087.aux_decl_151 h X hX
  change dist (AuxStruct302.auxDef_6884 (fun α => AuxStruct302.smul c (F α)) X) (AuxStruct302.auxDef_6884 G X) ≤ _ at h2
  change dist (c • AuxStruct302.auxDef_6884 F X) (AuxStruct302.auxDef_6884 G X) ≤ _
  unfold AuxStruct302.auxDef_6884 at h2 ⊢
  rw [aux_sym_10207.aux_sym_7357.MeasurableMeasureNs120.aux_sym_670]
  exact h2

theorem sqrt_sum_eq_lem_2 {σ : Type} [Fintype σ] {e : ℝ} (he : 0 ≤ e) :
    Real.sqrt (∑ _α : σ, e ^ 2) = e * Real.sqrt (Fintype.card σ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he,
    mul_comm]

theorem aux_eq_lem_1366 {w : AuxNs1686} {Γ : Type} [Fintype Γ] (y : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) :
    (AuxNs207.add (AuxStruct302.aux_sym_8746 0) y).Y X = y.Y X := by
  simp [AuxNs207.add, AuxStruct302.auxDef_12680, AuxStruct302.aux_sym_8746]

end aux_sym_10207.AuxNs259.AuxNs3492.DistLogNs3
