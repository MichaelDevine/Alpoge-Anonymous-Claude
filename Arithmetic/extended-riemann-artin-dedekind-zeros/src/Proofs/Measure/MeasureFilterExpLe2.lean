module
public import Proofs.Measure.MeasureZmodFilterLe40
public import Proofs.Measure.MeasureZmodFilter15
public import Proofs.Measure.MeasureFilterDistLe32
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.ZMod.ZmodNnreal9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem aux_le_lem_7465 {Θ T : ℝ} {K j r : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ K ≤ T) (hr : r ≠ 0) (hj : j * r ≤ K) :
    Θ ^ j ≤ T ^ (1 / r : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ j = ((Θ ^ j) ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hr).symm
    _ ≤ (Θ ^ K) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hΘ hj) (by positivity)
    _ ≤ T ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT (by positivity)
    _ = T ^ (1 / r : ℝ) := by rw [one_div]

theorem log_le_lem_326 {Θ T : ℝ} {K : ℕ} (hΘ : 100 ≤ Θ) (hT : Θ ^ K ≤ T) (hK : 20000 ≤ K) :
    T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ) := by
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_7377 : Θ ^ 10 ≤ T ^ (1 / 2000 : ℝ) := by
    have h := aux_le_lem_7465 (j := 10) (r := 2000) h_step_36657 hT (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  set x := T ^ (1 / 2000 : ℝ) with hx
  have hxpos : 0 < x := by positivity
  have hsq : T ^ (1 / 1000 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have aux_sym_5417 : Real.log x = 1 / 2000 * Real.log T := Real.log_rpow aux_sym_4786 _
  have h_step_13788 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have h_step_34892 : (42001 : ℝ) ≤ x :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 10)) h_step_7377
  rw [hsq]
  nlinarith

theorem aux_le_lem_3605 {τ h : ℝ} (h_step_13602 : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hh : τ * h ≤ 1) : aux_sym_406 τ h ≤ 2 := by
  unfold aux_sym_406
  have aux_sym_4030 : τ ^ ((3 : ℝ) / 4) ≤ 1 := Real.rpow_le_one h_step_13602 hτ₁ (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.sqrt_le_sqrt (by linarith)

theorem aux_le_lem_1483 {sc : AuxStruct286} {k : ℕ} (hk : k ≤ 6) : aux_sym_7357.aux_decl_302 sc k * sc.T ^ (1 / 2000 : ℝ) ≤ 1 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  unfold aux_sym_7357.aux_decl_302
  rw [← Real.rpow_add aux_sym_4786]
  apply Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572
  have : (1 / 3 : ℝ) ^ 6 ≤ (1 / 3 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  norm_num at this ⊢
  linarith

theorem aux_le_lem_3447 (sc : AuxStruct286) (k : ℕ) : 0 < aux_sym_7357.aux_decl_302 sc k ∧ aux_sym_7357.aux_decl_302 sc k ≤ 1 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  refine ⟨Real.rpow_pos_of_pos aux_sym_4786 _, Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 ?_⟩
  have : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := by positivity
  linarith

end aux_sym_10207.AuxNs77.AuxNs909

namespace aux_sym_10207.AuxNs77.AuxNs909

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem finset_mem_lem_4 {g : aux_sym_6503} {i₀ kl aux_sym_2565 k row j : ℕ} {μ : ℝ} (h : nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565), μ ∈ g.aux_sym_2084 i := by
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  apply h
  unfold nnrealFinsetIndicatorDef_4
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · simp [Set.indicator, aux_sym_8036 i hi]
  · rfl

theorem aux_exists_lem_363 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {i₀ kl aux_sym_2565 m q : ℕ} [NeZero q] (hK : i₀ + aux_sym_2565 ≤ g.K)
    (hs : AuxNs2680 w sc g i₀ kl aux_sym_2565 m q) (d row : ℕ) :
    ∃ ζ : ZmodDistLogStruct2 w sc q (nnrealDef_218 g i₀ kl aux_sym_2565 m d row), aux_sym_7357.ZmodNnrealStruct ζ := by
  obtain ⟨hst, hon, hle⟩ := aux_le_lem_164 (kl := kl) hK (n := m) le_rfl d row
  obtain ⟨-, -, aux_sym_3145⟩ := aux_eq_zero_lem_104 (kl := kl) (row := row) hK (n := m) (k := m) le_rfl
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ aux_sym_8036 => ?_)).2
  · exact (hle j μ).trans (by rcases aux_sym_3145 j μ with h | h <;> simp [h])
  · exact finset_mem_lem_4 fun h0 => aux_sym_8036 (le_antisymm ((hle j μ).trans h0.le) (by positivity))

theorem aux_exists_lem_248 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {i₀ kl aux_sym_2565 m k q κ : ℕ} [NeZero q] (hK : i₀ + aux_sym_2565 ≤ g.K)
    (aux_sym_9143 : k ≤ m) (hs : AuxNs2680 w sc g i₀ kl aux_sym_2565 m q) (β : AuxStruct196 κ k) :
    ∃ ζ : ZmodDistLogStruct2 w sc q (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 β), aux_sym_7357.ZmodNnrealStruct ζ := by
  obtain ⟨hst, hon, aux_sym_3145⟩ := aux_eq_zero_lem_104 (kl := kl) (row := β.2) hK (n := m) (k := k) aux_sym_9143
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ aux_sym_8036 => finset_mem_lem_4 aux_sym_8036)).2
  rcases aux_sym_3145 j μ with h | h <;> simp [aux_sym_5515, h]

theorem nonempty_of_log_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {i₀ kl aux_sym_2565 m k q κ : ℕ} [NeZero q] (hK : i₀ + aux_sym_2565 ≤ g.K)
    (aux_sym_9143 : k ≤ m) (hs : AuxNs2680 w sc g i₀ kl aux_sym_2565 m q) (β : AuxStruct196 κ k) (Q₀ : ℕ) [NeZero Q₀]
    (h₁ : sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀) (h₂ : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Nonempty (w.AuxNs3805 sc Q₀ (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 β)) := by
  obtain ⟨hst, hon, aux_sym_3145⟩ := aux_eq_zero_lem_104 (kl := kl) (row := β.2) hK (n := m) (k := k) aux_sym_9143
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ aux_sym_8036 => finset_mem_lem_4 aux_sym_8036)).1 Q₀ h₁ h₂
  rcases aux_sym_3145 j μ with h | h <;> simp [aux_sym_5515, h]

theorem aux_lt_lem_1189 (n : ℕ) [NeZero n] : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)

theorem nnreal_le_of_log_finset_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {κ m N Q q' i₀ kl aux_sym_2565 : ℕ} [NeZero N] [NeZero Q]
    [NeZero q'] {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {ξ : AuxStruct302 w (aux_sym_8954 𝓔 N)} {δ₀ δ₁ S Λ e τ : ℝ}
    (hmn : m ≤ sc.n) (hK : i₀ + aux_sym_2565 ≤ g.K) (hT : aux_sym_7357.auxDef_12108 sc)
    (h_step_4520 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_1917 : AuxNs2680 w sc g i₀ kl aux_sym_2565 m Q) (hsq : AuxNs2680 w sc g i₀ kl aux_sym_2565 m q')
    (hq : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ))
    (hM : AuxNs207.AuxNs462 ξ S Λ e) (h_step_13602 : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hτ : ((κ * (m + 1) * q' : ℕ) : ℝ) ≤ τ * Q)
    (h0 : ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc Q (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := Q)) ξ (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) δ₀)
    (hk : ∀ k, k < m → ∀ ζ : ∀ β : AuxStruct196 κ k, ZmodDistLogStruct2 w sc q' (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 β), (∀ β, aux_sym_7357.ZmodNnrealStruct (ζ β)) →
      Le (auxDef_4222 (k := k) 𝓔 N (N₁ := q')) ξ
        (AuxNs207.add (AuxStruct302.aux_sym_8746 ((m - k : ℕ) : ℝ≥0)) (AuxStruct302.smul ((4 * m + k : ℕ) : ℝ≥0) (AuxStruct302.aux_decl_151 fun β => (ζ β).toAuxStruct302)))
        δ₁) :
    ∀ d, d ≤ m → ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc Q (nnrealDef_218 g i₀ kl aux_sym_2565 m d α.2), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := Q)) ξ (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))
        (δ₀ + d * (δ₁ + e + Λ * aux_sym_406 τ S + 2 * (5 * m * (aux_sym_7357.aux_decl_302 sc 6 * √((κ * (m + 1) : ℕ) : ℝ))))) := by
  intro d
  induction d with
  | zero =>
    intro _ ζ hζ
    exact AuxNs207.aux_lem_29511 (h0 ζ hζ) (by simp)
  | succ d ih =>
    intro hd ζ hζ
    set k := m - (d + 1) with h_step_4589
    have aux_sym_5302 : k + (d + 1) = m := by omega
    have aux_sym_9143 : k < m := by omega
    choose ζ₁ hζ₁ using fun α : AuxStruct196 κ m => aux_exists_lem_363 (kl := kl) hK h_step_1917 d α.2
    choose ζ₂ hζ₂ using fun β : AuxStruct196 κ k => aux_exists_lem_248 (kl := kl) hK aux_sym_9143.le hsq β
    have h_step_26672 : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * Q := by
      refine le_trans ?_ hτ
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have h1 := of_zmod_finset_lem_9 (ih (by omega) ζ₁ hζ₁) (hk k aux_sym_9143 ζ₂ hζ₂) hM h_step_13602 hτ₁ h_step_26672
    have h2 := AuxNs207.aux_lem_32163 h1
      (nnreal_of_log_lem aux_sym_5302 hmn hK hT h_step_4520 hcard h_step_1917 hsq hq hQ ζ₁ ζ₂ ζ hζ₁ hζ₂ hζ)
    refine AuxNs207.aux_lem_29511 h2 (le_of_eq ?_)
    push_cast
    ring

end aux_sym_10207.AuxNs77.AuxNs909

namespace aux_sym_10207.AuxNs77.AuxNs909

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

def expLogNnrealDef_4 (C c : ℕ) : Prop :=
  ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → aux_sym_7357.auxDef_12108 sc →
    ∀ (ε Θ : ℝ) (r κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → r ≤ sc.n → (r : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
      ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ), kl ≤ i₀ → i₀ + aux_sym_2565 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → aux_sym_2565 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ m : ℕ, 1 ≤ m → m ≤ r →
    ∃ 𝓔 : Finset (AuxStruct196 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (finsetDef_400 𝓔 N) ∧
      (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        AuxNs207.aux_sym_7087 (aux_sym_10576 (w := w) 𝓔 N ϖ R) (AuxNs207.nnreal_aux (5 * m : ℝ≥0) id (aux_sym_2578 𝓔 N ϖ R))
            (aux_sym_7357.aux_decl_302 sc 6) ∧
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
          (∀ (α : AuxStruct196 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
            Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AuxNs3805 sc Q (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α))) →
          ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
            Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (aux_sym_2578 (w := w) 𝓔 N ϖ R)
              (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) (C * r ^ 2 * √(ε * κ))

def expLogNnrealDef_3 (C₁ c₁ : ℕ) : Prop :=
  ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {ε Θ : ℝ} {κ m k N aux_sym_10933 q' : ℕ} [NeZero N] [NeZero aux_sym_10933] [NeZero q']
      {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {h_step_31778 : Finset (AuxStruct196 κ k → ℤ)} {ϖ : ℝ≥0} {R i₀ kl aux_sym_2565 : ℕ} {δ : ℝ},
    AuxNs1240 c sc g → aux_sym_7357.auxDef_12108 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (finsetDef_400 𝓔 N) →
    (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ k → k < m → Function.Injective (finsetDef_400 h_step_31778 aux_sym_10933) → h_step_31778.Nonempty →
    (∀ x α, |(finsetDef_400 h_step_31778 aux_sym_10933 x α : ℝ)| ≤ aux_sym_10933 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) →
    (aux_sym_10933 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N → (q' : ℝ) * sc.T ^ c ≤ aux_sym_10933 →
    AuxNs207.AuxNs462 (aux_sym_2578 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (aux_sym_7357.aux_decl_302 sc 7) →
    AuxNs207.aux_sym_7087 (aux_sym_10576 (w := w) h_step_31778 aux_sym_10933 ϖ R) (AuxNs207.nnreal_aux (5 * k : ℝ≥0) id (aux_sym_2578 h_step_31778 aux_sym_10933 ϖ R)) (aux_sym_7357.aux_decl_302 sc 6) → 0 ≤ δ →
    ∀ ζ : ∀ β : AuxStruct196 κ k, ZmodDistLogStruct2 w sc q' (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 β), (∀ β, aux_sym_7357.ZmodNnrealStruct (ζ β)) →
    Le (zmodFinsetDef_5 (𝓔 := h_step_31778) (N₁ := q')) (aux_sym_2578 (w := w) h_step_31778 aux_sym_10933 ϖ R)
      (AuxStruct302.smul (5 * k : ℝ≥0) (AuxStruct302.aux_decl_151 fun β => (ζ β).toAuxStruct302)) δ →
    Le (auxDef_4222 (k := k) 𝓔 N (N₁ := q')) (aux_sym_2578 (w := w) 𝓔 N ϖ R)
      (AuxNs207.add (AuxStruct302.aux_sym_8746 ((m - k : ℕ) : ℝ≥0)) (AuxStruct302.smul ((4 * m + k : ℕ) : ℝ≥0) (AuxStruct302.aux_decl_151 fun β => (ζ β).toAuxStruct302)))
      (C₁ * (δ + (m + 1) * aux_sym_7357.aux_decl_302 sc 7))

theorem nnreal_of_exp_log_lem {aux_sym_10302 cF aux_sym_10572 aux_sym_2847 C K₀ c : ℕ} (hFs : expLogNnrealDef_4 aux_sym_10302 cF) (hrank : expLogNnrealDef_3 aux_sym_10572 aux_sym_2847)
    (hCF : aux_sym_10302 ≤ C) (aux_sym_8794 : aux_sym_10572 ≤ C) (hcF : cF ≤ K₀) (hcR : aux_sym_2847 ≤ K₀) (h_step_42554 : 10 ≤ K₀) (hKc : 2 * K₀ + 4 ≤ c)
    (aux_sym_9197 : (1 : ℝ) ≤ C) {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} (hR : AuxNs1240 K₀ sc g)
    (h_step_52251 : (g.β * sc.T) ^ cF ≤ sc.G) (h_step_35036 : sc.G ^ cF ≤ sc.ω.Λ) (hT : aux_sym_7357.auxDef_12108 sc)
    {ε Θ : ℝ} {κ m k : ℕ} (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1 / 10) (hη : g.η ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊)
    (h_step_9480 : (1 : ℝ) ≤ κ) (hmn : m ≤ sc.n) (h_step_22233 : (m : ℝ) ≤ Θ) (h_step_14765 : (κ : ℝ) ≤ Θ) (h_step_49939 : ε⁻¹ ≤ Θ)
    (hY : Real.log sc.Y ≤ Θ) (hΘ : 100 ≤ Θ) (h_step_36125 : (C : ℝ) ≤ Θ) (h_step_43633 : Θ ^ K₀ ≤ sc.T)
    (h_step_14675 : Θ ^ (1000 * C) ≤ sc.T) {ϖ : ℝ≥0} {i₀ kl aux_sym_2565 : ℕ} (aux_sym_8910 : kl ≤ i₀) (h_step_22961 : i₀ + aux_sym_2565 ≤ g.K)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (h_step_31036 : aux_sym_2565 = ⌈Real.log 2 / g.η⌉₊)
    (h_step_9585 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) {N : ℕ} [NeZero N] {𝓔 : Finset (AuxStruct196 κ m → ℤ)}
    (hinj : Function.Injective (finsetDef_400 𝓔 N)) (aux_sym_2965 : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)
    (h_step_33088 : Real.log N ≤ Θ) (h_step_37502 : sc.T ^ K₀ ≤ N) {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ C ≤ R) (h_step_2433 : (R : ℝ) ≤ ϖ * sc.T)
    (hM : AuxNs207.AuxNs462 (aux_sym_2578 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (aux_sym_7357.aux_decl_302 sc 7))
    {N₁ : ℕ} [NeZero N₁] (hN₁ : (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N)
    (h_step_35655 : ((aux_sym_10302 : ℝ) / ε) ^ k * sc.T ^ cF ≤ N₁) (hs : AuxNs2680 w sc g i₀ kl aux_sym_2565 m N₁)
    (aux_sym_6640 : 1 ≤ k) (aux_sym_9143 : k < m)
    (ζ : ∀ β : AuxStruct196 κ k, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 β)) (hζ : ∀ β, aux_sym_7357.ZmodNnrealStruct (ζ β)) :
    Le (auxDef_4222 (k := k) 𝓔 N (N₁ := N₁)) (aux_sym_2578 (w := w) 𝓔 N ϖ R)
      (AuxNs207.add (AuxStruct302.aux_sym_8746 ((m - k : ℕ) : ℝ≥0)) (AuxStruct302.smul ((4 * m + k : ℕ) : ℝ≥0) (AuxStruct302.aux_decl_151 fun β => (ζ β).toAuxStruct302)))
      (aux_sym_10572 * ((aux_sym_10302 : ℝ) * (k : ℝ) ^ 2 * √(ε * κ) + (m + 1) * aux_sym_7357.aux_decl_302 sc 7)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have aux_sym_799 : sc.T ≤ t := ht ▸ Nat.le_ceil _
  have aux_sym_9449 : t ≠ 0 := by rw [ht]; exact (Nat.ceil_pos.mpr aux_sym_4786).ne'
  have aux_sym_4050 : (t : ℝ) ≤ sc.T ^ 2 := by
    have h := Nat.ceil_lt_add_one aux_sym_4786.le
    rw [← ht] at h
    nlinarith only [h, sc.aux_sym_5686]
  have htp : ∀ a : ℕ, sc.T ^ a ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ sc.T ^ (2 * a) := fun a =>
    ⟨pow_le_pow_left₀ aux_sym_4786.le aux_sym_799 a, by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) aux_sym_4050 a⟩
  obtain ⟨aux_sym_10933, h_step_35146⟩ : ∃ aux_sym_10933 : ℕ, aux_sym_10933 = N₁ * t ^ K₀ := ⟨_, rfl⟩
  haveI : NeZero aux_sym_10933 := ⟨by rw [h_step_35146]; exact Nat.mul_ne_zero (NeZero.ne N₁) (pow_ne_zero _ aux_sym_9449)⟩
  have h_step_39559 : (N₁ : ℝ) * sc.T ^ K₀ ≤ aux_sym_10933 := by
    rw [h_step_35146]; push_cast
    exact mul_le_mul_of_nonneg_left (htp _).1 (by positivity)
  have h_step_24689 : (aux_sym_10933 : ℝ) ≤ N₁ * sc.T ^ (2 * K₀) := by
    rw [h_step_35146]; push_cast
    exact mul_le_mul_of_nonneg_left (htp _).2 (by positivity)
  have h_step_47240 : (k : ℝ) ≤ m := by exact_mod_cast aux_sym_9143.le
  have h_step_52335 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6640
  have h_step_50489 : (1 : ℝ) ≤ (κ : ℝ) * k := one_le_mul_of_one_le_of_one_le h_step_9480 h_step_52335
  have h_step_55689 : (aux_sym_10933 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N := by
    calc (aux_sym_10933 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4
        ≤ (N₁ * sc.T ^ (2 * K₀)) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 := by
          gcongr <;> first | exact aux_sym_9197 | exact aux_sym_9143.le | omega
      _ = (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ (2 * K₀ + 4) := by ring
      _ ≤ (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
          gcongr <;> first | exact aux_sym_9572 | omega
      _ ≤ N := hN₁
  have h_step_48153 : (aux_sym_10933 : ℝ) ≤ N := by
    refine le_trans ?_ h_step_55689
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_9197) (one_le_pow₀ h_step_50489))
        (one_le_pow₀ aux_sym_9572)
    calc (aux_sym_10933 : ℝ) ≤ (aux_sym_10933 : ℝ) * ((C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = (aux_sym_10933 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 := by ring
  have h_step_18338 : Real.log aux_sym_10933 ≤ Θ := (Real.log_le_log (aux_lt_lem_1189 aux_sym_10933) h_step_48153).trans h_step_33088
  have h_step_7066 : ((aux_sym_10302 : ℝ) / ε) ^ k * sc.T ^ cF ≤ aux_sym_10933 :=
    h_step_35655.trans (le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_9572)) h_step_39559)
  have h_step_27994 : (aux_sym_10302 : ℝ) ≤ Θ := le_trans (by exact_mod_cast hCF) h_step_36125
  have h_step_31332 : Θ ^ cF ≤ sc.T := (pow_le_pow_right₀ h_step_36657 hcF).trans h_step_43633
  obtain ⟨h_step_31778, h_step_2354, h_step_23218, h_step_44336, h_step_29474⟩ := hFs w sc g (aux_sym_9833.AuxNs1240.mono hcF hR) h_step_52251 h_step_35036 hT ε Θ k κ hε aux_sym_3785 hη hκ
    (aux_sym_9143.le.trans hmn) (h_step_47240.trans h_step_22233) h_step_14765 h_step_49939 hY hΘ h_step_27994 h_step_31332 ϖ i₀ kl aux_sym_2565 aux_sym_8910 h_step_22961 hϖ h_step_31036 h_step_9585 aux_sym_10933 h_step_7066 h_step_18338 k aux_sym_6640
    le_rfl
  have h_step_1352 : (ϖ : ℝ) * Θ ^ aux_sym_10302 ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_36657 hCF) ϖ.2) hR1
  obtain ⟨h_step_38695, h_step_47334⟩ := h_step_29474 R h_step_1352 h_step_2433
  have h_step_34851 : (N₁ : ℝ) * sc.T ^ 10 ≤ aux_sym_10933 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 h_step_42554) (by positivity)) h_step_39559
  have h_step_23905 := h_step_47334 N₁ h_step_34851 h_step_35655 (fun β Q₀ _ h₁ h₂ => nonempty_of_log_lem h_step_22961 aux_sym_9143.le hs β Q₀ h₁ h₂) ζ hζ
  have h_step_36969 : ∀ x α, |(finsetDef_400 h_step_31778 aux_sym_10933 x α : ℝ)| ≤ aux_sym_10933 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C := by
    intro x α
    refine (h_step_44336 x α).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hCF) k)
      (by positivity)) (pow_le_pow_right₀ h_step_50489 hCF) (by positivity) (by positivity)
  exact hrank C K₀ aux_sym_8794 hcR (w := w) (𝓔 := 𝓔) (h_step_31778 := h_step_31778) hR hT hε hκ h_step_22233 h_step_14765 hΘ h_step_36125 h_step_43633 hϖ hR1 h_step_2433 hinj aux_sym_2965 h_step_33088
    h_step_37502 h_step_14675 aux_sym_6640 aux_sym_9143 h_step_23218 h_step_2354 h_step_36969 h_step_55689 h_step_39559 hM h_step_38695 (by positivity) ζ hζ h_step_23905

end aux_sym_10207.AuxNs77.AuxNs909

namespace aux_sym_10207.AuxNs77.AuxNs909

theorem aux_le_lem_4284 {aux_sym_10302 aux_sym_10572 aux_sym_3883 C m : ℕ} {s h_step_33036 aux_sym_8197 e2 sq aux_sym_4428 : ℝ}
    (hC : 2 * (aux_sym_10302 : ℝ) + 2 * ((aux_sym_10572 : ℝ) + aux_sym_3883) * ((aux_sym_10302 : ℝ) + 2) + 632 ≤ C) (hm : (1 : ℝ) ≤ m) (hs : 1 ≤ s)
    (h_step_40939 : 0 ≤ h_step_33036) (h_step_28718 : h_step_33036 ≤ 1) (aux_sym_10106 : 0 ≤ aux_sym_8197 * sq) (h_step_25839 : aux_sym_8197 * sq ≤ 1) (h2 : 0 ≤ e2 * sq) (h2' : e2 * sq ≤ 1)
    (hkp : 0 ≤ aux_sym_4428) (h_step_54904 : aux_sym_4428 ≤ 2) :
    2 * ((aux_sym_10302 : ℝ) * (m : ℝ) ^ 2 * s + (m : ℝ) * (((aux_sym_10572 : ℝ) + aux_sym_3883) * ((aux_sym_10302 : ℝ) * (m : ℝ) ^ 2 * s + (m + 1) * h_step_33036) + h_step_33036 +
      100 * m * aux_sym_4428 + 2 * (5 * m * (aux_sym_8197 * sq)))) + 2 * (5 * m * (e2 * sq)) + h_step_33036 + 100 * m * aux_sym_4428 ≤
      C * m ^ 3 * s + h_step_33036 := by
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have aux_sym_3668 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have aux_sym_1236 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
  have hXs : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 * s := le_mul_of_one_le_right (by positivity) hs
  have hX1 : (m : ℝ) ≤ (m : ℝ) ^ 3 * s := by linarith
  have hX2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 * s := by linarith
  have h_step_31342 : (m : ℝ) ^ 2 * s ≤ (m : ℝ) ^ 3 * s := mul_le_mul_of_nonneg_right aux_sym_1236 hs0
  have h_step_41406 : (0 : ℝ) ≤ aux_sym_10302 := Nat.cast_nonneg _
  have h_step_42381 : (0 : ℝ) ≤ (aux_sym_10572 : ℝ) + aux_sym_3883 := by positivity
  have a1 : (aux_sym_10302 : ℝ) * ((m : ℝ) ^ 2 * s) ≤ aux_sym_10302 * ((m : ℝ) ^ 3 * s) := mul_le_mul_of_nonneg_left h_step_31342 h_step_41406
  have h_step_2255 : (m : ℝ) * ((m + 1) * h_step_33036) ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have a2 : (m : ℝ) * ((aux_sym_10302 : ℝ) * (m : ℝ) ^ 2 * s + (m + 1) * h_step_33036) ≤ ((aux_sym_10302 : ℝ) + 2) * ((m : ℝ) ^ 3 * s) := by
    nlinarith
  have a2' := mul_le_mul_of_nonneg_left a2 h_step_42381
  have a3 : (m : ℝ) * h_step_33036 ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have aux_sym_6438 : (m : ℝ) ^ 2 * aux_sym_4428 ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have aux_sym_6135 : (m : ℝ) ^ 2 * (aux_sym_8197 * sq) ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have aux_sym_1912 : (m : ℝ) * (e2 * sq) ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have a7 : (m : ℝ) * aux_sym_4428 ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have h_step_54353 : (0 : ℝ) ≤ (m : ℝ) ^ 3 * s := by positivity
  have aux_sym_905 := mul_le_mul_of_nonneg_right hC h_step_54353
  nlinarith

end aux_sym_10207.AuxNs77.AuxNs909
