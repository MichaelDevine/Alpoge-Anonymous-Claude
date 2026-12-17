module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Finset.LogNnrealFinset7
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureMatrixZmodEq17
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureDistNnreal2
public import Proofs.Measure.MeasureFilterNnreal11

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs1762

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.Filter aux_sym_10207.AuxNs77 aux_sym_10207.AuxNs259 aux_sym_10207.AuxNs829

namespace FilterLogNs

theorem aux_eq_lem_10179 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {ξ ζ : AuxStruct302 w Γ} (h : ξ.Y = ζ.Y) : ξ = ζ := by
  cases ξ
  cases ζ
  cases h
  rfl

theorem card_le_of_finset_lem_6 {κ m : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N e : ℕ) [NeZero N]
    (hinj : Function.Injective (finsetDef_400 𝓔 N)) (hb : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ 2 ^ e) :
    Fintype.card (aux_sym_8954 𝓔 N) ≤ (2 ^ (e + 2)) ^ Fintype.card (AuxStruct196 κ m) := by
  classical
  have hmem : ∀ x, finsetDef_400 𝓔 N x ∈ Fintype.piFinset fun _ : AuxStruct196 κ m => Finset.Icc (-(2 : ℤ) ^ e) (2 ^ e) := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    have h := abs_le.1 (hb x α)
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have h1 := Fintype.card_le_of_injective
    (fun x => (⟨finsetDef_400 𝓔 N x, hmem x⟩ : Fintype.piFinset fun _ : AuxStruct196 κ m => Finset.Icc (-(2 : ℤ) ^ e) (2 ^ e)))
    (fun x y hxy => hinj (congrArg Subtype.val hxy))
  rw [Fintype.card_coe, Fintype.card_piFinset] at h1
  refine h1.trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun _ _ => ?_
  rw [Int.card_Icc, Int.toNat_le]
  have h2 : (1 : ℤ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h3 : (2 : ℤ) ^ (e + 2) = 2 ^ e * 4 := by rw [pow_add]; norm_num
  push_cast
  rw [h3]
  linarith

end FilterLogNs

open FilterLogNs in
theorem aux_le_lem_10671 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ aux_sym_8737 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N],
    ∀ hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, aux_sym_9833.integralNnrealFinsetDef sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.AuxNs3805 sc q (a φ),
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), finsetDef_284 aux_sym_8737 𝓔 N →
      (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : AuxNs269, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      Le (zmodFinsetDef_27 𝓔 N (2 ^ e)) (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : AuxStruct196 κ m => 2 ^ e) v 0 (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : AuxStruct196 κ m => q) 0 fun α => J₀ α.1)))
        (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) (4 * aux_sym_7357.aux_decl_302 sc 5) := by
  refine ⟨0, fun _ _ aux_sym_8737 => ⟨0, fun _ _ => ⟨3000, fun c hc => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS e q _ he1 aux_sym_5187 h_step_38262 h_step_19166 a _ J₀ 𝓔 h_step_54327 hB v _
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hS.aux_sym_4140.1
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [hS.aux_sym_1209]
  set u := sc.T ^ (1 / 1000 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_10942 : u ^ 1000 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_6040 : sc.T ^ (1 / 100 : ℝ) = u ^ 10 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_32386 : Θ ^ 3 ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hu0 ?_
    rw [h_step_10942, ← pow_mul]
    exact (pow_le_pow_right₀ h_step_36657 (by omega)).trans hS.fld_2450
  have h_step_7507 : Θ ≤ Θ ^ 3 := le_self_pow₀ h_step_36657 (by norm_num)
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have h_step_3958 : u ≤ sc.T := by
    rw [← h_step_10942]
    exact le_self_pow₀ hu1 (by norm_num)
  have h_step_22072 : u * u ≤ u ^ 10 := by
    calc u * u = u ^ 2 := by ring
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  have hK : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ u := by
    show (Fintype.card (Fin κ × Fin (m + 1)) : ℝ) ≤ u
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hS.fld_1792 (by linarith [hS.fld_2815]) (by positivity) (by linarith)
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ))
          (by linarith [hS.aux_sym_1209] : (0 : ℝ) ≤ Θ - 2),
        mul_nonneg (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ - 1)]
    linarith
  have h_step_37414 : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| * sc.T ^ 4 ≤ 2 ^ e := fun x α =>
    (mul_le_mul_of_nonneg_right (h_step_54327.2.2 x α) (by positivity)).trans hB
  have aux_sym_7917 : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ 2 ^ e := fun x α =>
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ aux_sym_9572)).trans (h_step_37414 x α)
  have aux_sym_7560 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have h_step_42120 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΓ : Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hpos : 0 < Fintype.card (aux_sym_8954 𝓔 N) := by
      obtain ⟨y, hy⟩ := h_step_54327.1
      exact Fintype.card_pos_iff.2 ⟨(⟨y, hy⟩, 0)⟩
    have hcR : (Fintype.card (aux_sym_8954 𝓔 N) : ℝ) ≤ ((2 : ℝ) ^ (e + 2)) ^ Fintype.card (AuxStruct196 κ m) := by
      exact_mod_cast card_le_of_finset_lem_6 𝓔 N e h_step_54327.2.1 aux_sym_7917
    have aux_sym_5417 := Real.log_le_log (by exact_mod_cast hpos) hcR
    rw [Real.log_pow, Real.log_pow] at aux_sym_5417
    have hE : ((e + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
      push_cast
      rw [add_mul]
      linarith [hS.aux_sym_1209]
    calc Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ (Fintype.card (AuxStruct196 κ m) : ℝ) * (((e + 2 : ℕ) : ℝ) * Real.log 2) := aux_sym_5417
      _ ≤ u * u := mul_le_mul hK hE (mul_nonneg (Nat.cast_nonneg _) h_step_42120.le) hu0
      _ ≤ u ^ 10 := h_step_22072
      _ = sc.T ^ (1 / 100 : ℝ) := h_step_6040.symm
  have hq : Real.log (∏ _α : AuxStruct196 κ m, (q : ℝ)) + Real.log (∏ _α : AuxStruct196 κ m, ((2 ^ e : ℕ) : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Real.log_pow, Real.log_pow, Finset.card_univ, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow]
    have aux_sym_2439 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have h1 : Real.log q + e * Real.log 2 ≤ u := by linarith
    have key : (Fintype.card (AuxStruct196 κ m) : ℝ) * (Real.log q + e * Real.log 2) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [h_step_6040]
      exact (mul_le_mul hK h1 (by positivity) hu0).trans h_step_22072
    rw [mul_add] at key
    linarith
  have hF : aux_sym_86.nnrealDef_133 (w := w) (m := m) v 0 (finsetDef_400 𝓔 N) = auxDef_66 (w := w) m v (finsetDef_400 𝓔 N) :=
    aux_eq_lem_10179 (funext fun X => by simp only [aux_sym_86.nnrealDef_133, aux_sym_86.nnrealDef_200, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_4274])
  have h1 := aux_sym_86.of_zmod_log_lem_7 (w := w) (Φ := Fin κ) (r := m) (q := fun _ => q) (q' := fun _ => 2 ^ e)
    (Γ := aux_sym_8954 𝓔 N) hS.aux_sym_4140 v 0 (by simp only [NNReal.coe_zero, add_zero]; linarith [hS.fld_2815])
    (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : AuxStruct196 κ m => q) 0 fun α => J₀ α.1) (finsetDef_400 𝓔 N)
    (fun γ α => by push_cast; exact h_step_37414 γ α) hq hΓ hK
  rw [hF] at h1
  have h2 := AuxNs207.aux_lem_6993 h1 (aux_sym_4323 v)
  have h_step_19795 : (aux_sym_4323 v : ℝ) ≤ 4 := by rcases v with _ | k <;> norm_num [aux_sym_4323]
  have h_step_1806 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg aux_sym_4786.le _
  exact AuxNs207.aux_lem_29511 h2 (mul_le_mul_of_nonneg_right h_step_19795 h_step_1806)

end aux_sym_10207.Base.AuxNs1762
