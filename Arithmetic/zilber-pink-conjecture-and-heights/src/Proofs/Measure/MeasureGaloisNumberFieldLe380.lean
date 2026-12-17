module
public import Proofs.Measure.MeasureIntegralGalois24
public import Proofs.Integration.IntegralGaloisNumberField4
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero8
public import Proofs.Measure.MeasureGaloisNumberFieldEq135
public import Proofs.Metric.ZmodDistExpNeZero4
public import Proofs.Metric.ZmodDistLogLe15

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs3284
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

namespace MeasureGaloisNs76

theorem aux_sym_4968 {c c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) : (62 + (c' + 7)) * 90 ≤ c := by
  have h1 : 62 + (c' + 7) ≤ c' + 100 := by
    rw [Nat.add_comm 62 (c' + 7), Nat.add_assoc]; exact Nat.add_le_add_left (by norm_num) c'
  have h2 : (62 + (c' + 7)) * 90 ≤ (c' + 100) * 2000 := Nat.mul_le_mul h1 (by norm_num)
  exact h2.trans (by rw [Nat.mul_comm]; exact hc)

theorem aux_sym_1658 {T β R₀ aux_sym_2730 : ℝ} {c c' : ℕ} (hT : 100 ≤ T) (h_step_10953 : 1 ≤ β) (h_step_2800 : aux_sym_2730 + 2 ≤ T ^ 62)
    (aux_sym_6142 : 0 ≤ aux_sym_2730) (h_step_12408 : 0 ≤ R₀) (h_step_30779 : R₀ ≤ 3 * β * T ^ 6) (hc : 2000 * (c' + 100) ≤ c) :
    ((aux_sym_2730 + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 90 ≤ (β * T) ^ c := by
  have aux_sym_4200 : (62 + (c' + 7)) * 90 ≤ c := aux_sym_4968 hc
  have aux_sym_10106 : 6 ≤ c' + 6 := Nat.le_add_left 6 c'
  have h_step_25839 : c' ≤ c' + 6 := Nat.le_add_right c' 6
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_17974 : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_1003 : T ≤ β * T := le_mul_of_one_le_left aux_sym_4786.le h_step_10953
  have h_step_40211 : β ^ 6 * T ^ 6 = (β * T) ^ 6 := by ring
  have h_step_55759 : β ≤ β ^ 6 := le_self_pow₀ h_step_10953 (by norm_num)
  have h_step_28191 : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ h_step_10953 (by norm_num)
  have aux_sym_2979 : 0 < T ^ 6 := by positivity
  have hA : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    rw [← h_step_40211]
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h_step_28191 aux_sym_2979.le
  have hR : R₀ ≤ 3 * (β * T) ^ 6 := by
    have : 3 * β * T ^ 6 ≤ 3 * (β * T) ^ 6 := by
      rw [← h_step_40211, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_55759 aux_sym_2979.le) (by norm_num)
    exact h_step_30779.trans this
  have h_step_23280 : (1 : ℝ) ≤ (β * T) ^ 6 := one_le_pow₀ h_step_17974
  have h_step_6559 : β * T ≤ (β * T) ^ 6 := le_self_pow₀ h_step_17974 (by norm_num)
  have h_step_15161 : (β * T) ^ 6 ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ h_step_17974 aux_sym_10106
  have hpc : (β * T) ^ c' ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ h_step_17974 h_step_25839
  have h_step_6784 : (β * T) ^ (c' + 7) = (β * T) ^ (c' + 6) * (β * T) := pow_succ _ _
  have hS : ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 ≤ (β * T) ^ (c' + 7) := by
    have h_step_21241 : 8 * (β * T) ^ (c' + 6) ≤ (β * T) ^ (c' + 6) * (β * T) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [h_step_6784]; linarith
  have hS0 : 0 ≤ ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 := by positivity
  have h_step_32275 : aux_sym_2730 + 2 ≤ (β * T) ^ 62 := h_step_2800.trans (pow_le_pow_left₀ aux_sym_4786.le h_step_1003 62)
  have aux_sym_8200 : (aux_sym_2730 + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
      (β * T) ^ (62 + (c' + 7)) := by
    rw [pow_add]; exact mul_le_mul h_step_32275 hS hS0 (by positivity)
  calc _ ≤ ((β * T) ^ (62 + (c' + 7))) ^ 90 := pow_le_pow_left₀ (by positivity) aux_sym_8200 90
    _ = (β * T) ^ ((62 + (c' + 7)) * 90) := (pow_mul _ _ _).symm
    _ ≤ (β * T) ^ c := pow_le_pow_right₀ h_step_17974 aux_sym_4200

theorem aux_le_lem_2934 {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (he0 : 0 < e) (h_step_14050 : e ≤ 1 / T) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) (hc : 900 ≤ c) : τ / 4 ≤ (T ^ 900)⁻¹ := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_53592 : 1 / T ≤ 1 := by rw [div_le_one aux_sym_4786]; exact aux_sym_9572
  have h_step_26057 : e / T ≤ 1 := (div_le_self he0.le aux_sym_9572).trans (h_step_14050.trans h_step_53592)
  have h1 : (e / T) ^ 4 ≤ e / T := pow_le_of_le_one (by positivity) h_step_26057 (by norm_num)
  have h2 : e / T ≤ e := div_le_self he0.le aux_sym_9572
  have h3 : (T ^ c)⁻¹ ≤ (T ^ 900)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hc)
  linarith

theorem aux_le_lem_6018 {T x : ℝ} (hT : 100 ≤ T) (hx : x ≤ T) : 8 * x * (T ^ 900)⁻¹ ≤ 1 / 2 := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_35848 : 16 * T ≤ T ^ 900 :=
    calc 16 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) aux_sym_4786.le
      _ = T ^ 2 := (_root_.sq T).symm
      _ ≤ T ^ 900 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have hp0 : 0 < T ^ 900 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem aux_le_lem_1385 {T aux_sym_2730 : ℝ} (hT : 100 ≤ T) (h_step_4343 : aux_sym_2730 ≤ T ^ 61) : aux_sym_2730 + 2 ≤ T ^ 62 := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h1 : 100 * T ^ 61 ≤ T ^ 62 := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
  have h2 : (1 : ℝ) ≤ T ^ 61 := one_le_pow₀ (by linarith)
  linarith

theorem aux_le_lem_8075 {T aux_sym_2730 : ℝ} (hT : 100 ≤ T) (h_step_2800 : aux_sym_2730 + 2 ≤ T ^ 62) : (aux_sym_2730 + 2) * (T ^ 190)⁻¹ ≤ 1 / 2 := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have hp0 : 0 < T ^ 190 := by positivity
  have h_step_21212 : 100 ≤ T ^ 128 := hT.trans (le_self_pow₀ aux_sym_9572 (by norm_num))
  have hsplit : T ^ 190 = T ^ 62 * T ^ 128 := by rw [← pow_add]
  have h_step_34886 : 2 * T ^ 62 ≤ T ^ 190 := by
    rw [hsplit]
    calc 2 * T ^ 62 ≤ T ^ 128 * T ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 62 * T ^ 128 := mul_comm _ _
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem log_le_lem_854 {T x : ℝ} (hT : 100 ≤ T) (hx : 1 + |x| ≤ T ^ 62) : Real.log (1 + |x|) ≤ T ^ 2 := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have hpos : 0 < 1 + |x| := by positivity
  calc Real.log (1 + |x|) ≤ Real.log (T ^ 62) := Real.log_le_log hpos hx
    _ = 62 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 62 * T := by have := Real.log_le_sub_one_of_pos aux_sym_4786; linarith
    _ ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) aux_sym_4786.le
    _ = T ^ 2 := (_root_.sq T).symm

end MeasureGaloisNs76

open Classical in
theorem alg_hom_card_le_of_zmod_lem_2 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_step_4520 : w.AuxNs3444 c sc g)
    (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (cN : Fin k → ℤ)
    (hinj : Function.Injective cN) (hrange : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1) (D : aux_sym_10033.AuxStruct29 w.W.M k)
    (hg : ∀ v, D.g v = toF (auxDef_653 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, D.R v = aux_sym_7877.R₀) (hfin : ∀ v, w.AuxNs1526 (D.z v))
    (hD : ∀ v, w.aux_decl_136 (D.z v) ≤ (g.β * sc.T) ^ c')
    (aux_sym_9320 : ∀ v, sc.ω.AuxNs6603 (sc.T ^ 190)⁻¹ fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.algHomZmodDef_5 P sc.n (sc.τ / 4) E aux_sym_7877.V →
        dist (w.aux_sym_27 P (D.z v)) (w.aux_sym_345.aux_decl_413 P sc.n aux_sym_7877.b
          (zmodDef_11 E (none, aux_sym_7877.τ) (some (.inr aux_sym_7877.j), aux_sym_7877.τ) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹) :
    AlgHomZmodDistStruct w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) ((g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + aux_sym_7877.R₀) ((g.β * sc.T) ^ c') aux_sym_7877.j aux_sym_7877.τ aux_sym_7877.b k aux_sym_7877.V cN D ∧
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, -⟩, -, h_step_27655, h_step_49283, h_step_38957, h_step_34540, -, -, -⟩ := h_step_4520.1
  have hω : w.AuxStruct101 sc.ω := h_step_4520.2.2.1.aux_sym_1790
  have h_step_49661 : w.aux_sym_9065 ^ 10 ≤ sc.T := h_step_4520.2.2.2
  have aux_sym_514 : 2 ≤ c := by omega
  have h_step_55756 : 62 ≤ c := by omega
  have h_step_42354 : 200 ≤ c := by omega
  have h_step_52596 : 900 ≤ c := by omega
  have hc1 : 1 < c := by omega
  have h_step_45916 : 0 < g.β := g.fld_2271
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_17974 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_47831 : 0 < aux_sym_7877.aux_sym_998 := lt_of_lt_of_le h_step_45916 aux_sym_7877.fld_529
  have h_step_3121 : sc.T ^ 60 ≤ k := hk ▸ Nat.le_ceil _
  have h_step_4343 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ aux_sym_9572
    rw [hk]; linarith only [h1, h2, h3]
  have aux_sym_9068 : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, h_step_3121, hT]
    exact_mod_cast this
  have aux_sym_6142 : 0 < k := by omega
  have h_step_2800 : (k : ℝ) + 2 ≤ sc.T ^ 62 := MeasureGaloisNs76.aux_le_lem_1385 hT h_step_4343
  have h_step_906 : sc.T ^ 62 ≤ (g.β * sc.T) ^ c :=
    (pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_10953) 62).trans (pow_le_pow_right₀ h_step_17974 h_step_55756)
  have hhi : 2 * g.β * sc.T ≤ g.β * sc.T ^ 2 := by
    have : 2 * sc.T ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) aux_sym_4786.le
    have h := mul_le_mul_of_nonneg_left this h_step_45916.le
    rw [_root_.sq]; linarith
  obtain ⟨-, -, -, -, -, h_step_30779, aux_sym_969, -, -⟩ := aux_sym_9833.AuxNs5429.aux_le_lem_9085 (c := c) (k := k) (hi := 2 * g.β * sc.T)
    h_step_42354 hT h_step_49283 h_step_47831.le aux_sym_7877.fld_901 sc.aux_sym_1729 he hhi h_step_3121
  have h_step_32484 : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt h_step_10953 (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_step_27655 h_step_45916.le
      _ < (g.β * sc.T) ^ c := lt_self_pow₀ h1 hc1
      _ ≤ sc.lo := h_step_38957
  have aux_sym_9897 := aux_sym_9833.ne_zero_of_exp_nnreal_lem_2 aux_sym_7877.aux_sym_3831 aux_sym_7877.fld_2634 aux_sym_7877.le_one (h_step_47293 := sc.lo) h_step_47831.le h_step_10953 h_step_32484
  have h_step_45983 := aux_sym_9833.ne_zero_of_exp_nnreal_lem_2 aux_sym_7877.aux_sym_3831 aux_sym_7877.fld_2634 aux_sym_7877.le_one (h_step_47293 := g.β * sc.T + 1) (aux_sym_998 := 1) zero_le_one h_step_10953
    (by have := mul_le_mul_of_nonneg_left h_step_27655 h_step_45916.le; linarith)
  have h_step_35988 : ∀ α m μ, aux_sym_7877.a α m μ ≠ 0 → μ < g.β * sc.T + 1 := by
    intro α m μ aux_sym_8036
    refine (h_step_45983.2.2 α m μ ?_).2
    show (1 : ℝ).toNNReal * aux_sym_7877.a α m μ ≠ 0
    simpa using aux_sym_8036
  have h_step_54233 : ∀ m μ, (aux_sym_7877.a (none, aux_sym_7877.τ) m μ : ℝ) - aux_sym_7877.a (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ ≠ 0 →
      (0 ≤ μ ∧ μ ≤ 2 * g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ aux_sym_7877.aux_sym_998 * ((aux_sym_7877.a (none, aux_sym_7877.τ) m μ : ℝ) - aux_sym_7877.a (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ) ∧
        aux_sym_7877.aux_sym_998 * ((aux_sym_7877.a (none, aux_sym_7877.τ) m μ : ℝ) - aux_sym_7877.a (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ) ≤ μ := by
    intro m μ aux_sym_8036
    obtain ⟨h1, h2⟩ := aux_sym_7877.aux_sym_10411 m μ aux_sym_8036
    have hμ : μ < g.β * sc.T + 1 := by
      by_cases ha : aux_sym_7877.a (none, aux_sym_7877.τ) m μ = 0
      · have hb : aux_sym_7877.a (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ ≠ 0 := by
          intro hb; apply aux_sym_8036; rw [ha, hb]; simp
        exact h_step_35988 _ m μ hb
      · exact h_step_35988 _ m μ ha
    have : 0 < g.β / sc.T ^ 2 := by positivity
    exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  have hsg := aux_sym_9833.ne_zero_of_nnreal_lem_4 (n := sc.n) (i := ((none : Option (σ₀ ⊕ σ₁)), aux_sym_7877.τ))
    (j := (some (Sum.inr aux_sym_7877.j), aux_sym_7877.τ)) (aux_sym_1872 := g.β * sc.T ^ 2) (lo := 0) (hi := 2 * g.β * sc.T) h_step_47831 hhi
    aux_sym_6142 aux_sym_969 aux_sym_7877.int h_step_54233
  have h_step_55692 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    have hd : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by
      exact_mod_cast (Module.finrank_eq_card_basis w.b).symm
    have hg' : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [Fintype.card_eq_nat_card]; exact IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod, Nat.cast_mul, hg', ← hd, mul_comm]
    exact aux_sym_7877.card
  have aux_sym_4053 : (100 : ℝ) ≤ g.β * sc.T ^ 2 := by
    have h1 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) h_step_10953
    linarith
  have aux_sym_10702 : sc.ω.AuxNs6603 (sc.T ^ 190)⁻¹ fun P => Function.Injective fun v => (cN v : ZMod P) := by
    refine AuxNs26.AuxNs6603.mono _ (AuxNs26.aux_lem_2689 _ fun P hP => ?_) (by positivity) fun _ _ h => h
    intro v v' h_step_51869
    have h_step_10751 : sc.lo ≤ (P : ℝ) := (sc.aux_sym_7862 P hP).1
    have aux_sym_10693 : (k : ℝ) + 2 < ((P : ℕ) : ℝ) := by
      have h1 : sc.T ^ 62 < (g.β * sc.T) ^ c + 1 := by linarith
      have : (k : ℝ) + 2 < sc.lo + 1 := by linarith
      have h_step_34886 : (k : ℝ) + 2 < sc.T ^ 62 + 1 := by linarith
      have hlo : sc.T ^ 62 ≤ sc.lo := h_step_906.trans h_step_38957
      have h_step_7498 : (k : ℝ) + 2 ≤ sc.lo := h_step_2800.trans hlo
      have h_step_22335 : (k : ℝ) + 2 < (k : ℝ) + 3 := by linarith
      have h_step_26573 : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
        have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
          rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
        have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ aux_sym_9572
        linarith
      linarith
    have h_step_11972 : (k : ℤ) + 2 < ((P : ℕ) : ℤ) := by exact_mod_cast aux_sym_10693
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h_step_51869
    have h0 : cN v' - cN v = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hd ?_
      obtain ⟨a1, a2⟩ := hrange v
      obtain ⟨aux_sym_8407, aux_sym_6691⟩ := hrange v'
      rw [abs_lt]; constructor <;> omega
    exact hinj (by omega)
  have aux_sym_5417 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2 := by
    intro v
    obtain ⟨h1, h2⟩ := hrange v
    have h_step_48525 : -((k : ℝ) + 2) ≤ (cN v : ℝ) := by exact_mod_cast h1
    have h2' : (cN v : ℝ) ≤ -1 := by exact_mod_cast h2
    have habs : |(cN v : ℝ)| ≤ k + 2 := by rw [abs_le]; constructor <;> linarith
    have h_step_26573 : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
      have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
        rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
      have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ aux_sym_9572
      linarith
    exact MeasureGaloisNs76.log_le_lem_854 hT (by linarith)
  have aux_sym_10160 : w.aux_sym_9065 ≤ sc.T := by
    by_cases h : 1 ≤ w.aux_sym_9065
    · exact (le_self_pow₀ h (by norm_num)).trans h_step_49661
    · push Not at h; linarith
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.aux_sym_7862 P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.log_fld_46
  have hV : ∀ α, Loc (aux_sym_7877.V α) := by
    intro α
    cases α with
    | none => exact w.aux_lem_14091 1 (X := aux_sym_7877.X) (aux_sym_7877.aux_sym_4795.1.comp Prod.fst)
    | some γ => exact w.aux_lem_14091 1 (aux_sym_7877.fld_499 γ).1
  have heq : ∀ τ', τ' ≠ aux_sym_7877.τ → aux_sym_7877.b (none, τ') = aux_sym_7877.b (some (.inr aux_sym_7877.j), τ') := by
    intro τ' h
    show (fun m μ => aux_sym_7877.aux_sym_998.toNNReal * aux_sym_7877.a (none, τ') m μ) =
      fun m μ => aux_sym_7877.aux_sym_998.toNNReal * aux_sym_7877.a (some (.inr aux_sym_7877.j), τ') m μ
    rw [aux_sym_7877.eq τ' h]
  have h_step_37551 : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + aux_sym_7877.R₀ := by
    intro v
    rw [hR v]; have : 0 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 := by positivity
    linarith
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)).trans (one_le_pow₀ aux_sym_9572)) h_step_45916.le
  have aux_sym_1093 : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + aux_sym_7877.R₀ := by
    have := Nat.cast_nonneg (α := ℝ) aux_sym_7877.R₀; linarith
  have hτ : 0 ≤ sc.τ / 4 := by have := sc.aux_sym_3445; linarith
  have aux_sym_8195 := MeasureGaloisNs76.aux_le_lem_2934 hT sc.aux_sym_1729 sc.aux_sym_2272 he sc.fld_2523 h_step_52596
  exact ⟨{
    hT := hT
    hn := hn
    hcard := aux_sym_7877.card
    hb := aux_sym_9897.1
    aux_sym_4053 := aux_sym_4053
    aux_sym_6184 := fun i m μ => (aux_sym_9897.2.1 i m μ).trans aux_sym_7877.fld_901
    he₁ := he₁
    aux_sym_1093 := aux_sym_1093
    hsupp := aux_sym_9897.2.2
    aux_sym_9839 := fun P hP => (sc.aux_sym_7862 P hP).1
    hint := hsg.1
    hk := aux_sym_9068
    aux_sym_3898 := hsg.2.2
    heq := heq
    hV := hV
    hω := hω
    aux_sym_10160 := aux_sym_10160
    aux_sym_1020 := AuxNs1686.alg_hom_zmod_mem_lem aux_sym_514 h_step_4520 hω aux_sym_7877
    hτ := hτ
    aux_sym_8195 := aux_sym_8195
    aux_sym_959 := MeasureGaloisNs76.aux_le_lem_6018 hT h_step_55692
    hc := hinj
    hneg := hrange
    aux_sym_5417 := aux_sym_5417
    aux_sym_10702 := aux_sym_10702
    hg := hg
    hR := h_step_37551
    hfin := hfin
    hD := hD
    aux_sym_9320 := aux_sym_9320
    hε := MeasureGaloisNs76.aux_le_lem_8075 hT h_step_2800
    hΛ := (MeasureGaloisNs76.aux_sym_1658 hT h_step_10953 h_step_2800 (Nat.cast_nonneg k) (Nat.cast_nonneg aux_sym_7877.R₀) h_step_30779 hc).trans h_step_34540 }, h_step_55692⟩

end aux_sym_9833.Field.AuxNs305.AuxNs3284
