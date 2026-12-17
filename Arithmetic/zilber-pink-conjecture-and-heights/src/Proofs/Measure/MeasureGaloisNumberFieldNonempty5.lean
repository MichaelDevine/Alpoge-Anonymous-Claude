module
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Galois.GaloisNumberFieldAlgHomLe70
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Galois.GaloisNumberFieldAlgHomEq28
public import Proofs.Measure.MeasureGaloisNumberFieldLe421
public import Proofs.Finset.ExpNnrealFinsetLt4
public import Proofs.Measure.MeasurableMeasureLogLe6
public import Proofs.Measure.MeasureGaloisNumberField263

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305.MeasurableMeasureNs95

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nonempty_of_exp_log_lem_2 {C : ℕ} (hC : ∀ (w : AuxNs1686 L) (β : L ≃ₐ[ℚ] L) (T : ℝ), 2 ≤ T → w.aux_sym_9065 ≤ T →
    ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : AuxNs26) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ C ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.AuxNs381 (lam ^ C) Y → w.AuxNs1736 ω Y₀ (T ^ C)⁻¹ → Real.log Y ≤ T → lam ^ C ≤ ω.Λ → Y ^ n * lam ^ C ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.AuxStruct96 ω β q n (aux_sym_55 j (Set.Ioc lo hi)) (T ^ C) (lam * T ^ C) T⁻¹ (T ^ 4)⁻¹ T⁻¹))
    (k c : ℕ) (hk : 1 ≤ k) (hc : k * C + 1 ≤ c) (w : AuxNs1686 L) (β : L ≃ₐ[ℚ] L) (sc : AuxStruct286) (g : aux_sym_6503)
    (hW : w.AuxNs5751 c sc g sc.T) (q : ℕ) [NeZero q] (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q)
    (h_step_38262 : (q : ℝ) ≤ Real.exp sc.T) (i : Fin g.K) (j : Fin sc.n) :
    Nonempty (w.AuxStruct96 sc.ω β q sc.n (aux_sym_55 (j + 1) (g.aux_sym_2084 i)) ((sc.T ^ k) ^ C) (g.β * sc.T * (sc.T ^ k) ^ C)
      (sc.T ^ k)⁻¹ ((sc.T ^ k) ^ 4)⁻¹ (sc.T ^ k)⁻¹) := by
  obtain ⟨⟨hK, h_step_27655, hβ, hlo, hΛ, -, -, -⟩, h_step_33459, h_step_49661⟩ := hW
  obtain ⟨h7, h_step_5984, h_step_29166⟩ := log_le_lem_146 sc
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_45916 := g.fld_2271
  have hη := g.fld_2681
  have h_step_43568 : C ≤ c := by nlinarith
  have aux_sym_7198 : k * C ≤ c := by omega
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hβ
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_step_18879 : (1 : ℝ) ≤ w.aux_sym_9065 := le_trans (by norm_num) w.fld_2853.hundred
  have h_step_45000 : w.aux_sym_9065 ≤ sc.T := le_trans (le_self_pow₀ h_step_18879 (by norm_num)) h_step_49661
  set lam := g.β * Real.exp ((i : ℕ) * g.η) with aux_sym_6910
  have h_step_32984 : g.β ≤ lam := le_mul_of_one_le_right h_step_45916.le (Real.one_le_exp (by positivity))
  have h_step_24759 : lam ≤ g.β * sc.T := by
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) h_step_27655) h_step_45916.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) hη.le
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T ^ k := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by omega))
  have h_step_8002 : (sc.T ^ k) ^ C ≤ lam := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ aux_sym_9572 aux_sym_7198) (le_trans hβ h_step_32984)
  have h_step_42100 : lam ^ C ≤ (g.β * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ (by linarith) h_step_24759 C) (pow_le_pow_right₀ h_step_45884 h_step_43568)
  have aux_sym_4200 : Real.exp g.η < 1.09 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.fld_1681])
    have h2 := g.fld_1681
    have h3 := (abs_le.1 h1).2
    nlinarith
  have hhi : g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η) = lam * Real.exp g.η := by
    rw [aux_sym_6910, mul_assoc, ← Real.exp_add]; ring_nf
  have h_step_41741 : 0 < lam := by positivity
  have h_step_8625 : Real.log sc.Y ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
    nlinarith [sc.log_fld_46]
  have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ C)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 aux_sym_7198)
  have J := hC w β (sc.T ^ k) aux_sym_10464 (le_trans h_step_45000 (le_self_pow₀ aux_sym_9572 (by omega))) sc.n (j + 1) lam lam
    (g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η)) sc.Y ⌊sc.lo⌋₊
    sc.ω q (le_trans h_step_29166 (le_self_pow₀ aux_sym_9572 (by omega))) j.2 h_step_8002 (by linarith)
    (by rw [hhi]; exact lt_mul_of_one_lt_right h_step_41741 (Real.one_lt_exp_iff.2 hη))
    (by rw [hhi]; nlinarith)
    (fun P hP => ⟨le_trans (le_trans h_step_42100 hlo) (sc.aux_sym_7862 P hP).1, (sc.aux_sym_7862 P hP).2⟩)
    (AuxNs1686.AuxNs1736.mono w hinv h_step_33459)
    (le_trans h_step_8625 (le_self_pow₀ aux_sym_9572 (by omega)))
    (le_trans h_step_42100 hΛ)
    (le_trans (mul_le_mul_of_nonneg_left h_step_42100 (by positivity)) hq)
    (le_trans h_step_38262 (Real.exp_le_exp.2 (le_self_pow₀ aux_sym_9572 (by omega))))
  obtain ⟨J⟩ := J
  obtain ⟨J', -⟩ := AuxNs1686.AuxStruct96.mono w J le_rfl (mul_le_mul_of_nonneg_right h_step_24759 (by positivity)) le_rfl le_rfl
    le_rfl
  exact ⟨J'⟩

theorem aux_lem_23585 (h : expLogDef_2 L) : expNnrealDef_4 L := by
  obtain ⟨C, hC⟩ := h
  intro c₁
  refine ⟨(c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40, ?_⟩
  intro w β sc g hW a q _ ha hg aux_sym_4153 hq h_step_38262
  have h_step_48542 : (c₁ + 3) * C + 1 ≤ (c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40 := by nlinarith
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h7, h_step_5984, h_step_29166⟩ := log_le_lem_146 sc
  have hω : w.AuxStruct101 sc.ω := hW.2.1.2.1
  have h_step_18879 : (1 : ℝ) ≤ w.aux_sym_9065 := le_trans (by norm_num) w.fld_2853.hundred
  have h_step_45000 : w.aux_sym_9065 ≤ sc.T := le_trans (le_self_pow₀ h_step_18879 (by norm_num)) hW.2.2
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans (w.card_le_lem_138) h_step_45000
  have J : ∀ p : Fin g.K × Fin sc.n, w.AuxStruct96 sc.ω β q sc.n (aux_sym_55 (p.2 + 1) (g.aux_sym_2084 p.1))
      ((sc.T ^ (c₁ + 3)) ^ C) (g.β * sc.T * (sc.T ^ (c₁ + 3)) ^ C) (sc.T ^ (c₁ + 3))⁻¹
      ((sc.T ^ (c₁ + 3)) ^ 4)⁻¹ (sc.T ^ (c₁ + 3))⁻¹ :=
    fun p => Classical.choice (nonempty_of_exp_log_lem_2 hC (c₁ + 3) _ (by omega) h_step_48542 w β sc g hW q hq h_step_38262 p.1 p.2)
  set X := sc.T ^ (c₁ + 3) with h_step_47152
  set R₀ := X ^ C with h_step_12208
  set aux_sym_3296 := sc.T ^ c₁ with h_step_41557
  have hX : aux_sym_3296 * sc.T ^ 3 = X := by rw [h_step_41557, h_step_47152, pow_add]
  have h_step_13241 : 1 ≤ aux_sym_3296 := one_le_pow₀ aux_sym_9572
  have hX1 : 1 ≤ X := one_le_pow₀ aux_sym_9572
  have hR : 1 ≤ R₀ := one_le_pow₀ hX1
  obtain ⟨⟨hK, -, hβ, -, hΛ, -, -, -⟩, -, -⟩ := hW
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hβ
  have hK0 : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  obtain ⟨s1, s2, aux_sym_7098, aux_sym_9858⟩ := log_le_lem_6 (K₀ := w.aux_sym_9065) hT hX h_step_13241 hR h_step_10953 hK0 hK aux_sym_1930 h_step_29166 (by linarith) h_step_45000
  have h_step_17555 : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
    rw [h_step_12208, h_step_47152, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  have h_step_45884 : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_step_10953) _
  have h_step_54648 : g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤
      (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 (by omega)) (by positivity)
  have h_step_40652 : (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := le_rfl
  have h_step_16341 : ((g.K * sc.n + 1 : ℕ) : ℝ) = g.K * sc.n + 1 := by push_cast; ring
  have hN1 : (1 : ℝ) ≤ g.K * sc.n + 1 := le_add_of_nonneg_left (mul_nonneg hK0 aux_sym_1930)
  have hN2 : (g.K : ℝ) * sc.n + 1 ≤ 2 * sc.T ^ 2 := by nlinarith
  have h_step_12023 : ((g.K : ℝ) * sc.n + 1) * (R₀ + 2) ≤ 6 * sc.T ^ 2 * R₀ := by nlinarith
  have h_step_54353 : 0 < X := by positivity
  have h_step_46413 : 0 ≤ Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    have p2 : (1 : ℝ) ≤ 2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hN1 (by linarith))
        (by norm_num : (0 : ℝ) ≤ 2))
    exact one_le_mul_of_one_le_of_one_le p2 hX1
  have h_step_35407 : (0 : ℝ) ≤ w.aux_sym_9065 := by linarith
  have h_step_46660 : (Fintype.card w.D : ℝ) * (8 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) * ((g.K * sc.n + 1 : ℕ) : ℝ) ^ 3 *
      (((g.K * sc.n + 1 : ℕ) : ℝ) * (g.β * sc.T * R₀) + w.aux_sym_9065 * ((g.K * sc.n + 1 : ℕ) : ℝ) *
        (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) *
        Real.log (2 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) / X⁻¹)) / (aux_sym_3296⁻¹ / 10) ^ 3) ≤ sc.ω.Λ := by
    rw [h_step_16341]
    have hB0 : (0 : ℝ) ≤ ((g.K : ℝ) * sc.n + 1) * (g.β * sc.T * R₀) + w.aux_sym_9065 * ((g.K : ℝ) * sc.n + 1) *
        (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) * Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) :=
      add_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg h_step_35407 (by positivity)) (by positivity)) h_step_46413)
    have hM := aux_le_lem_10148 hT hX h_step_13241 hR h_step_10953 hN1 hN2 (by positivity) h_step_12023 hB0 s2
    refine le_trans (mul_le_mul h_step_53920 hM (by positivity) (by linarith)) ?_
    refine le_trans ?_ (le_trans h_step_54648 (le_trans h_step_40652 hΛ))
    rw [h_step_17555]
    have a1 : sc.T ^ 22 ≤ sc.T ^ 40 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have a2 : R₀ ^ 3 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have a3 : X ^ 4 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
    have : sc.T ^ 22 * R₀ ^ 3 * X ^ 4 ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
      calc sc.T ^ 22 * R₀ ^ 3 * X ^ 4 ≤ sc.T ^ 40 * R₀ ^ 4 * X ^ 8 := by gcongr
        _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
    calc sc.T * (g.β * sc.T ^ 21 * R₀ ^ 3 * X ^ 4) = g.β * (sc.T ^ 22 * R₀ ^ 3 * X ^ 4) := by ring
      _ ≤ g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by gcongr
  let cf : Fin g.K × Fin sc.n → ℝ≥0 := fun p =>
    a p.2 (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η)) - a ((p.2 : ℕ) + 1) (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η))
  obtain ⟨J₁, -⟩ := AuxNs1686.log_sum_eq_of_nnreal_lem w (Finset.univ : Finset (Fin g.K × Fin sc.n)) (N := g.K * sc.n + 1)
    (by simp) (by omega) (fun p => aux_sym_55 ((p.2 : ℕ) + 1) (g.aux_sym_2084 p.1)) cf J hω (inv_pos.2 h_step_54353).le
    (fun p _ => aux_lem_710 p.2.2 measurableSet_Ioc) (fun p _ => tsub_le_self.trans (aux_sym_4153 _ _)) hR
    (by positivity) (inv_pos.2 h_step_54353) (inv_le_one_of_one_le₀ hX1) (by positivity) rfl ((mul_div_assoc _ _ _).trans_le h_step_46660)
  have h_step_55675 : (fun m μ => ∑ p ∈ (Finset.univ : Finset (Fin g.K × Fin sc.n)),
      cf p * aux_sym_55 ((p.2 : ℕ) + 1) (g.aux_sym_2084 p.1) m μ) = a := by
    funext m μ
    rw [hg.exp_finset_eq_of_nnreal_lem ha m μ, Finset.sum_product, Fintype.sum_prod_type]
    simp only [Finset.sum_range]
    rfl
  have J₂ := h_step_55675 ▸ J₁
  have h_step_15949 : X ^ 4 ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    refine le_trans ?_ h_step_45884
    rw [h_step_17555]
    calc X ^ 4 ≤ X ^ 8 * 1 * 1 := by rw [mul_one, mul_one]; exact pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by gcongr <;> exact one_le_pow₀ (by assumption)
  have h_step_52148 : (sc.T ^ (4 * c₁ + 4))⁻¹ = (aux_sym_3296 ^ 4 * sc.T ^ 4)⁻¹ := by rw [h_step_41557, ← pow_mul, ← pow_add]; ring_nf
  have hq' : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ (X ^ 4)⁻¹ := by
    intro P hP
    have aux_sym_2439 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [div_le_iff₀ aux_sym_2439, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h_step_43370 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.aux_sym_7862 P hP).2 _
    calc ((P : ℕ) : ℝ) ^ sc.n * X ^ 4 ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
          mul_le_mul h_step_43370 h_step_15949 (by positivity) (by positivity)
      _ ≤ q := hq
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h_step_7542 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
    have hl : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.aux_sym_7862 P hP).2
    exact le_trans (mul_le_mul_of_nonneg_left hl aux_sym_1930) sc.log_fld_46
  have hτ1 : (X ^ 4)⁻¹ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [h_step_47152, ← pow_mul]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have hτ2 : 2 * (sc.T ^ (4 * c₁ + 4))⁻¹ ≤ 1 := by
    have : (2 : ℝ) ≤ sc.T ^ (4 * c₁ + 4) := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by omega))
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact this
  obtain ⟨aux_sym_1169, -⟩ := AuxNs1686.AuxStruct96.aux_sym_1710 w hω J₂ ha aux_sym_4153 hτ1 hτ2 hq' hh
  have hk := aux_le_lem_7147 hT h_step_13241
  rw [← h_step_52148] at hk
  rw [h_step_16341] at aux_sym_1169
  refine Exists.elim (AuxNs1686.AuxStruct96.mono w aux_sym_1169 (R' := sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40))
    (B' := g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40)) (e' := (sc.T ^ c₁)⁻¹) (ε' := (sc.T ^ c₁)⁻¹)
    ?_ ?_ ?_ le_rfl ?_) fun h_step_46547 _ => ⟨h_step_46547⟩
  · refine le_trans s1 ?_
    rw [h_step_17555]
    have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
    have h1 : sc.T ^ 3 ≤ sc.T ^ 40 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have h2 : R₀ ≤ R₀ ^ 4 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by norm_num)
    have h3 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
    have h4 : R₀ ≤ R₀ ^ 4 * X ^ 8 := le_trans h2 (le_mul_of_one_le_right (by positivity) h3)
    calc sc.T ^ 3 * R₀ ≤ sc.T ^ 40 * (R₀ ^ 4 * X ^ 8) := mul_le_mul h1 h4 (by linarith) (pow_nonneg aux_sym_4786 _)
      _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
  · refine le_trans s2 ?_
    rw [h_step_17555]
    have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
    have hβ : 0 ≤ g.β := g.fld_2271.le
    have h1 : sc.T ^ 10 ≤ sc.T ^ 40 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have h2 : R₀ ^ 2 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have h3 : X ≤ X ^ 8 := by simpa using pow_le_pow_right₀ hX1 (show 1 ≤ 8 by norm_num)
    have h_step_2433 : 0 ≤ R₀ ^ 2 := by positivity
    have h_step_54353 : 0 ≤ X := by linarith
    have hA : 0 ≤ g.β * sc.T ^ 40 := mul_nonneg hβ (pow_nonneg aux_sym_4786 _)
    have hB : 0 ≤ g.β * sc.T ^ 40 * R₀ ^ 4 := mul_nonneg hA (by positivity)
    calc g.β * sc.T ^ 10 * R₀ ^ 2 * X ≤ g.β * sc.T ^ 40 * R₀ ^ 4 * X ^ 8 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hβ) h2 h_step_2433 hA) h3 h_step_54353 hB
      _ = g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by ring
  · linarith
  · linarith

theorem nnreal_le_lem_34 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : expNnrealDef_4 L) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (β : L ≃ₐ[ℚ] L) (sc : AuxStruct286) (g : aux_sym_6503) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → w.AuxNs5751 c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], AuxNs5949 sc.n a → g.AuxNs4445 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T →
      Nonempty (w.AuxNs3805 sc β q a) :=
  nnreal_le_lem_23 L h

end aux_sym_9833.Field.AuxNs305
