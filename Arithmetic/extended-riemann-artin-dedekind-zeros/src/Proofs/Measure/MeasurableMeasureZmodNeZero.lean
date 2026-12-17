module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter40
public import Proofs.Matrix.MatrixDetAlgHomEq4
public import Proofs.Measure.MeasurableMeasureMatrix17
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureNnreal4
public import Proofs.Measure.MeasureZmodPrime122

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.MeasureZmodNs45

theorem exp_log_ne_zero_lem_2 : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ r → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q q' : ℕ) [NeZero Q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q →
      Real.log Q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ (J₁ : ∀ α, w.AuxNs3805 sc Q (nnrealDef_126 g f r k α)) (aux_sym_1634 : ∀ α, w.AuxNs3805 sc Q (nnrealDef_209 g f r m α)),
      auxDef_258 sc (sc.τ / sc.T) (zmodNnrealDef_25 r k m J₁ aux_sym_1634 q' ϖ R)
        (fun P E => aux_sym_10693 sc.n ϖ m k g f P (zmodDef_229 k m E)) (20 * aux_sym_7357.aux_decl_302 sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc g h_step_4520 h_step_26254 aux_sym_9897 h_step_29810 Θ r m k hr aux_sym_1068 hrn h_step_8765 hΘ aux_sym_7601 h_step_55190 h_step_35486 hη ϖ i₀ hi₀ hϖ f aux_sym_875 hft R hR1 h_step_2433
    Q q' _ _ hQ h_step_6634 hq' J₁ aux_sym_1634
  let J : ∀ i α, w.AuxNs3805 sc Q (nnrealDef_184 g f r m k i α) :=
    @Fin.cons 2 (fun i => ∀ α, w.AuxNs3805 sc Q (nnrealDef_184 g f r m k i α)) aux_sym_1634 (fun _ => J₁)
  have h_step_25907 : zmodNnrealDef_25 r k m J₁ aux_sym_1634 q' ϖ R = AuxStruct302.smul 3 (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun i =>
      AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => q') (aux_sym_1160 i) 0
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) 0 (J i)))) := by
    unfold zmodNnrealDef_25 nnrealDef_221
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [h_step_25907]
  classical
  have aux_sym_2202 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
    refine ⟨by norm_num, fun v => ?_⟩
    fin_cases v <;> simp
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_33949 : ((3 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := aux_le_lem_6929 hΘ aux_sym_7601
    norm_num
    linarith
  have aux_sym_2965 : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := aux_le_lem_6929 hΘ aux_sym_7601
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp; linarith
    · simp; linarith
  have htT : sc.T ≤ ϖ := by
    obtain ⟨-, -, hβ, -⟩ := h_step_4520.2
    have aux_sym_10464 : sc.T ^ 2 ≤ sc.T ^ 3000 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have he : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.fld_2681; positivity)
    have h_step_45916 : 0 < g.β := g.fld_2271
    have hbe : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right h_step_45916.le he
    have h_step_40367 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.aux_sym_5686]
    rw [hϖ]
    linarith [sc.aux_sym_5686]
  have h_step_25335 : (ϖ : ℝ) ≤ sc.G := by
    obtain ⟨-, aux_sym_4200, hβ, -⟩ := h_step_4520.2
    have hi : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right _ _).trans hi₀
    have he : Real.exp (i₀ * g.η) ≤ sc.T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi g.fld_2681.le)).trans aux_sym_4200
    have h_step_45916 : 0 < g.β := g.fld_2271
    have h_step_17974 : 1 ≤ g.β * sc.T := by
      have : (1 : ℝ) ≤ sc.T ^ 3000 := one_le_pow₀ aux_sym_9572
      nlinarith
    have aux_sym_5406 : g.β * sc.T ≤ (g.β * sc.T) ^ 3000 := le_self_pow₀ h_step_17974 (by norm_num)
    rw [hϖ]
    nlinarith
  have hΛ : sc.G ^ 100 ≤ sc.ω.Λ := by
    have aux_sym_4939 : 1 ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
    exact (pow_le_pow_right₀ aux_sym_4939 (by norm_num)).trans h_step_29810
  have hnd : ∀ i (u : ℤ), aux_sym_1160 i = some u → |u| ≤ 2 := by
    intro i u h
    fin_cases i <;> simp [aux_sym_1160] at h <;> subst h <;> norm_num
  have hc : ∀ i, ((aux_sym_4323 (aux_sym_1160 i) : ℝ≥0) : ℝ) + r + ((0 : Fin 3 → ℝ≥0) i : ℝ≥0) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := aux_le_lem_6929 hΘ aux_sym_7601
    intro i
    have h_step_19795 : ((aux_sym_4323 (aux_sym_1160 i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [aux_sym_4323, aux_sym_1160] <;> norm_num
    simp only [Pi.zero_apply, NNReal.coe_zero, add_zero]
    linarith
  have hst : ∀ i α, AuxNs5949 sc.n (nnrealDef_184 g f r m k i α) := by
    intro i α
    rcases aux_sym_5327 g f r m k i α with h | h <;> rw [h]
    · exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
    · exact aux_lem_1722 g f aux_sym_875
  have hg : ∀ i α j μ, nnrealDef_184 g f r m k i α j μ ≤ 1 := by
    intro i α j μ
    rcases aux_sym_5327 g f r m k i α with h | h <;> rw [h]
    · simp
    · rw [aux_eq_lem_14154]
      unfold aux_sym_305.aux_sym_294
      split_ifs <;> simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := aux_le_lem_6929 hΘ aux_sym_7601
    rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have aux_sym_5417 : ∀ (i : Fin 3) (α : Unit × Fin (r + 1)), Real.log (((fun _ _ => Q) : Fin 3 → Unit × Fin (r + 1) → ℕ) i α) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    intro i α
    have : 0 ≤ Real.log (q' : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q'))
    simp only
    linarith
  have h_step_48140 : ∀ (i : Fin 3) (α β : Unit × Fin (r + 1)), 3 ^ r * (r + 1) * (((fun _ => q') : Unit × Fin (r + 1) → ℕ) β : ℝ) *
      sc.T ^ 10 ≤ ((fun _ _ => Q) : Fin 3 → Unit × Fin (r + 1) → ℕ) i α := by
    intro i α β
    simp only
    calc (3 : ℝ) ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 10 = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ (Q : ℝ) := hQ
  have hQ' : ∀ α : Unit × Fin (r + 1), 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (((fun _ => q') : Unit × Fin (r + 1) → ℕ) α) :=
    fun _ => hq'
  have ho : ∀ i, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => q') (aux_sym_1160 i)
      ((0 : Fin 3 → ℝ≥0) i) (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) ((0 : Fin 3 → ℝ≥0) i) (J i)))) (R / ϖ) (aux_sym_7357.aux_decl_302 sc 5) := by
    intro i
    have h_step_47700 : (0 : ℝ) < ϖ := by linarith [sc.aux_sym_5686]
    refine aux_sym_10207.AuxNs200.MeasureNnrealNs5.aux_lem_6665 (aux_sym_86.of_log_nnreal_lem_12 aux_sym_9897 (aux_sym_1160 i) (hnd i) _ _ (hc i) (J i)
      hQ' (fun _ => h_step_6634) hnm) ?_
    rw [le_div_iff₀ h_step_47700]
    linarith [hR1]
  have S0 := aux_sym_86.nnreal_finset_of_log_lem (Φ := Unit) aux_sym_9897 aux_sym_11033 (by norm_num) h_step_33949 aux_sym_2202 aux_sym_2965 ϖ htT h_step_25335 R h_step_2433 hΛ aux_sym_1160
    hnd (fun i => aux_sym_4323 (aux_sym_1160 i)) 0 hc hst hg hnm aux_sym_5417 J h_step_48140 hQ' ho
  have h_step_44170 : 1 < 3 * (ϖ : ℝ) := by linarith [sc.aux_sym_5686]
  have h_step_34436 : ∀ P ∈ sc.ω.S, r < (P : ℕ) ∧ 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ) := by
    obtain ⟨-, aux_sym_4200, hβ, hlo, -, h_step_16423, h_step_12496, -⟩ := h_step_4520.2
    intro P hP
    have h_step_10751 : sc.lo + 1 ≤ ((P : ℕ) : ℝ) := by
      have h := (h_step_12496 P hP).1
      rw [h_step_16423]
      exact_mod_cast h
    have hi : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right _ _).trans hi₀
    have he : Real.exp (i₀ * g.η) ≤ sc.T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi g.fld_2681.le)).trans aux_sym_4200
    have h_step_45916 : 0 < g.β := g.fld_2271
    have aux_sym_9278 : sc.T ≤ sc.T ^ 3000 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have h_step_7662 : 100 ≤ g.β := by linarith [sc.aux_sym_5686]
    have h_step_45884 : 100 * 100 ≤ g.β * sc.T := mul_le_mul h_step_7662 sc.aux_sym_5686 (by norm_num) h_step_45916.le
    have h_step_49283 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) (by linarith)
    have h_step_49918 : 2 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hsq : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ 3000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
    have h_step_10300 : (r : ℝ) ≤ sc.T := by
      have : Θ ≤ Θ ^ 3000 := le_self_pow₀ h_step_36657 (by norm_num)
      linarith
    have h4 : 4 * (ϖ : ℝ) ≤ 8 / 5 * (g.β * sc.T) := by
      rw [hϖ]
      have := mul_le_mul_of_nonneg_left he h_step_45916.le
      linarith
    refine ⟨?_, ?_⟩
    · have : (r : ℝ) < ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    · linarith
  have h_step_30031 : ∀ j μ, nnrealFinsetIndicatorDef_6 g f j μ = aux_sym_305.aux_sym_294 (finsetSumDef_115 g f) j μ := aux_eq_lem_14154 g f
  have h_step_44527 : ∀ P ∈ sc.ω.S, aux_sym_305.AuxNs3906 (P : ℕ) sc.n ϖ (finsetSumDef_115 g f) := by
    intro P hP
    have h_step_41930 : aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.aux_sym_545.1 P
    refine ⟨?_, aux_le_lem_6706 g f aux_sym_875, fun μ hμ => ?_, ?_⟩
    · classical
      unfold finsetSumDef_115
      refine Finset.measurable_sum _ fun i _ => ?_
      exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
    · by_cases h : ∃ i₀ < g.K, μ ∈ g.aux_sym_2084 i₀
      · obtain ⟨i₀, hi₀, hμ'⟩ := h
        rw [aux_eq_lem_10246 g f hi₀ hμ']
        by_contra aux_sym_8036
        exact hμ ((hft i₀ aux_sym_8036).2 hμ')
      · simp only [not_exists, not_and] at h
        exact aux_eq_zero_lem_1510 g f h
    · rw [h_step_41930]
      intro μ hμ
      exact ⟨by linarith [hμ.1], by linarith [hμ.2, (h_step_34436 P hP).2]⟩
  have h_step_2030 : ∀ P ∈ sc.ω.S, ∀ E : aux_sym_1797 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
      aux_sym_10693 sc.n ϖ m k g f P (zmodDef_229 k m E) = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
        aux_sym_312 (P : ℕ) (Finset.univ.image fun i => AuxNs269.aux_sym_205 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
          (aux_sym_86.zmodNnrealDef_27 (w := w) P sc.n ![0, 1, 2] aux_sym_1160 ϖ (fun i => aux_sym_4323 (aux_sym_1160 i)) 0 (nnrealDef_184 g f r m k) E)
          (aux_sym_86.zmodDef_273 (P : ℕ) (1, 0))) :=
    fun P hP E hE => nnreal_finset_eq_of_zmod_lem_4 aux_sym_1068 sc.aux_sym_1418 (by
      intro h0; rw [h0] at h_step_44170; norm_num at h_step_44170) P (sc.ω.aux_sym_9979 P hP) (h_step_34436 P hP).1 (h_step_44527 P hP) h_step_30031 hst E hE
  have h_step_1806 : aux_sym_7357.aux_decl_302 sc 6 + 10 * aux_sym_7357.aux_decl_302 sc 5 ≤ 20 * aux_sym_7357.aux_decl_302 sc 6 ∧
      3 * (aux_sym_7357.aux_decl_302 sc 6 + 10 * aux_sym_7357.aux_decl_302 sc 5) ≤ 20 * aux_sym_7357.aux_decl_302 sc 6 := by
    have h3 := aux_le_lem_6929 hΘ aux_sym_7601
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have h5 := aux_le_lem_7609 sc h2
    have aux_sym_10106 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := by unfold aux_sym_7357.aux_decl_302; positivity
    constructor <;> linarith
  intro X hX
  have hM := S0 X hX
  unfold AuxNs26.AuxNs6603 at hM ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM.trans h_step_1806.1)
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun aux_sym_6193 => hP.2 ?_⟩
    intro E hE h_step_24901
    have h1 := aux_sym_6193 E hE h_step_24901
    rw [h_step_2030 P hP.1 E hE]
    show dist (w.A.auxDef_6224 P ((3 : ℝ≥0) • _)) _ ≤ _
    rw [aux_sym_279.eq_of_nnreal_lem_449, (w.core P).eq_of_nnreal_lem_250, aux_sym_10020.dist_eq_of_nnreal_lem]
    have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
    rw [h3]
    calc (3 : ℝ) * dist _ _ ≤ 3 * (aux_sym_7357.aux_decl_302 sc 6 + 10 * aux_sym_7357.aux_decl_302 sc 5) := by
          gcongr
          exact h1
      _ ≤ 20 * aux_sym_7357.aux_decl_302 sc 6 := h_step_1806.2
  · intro P _ _
    exact sc.ω.nonneg P

end aux_sym_10207.aux_sym_142
