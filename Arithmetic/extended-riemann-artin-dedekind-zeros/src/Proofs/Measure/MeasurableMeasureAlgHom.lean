module
public import Proofs.Measure.MeasureNnrealFinset7
public import Proofs.Measure.MeasureZmodDistLe60
public import Proofs.Measure.MeasureMatrixDet19
public import Proofs.Measure.MeasurableIndicatorLe
public import Proofs.Measure.MeasureMatrixDet16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs4137

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838
open aux_sym_10207.MeasureMatrixNs54 aux_sym_9833.Cone

private theorem of_nnreal_lem_445 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : AuxNs5949 m a) (hmn : m ≤ n) : AuxNs5949 n a :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hmn.trans hj)⟩

theorem zmod_log_ne_zero_lem (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Unit Empty σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, AuxNs207.auxDef_4804 ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
      sc.ω.AuxNs6603 (1 / 4) fun P =>
        ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun ω α => E α ω) →
          (∀ α, aux_sym_297 (fun ω => E α ω ≠ aux_sym_4713 _ (aux_sym_1850 fun o => zmodDef_292 (B' o) (Z o) α) ω) ≤ sc.τ) →
          aux_sym_6129 (w.A.auxDef_6224 P ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y
          (fun o => zmodDef_292 (B' o) (Z o)))) (aux_sym_9505 (w.A.res P) B') ≤
            aux_sym_6129 (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (nnrealFinsetIUnionDef g m l L) (E α)) (aux_sym_9505 (w.A.res P) B') +
              ((sc.T ^ c₁)⁻¹ + 40 / σ') * √(∑ α, Real.log (Q α)) := by
  obtain ⟨cS, hS0⟩ := aux_sym_10207.AuxNs124.zmod_dist_lem c₁
  refine ⟨max cS 1, fun c hc w sc g h_step_51115 hG σ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hsupp hhi h_step_26770 J k ν hν hk h_step_33949
    h_step_11153 σ' hσ h_step_41347 h_step_16452 hΛ R hR1 h_step_2433 s hs h_step_53213 B' Z h_step_10233 => ?_⟩
  have h_step_13127 : cS ≤ c := le_of_max_le_left hc
  have hc1 : 1 ≤ c := le_of_max_le_right hc
  have hB : AuxNs2909 (fun o => zmodDef_292 (B' o) (Z o)) :=
    aux_sym_10207.AuxNs207.aux_lem_24513 aux_sym_10207.AuxNs124.aux_lem_29417 _ h_step_10233
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hβ : 1 ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := h_step_51115.2.2.2.1
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    linarith
  have aux_sym_3898 : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h1 := hCS.fld_2502 ()
    have h_step_8519 : 0 ≤ H := by linarith [hCS.aux_sym_6723]
    have h2 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ (by linarith) (by nlinarith) c
    have h3 : H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h_step_8519) (Nat.cast_nonneg _)
    exact h3.trans h1
  have h_step_45126 := hS0 c h_step_13127 e J hν hk h_step_33949 hCS.aux_sym_6723 h_step_11153 hCS.log_fld_53 aux_sym_3898 σ' hσ hΛ R hR1 h_step_2433 s hs h_step_53213 h_step_51115.1.1 _ hB
  have h_step_52168 := zmod_le_of_log_lem c hc1 sc g h_step_51115 ν hν h_step_33949 hCS.aux_sym_6723 hCS.log_fld_53 h_step_11153 s hs h_step_53213
  refine AuxNs26.AuxNs6603.mono _ (AuxNs26.AuxNs6603.aux_decl_400 _ h_step_45126 h_step_52168) (by norm_num) fun P _ hP E h_step_50981 h_step_25703 => ?_
  obtain ⟨hP1, h7, hinj, hsne⟩ := hP
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_step_36301 : AuxNs1163 sc.τ E (fun α => aux_sym_1850 fun o => zmodDef_292 (B' o) (Z o) α) := ⟨h_step_50981, h_step_25703⟩
  have h_step_36340 : Function.Injective fun v => ((ν v : ℤ) : aux_sym_7243 P) := by
    intro a b h
    apply hinj
    apply (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)).injective
    simpa using h
  have hsK : ∀ v, (((s - ν v : ℤ)) : aux_sym_7243 P) ≠ 0 := by
    intro v h
    apply hsne v
    apply (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)).injective
    rw [Int.cast_sub, sub_eq_zero] at h
    simpa using h
  have h_step_17038 : ∀ α, AuxNs5949 sc.n (st α) := fun α => of_nnreal_lem_445 (hCS.aux_sym_3831 α) hCS.depth
  obtain ⟨aux_sym_10268, h_step_18207⟩ := aux_sym_8699 w P h7 e h_step_17038 hCS.aux_sym_3472 ν σ' s h_step_50981
  have hd := hP1 E h_step_36301 h_step_36340 hsK _ aux_sym_10268
  rw [h_step_18207] at hd
  have h_step_46249 : Loc B' := (AuxNs2909.aux_decl_90 h_step_10233).1
  set X := w.A.auxDef_6224 P ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y
    (fun o => zmodDef_292 (B' o) (Z o))) with hX
  set y := aux_sym_1053 w P h7 sc.n e st σ' E with hy
  set Y := (((k : ℝ≥0) * σ')⁻¹ • (w.core P).aux_decl_62 (aux_sym_312 (P : ℕ) (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_decl_114 P ν) y
    (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 P s))) with h_step_47949
  have h_step_44927 : aux_sym_6129 X (aux_sym_9505 (w.A.res P) B') ≤ aux_sym_6129 Y (aux_sym_9505 (w.A.res P) B') + dist X Y * aux_sym_2804 (aux_sym_9505 (w.A.res P) B') := by
    have h4 := aux_le_lem_3977 (aux_sym_9505 (w.A.res P) B') X Y
    rw [aux_sym_876 (aux_sym_9505 (w.A.res P) B') X, aux_sym_876 (aux_sym_9505 (w.A.res P) B') Y] at h4
    have h5 := (abs_le.1 h4).2
    nlinarith [aux_sym_6881 (aux_sym_9505 (w.A.res P) B'), dist_nonneg (x := X) (y := Y)]
  have h_step_10838 : aux_sym_6129 Y (aux_sym_9505 (w.A.res P) B') = aux_sym_6129 (((k : ℝ≥0) * σ')⁻¹ • aux_sym_312 (P : ℕ) (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_decl_114 P ν) y
      (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 P s)) (aux_sym_9505 (w.core P).W' B') := by
    rw [h_step_47949, ← (w.core P).eq_of_nnreal_lem_250, ← (w.core P).aux_eq_lem_12468 h_step_46249, ((w.core P).aux_eq_lem_14581 _ _).1]
  have h_step_23693 : MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.aux_sym_2084 i) :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioc
  have h_step_3053 : AuxNs5949 sc.n (nnrealFinsetIUnionDef g m l L) := aux_lem_710 hCS.depth h_step_23693
  have hle : ∀ α j μ, st α j μ ≤ nnrealFinsetIUnionDef g m l L j μ := by
    intro α j μ
    by_cases h0 : st α j μ = 0
    · rw [h0]; exact zero_le
    have hjm : j < m := by
      by_contra hj
      exact h0 (by rw [(hCS.aux_sym_3831 α).2.2.2 j (not_lt.1 hj)]; rfl)
    obtain ⟨i, hi, hμ⟩ := hCS.supp α j μ h0
    have hmem : μ ∈ ⋃ i ∈ Finset.Ico l (l + L), g.aux_sym_2084 i := Set.mem_biUnion hi hμ
    have hind : (⋃ i ∈ Finset.Ico l (l + L), g.aux_sym_2084 i).indicator (1 : ℝ → ℝ≥0) μ = 1 :=
      Set.indicator_of_mem hmem _
    simp only [nnrealFinsetIUnionDef, aux_sym_55, hjm, ↓reduceIte, hind]
    exact hCS.le_one α j μ
  have hfr := nnreal_le_of_zmod_prime_lem (w.sys P h7) w.aux_sym_545 e h_step_17038 hCS.aux_sym_3472 h_step_3053 hle hsupp ν hk hinj σ' hσ h_step_41347 h_step_16452 s
    (E := fun ω α => E α ω) h_step_50981 h_step_46249
  have h_step_14909 : (w.core P).aux_decl_62 (aux_decl_413 (w.sys P h7) sc.n (fun _ => nnrealFinsetIUnionDef g m l L) fun ω α => E α ω) =
      aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (nnrealFinsetIUnionDef g m l L) (E α) := by
    rw [aux_decl_413, aux_sym_9833.eq_of_finset_lem_235]
    simp [AuxNs1686.aux_decl_194, h7]
  have aux_sym_903 : aux_sym_6129 Y (aux_sym_9505 (w.A.res P) B') ≤ aux_sym_6129 (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (nnrealFinsetIUnionDef g m l L) (E α))
      (aux_sym_9505 (w.A.res P) B') := by
    rw [h_step_10838, ← h_step_14909, ← (w.core P).aux_eq_lem_12468 h_step_46249, ((w.core P).aux_eq_lem_14581 _ _).1]
    exact hfr
  have h_step_14260 : aux_sym_2804 (aux_sym_9505 (w.A.res P) B') ≤ √(∑ α, Real.log (Q α)) := by
    have h2 : aux_sym_2804 (aux_sym_9505 (w.A.res P) B') ^ 2 = ∑ α, Real.log (Q α) := by
      rw [aux_eq_lem_12804 h_step_46249, (AuxNs2909.aux_decl_90 h_step_10233).H, Fintype.card_pi, Nat.cast_prod,
        Real.log_prod (fun α _ => by rw [ZMod.card]; exact_mod_cast NeZero.ne (Q α))]
      simp [ZMod.card]
    rw [← h2, Real.sqrt_sq (aux_sym_6881 _)]
  have h_step_41279 : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have hdn : dist X Y * aux_sym_2804 (aux_sym_9505 (w.A.res P) B') ≤
      ((sc.T ^ c₁)⁻¹ + 40 / σ') * √(∑ α, Real.log (Q α)) := by
    have h_step_41701 : (sc.T ^ c₁)⁻¹ + 20 / (σ' : ℝ) ≤ (sc.T ^ c₁)⁻¹ + 40 / σ' := by
      gcongr
      norm_num
    calc dist X Y * aux_sym_2804 (aux_sym_9505 (w.A.res P) B') ≤ ((sc.T ^ c₁)⁻¹ + 20 / (σ' : ℝ)) * √(∑ α, Real.log (Q α)) :=
          mul_le_mul hd h_step_14260 (aux_sym_6881 _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h_step_41701 (Real.sqrt_nonneg _)
  linarith

end aux_sym_10207.AuxNs124.AuxNs4137
