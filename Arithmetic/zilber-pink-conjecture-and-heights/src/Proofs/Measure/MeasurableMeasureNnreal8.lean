module
public import Proofs.General.Nnreal47
public import Proofs.Finset.FinsetSum37
public import Proofs.Finset.FinsetCardSumEq20
public import Proofs.General.AuxLeLemmas182
public import Proofs.Measure.MeasureMatrixDetDefs6
public import Proofs.Finset.FinsetLe14
public import Proofs.Measure.MeasurableFinset2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs6633
open AuxNs4213 aux_sym_9833.AuxNs5646

def aux_decl_274 (t μ : ℝ) : ℝ := auxDef_6450 t μ

def aux_sym_4184 (lam μ : ℝ) : ℝ := auxDef_5522 lam μ

def aux_decl_232 (om : ℕ → ℝ → ℝ≥0) (μ : ℝ) : ℕ → ℝ := fun j => (om j μ : ℝ)

def aux_sym_212 (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if 0 < μ then (f e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) i).toNNReal else 0

def pS (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  aux_sym_212 (fun e al aux_sym_4184 ω => AuxNs4213.p e al aux_sym_4184 ω n) t lam e om

def aux_sym_6561 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  aux_sym_212 (fun e al aux_sym_4184 ω => AuxNs4213.q e al aux_sym_4184 ω n) t lam e om

def nnrealDef_223 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  aux_sym_212 (fun e al aux_sym_4184 ω => AuxNs4213.aux_sym_3582 e al aux_sym_4184 ω n) t lam e om

def nnrealDef_66 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  aux_sym_212 (fun e al aux_sym_4184 ω => AuxNs4213.aux_sym_9477 e al aux_sym_4184 ω n) t lam e om

def nnrealDef_9 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  aux_sym_212 (fun e al aux_sym_4184 ω i => if i < n then AuxNs4213.auxDef_6431 e al aux_sym_4184 ω n i - 1 / 2 else 0) t lam e om

def nnrealDef_130 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  aux_sym_212 (fun e al aux_sym_4184 ω i => if i < n then AuxNs4213.auxDef_6884 e al aux_sym_4184 ω n i - 1 / 2 else 0) t lam e om

def aux_sym_6180 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  aux_sym_212 (fun e al aux_sym_4184 ω i => if i ≤ n then AuxNs4213.a' e al aux_sym_4184 ω n i else 0) t lam e om

def auxDef_222 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  aux_sym_212 (fun e al aux_sym_4184 ω i => if i < n then AuxNs4213.c' e al aux_sym_4184 ω n i else 0) t lam e om

structure NnrealStruct4 (t lam e S : ℝ) (k i₀ n : ℕ) (om : ℕ → ℝ → ℝ≥0) : Prop where
  aux_sym_2130 : 0 < t
  k_pos : 1 ≤ k
  aux_sym_2466 : lam = k * t
  aux_sym_1729 : 0 < e
  aux_sym_2272 : e ≤ 1 / 4
  fld_2754 : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n
  aux_sym_3831 : AuxNs5949 i₀ om
  aux_sym_9560 : ∀ i μ, (om i μ : ℝ) ≤ S
  fld_1655 : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (auxDef_8876 t lam μ) 0

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private lemma measurable_lem_152 (h : NnrealStruct4 t lam e S k i₀ n om) :
    (Measurable fun μ => aux_decl_274 t μ) ∧ (Measurable fun μ => aux_sym_4184 lam μ) ∧
      ∀ i, Measurable fun μ => aux_decl_232 om μ i :=
  ⟨measurable_const.min ((measurable_id'.max measurable_const).div_const t),
    (measurable_id'.max measurable_const).div_const lam, fun i => (h.aux_sym_3831.1 i).coe_nnreal_real⟩

private lemma of_nnreal_lem_269 (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (N : ℕ)
    (B : ℝ) (hm : ∀ i, Measurable fun μ => f e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) i)
    (hB : ∀ i μ, 0 < μ → f e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) i ≤ B)
    (hmono : ∀ i μ, 0 < μ → f e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) (i + 1) ≤
      max (f e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) i) 0)
    (hz : ∀ i μ, 0 < μ → N ≤ i → f e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) i ≤ 0) :
    AuxNs5949 N (aux_sym_212 f t lam e om) := by
  refine ⟨fun i => ?_, ⟨B.toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (hm i).real_toNNReal
      measurable_const
  · unfold aux_sym_212
    split_ifs with hμ
    · exact Real.toNNReal_le_toNNReal (hB i μ hμ)
    · exact bot_le
  · unfold aux_sym_212
    split_ifs with hμ
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal', Real.coe_toNNReal']
      exact max_le (hmono i μ hμ) (le_max_right _ _)
    · exact le_rfl
  · funext μ
    simp only [aux_sym_212, Pi.zero_apply]
    split_ifs with hμ
    · exact Real.toNNReal_of_nonpos (hz i μ hμ hi)
    · rfl

private lemma eq_of_nnreal_lem_164 (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) {μ : ℝ}
    (hμ : 0 < μ) : (aux_sym_212 f t lam e om i μ : ℝ) = max (f e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) i) 0 := by
  simp only [aux_sym_212, if_pos hμ, Real.coe_toNNReal']

private lemma aux_le_lem_10689 (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ B : ℝ)
    (hB0 : 0 ≤ B) (hB : 0 < μ → f e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) i ≤ B) :
    (aux_sym_212 f t lam e om i μ : ℝ) ≤ B := by
  unfold aux_sym_212
  split_ifs with hμ
  · rw [Real.coe_toNNReal']
    exact max_le (hB hμ) hB0
  · simpa using hB0

private lemma aux_sym_9855 (h : NnrealStruct4 t lam e S k i₀ n om) : 0 < lam := by
  have ht := h.aux_sym_2130
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  rw [h.aux_sym_2466]
  nlinarith

private lemma aux_le_lem_5212 (h : NnrealStruct4 t lam e S k i₀ n om) (μ : ℝ) : auxDef_8876 t lam μ ≤ 1 := by
  have h1 : auxDef_6450 t μ ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ auxDef_5522 lam μ := div_nonneg (le_max_right _ _) (aux_sym_9855 h).le
  unfold auxDef_8876
  linarith

theorem aux_lem_7883 (h : NnrealStruct4 t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    AuxNs4213.AuxNs327 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n i₀ := by
  have ht := h.aux_sym_2130
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have aux_sym_6910 : 0 < lam := by rw [h.aux_sym_2466]; nlinarith
  refine ⟨h.aux_sym_1729, h.aux_sym_2272, ?_, min_le_left _ _, ?_, fun i => (om i μ).2, ?_, fun i hi => ?_,
    fun i => h.fld_1655 i μ, h.fld_2754⟩
  · exact le_min zero_le_one (div_nonneg (le_max_right _ _) ht.le)
  · exact div_pos (lt_max_of_lt_left hμ) aux_sym_6910
  · exact antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.aux_sym_3831.2.2.1 i μ)
  · simp [aux_decl_232, h.aux_sym_3831.2.2.2 i hi]

theorem aux_le_lem_7806 (h : NnrealStruct4 t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (pS t lam e om n i μ : ℝ) = AuxNs4213.p e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n i ∧
    (aux_sym_6561 t lam e om n i μ : ℝ) = AuxNs4213.q e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n i ∧
    (i < n → (nnrealDef_223 t lam e om n i μ : ℝ) = AuxNs4213.aux_sym_3582 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n i ∧
      (nnrealDef_66 t lam e om n i μ : ℝ) = AuxNs4213.aux_sym_9477 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n i ∧
      (nnrealDef_9 t lam e om n i μ : ℝ) = AuxNs4213.auxDef_6431 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n i - 1 / 2 ∧
      (nnrealDef_130 t lam e om n i μ : ℝ) = AuxNs4213.auxDef_6884 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n i - 1 / 2 ∧
      (auxDef_222 t lam e om n i μ : ℝ) = AuxNs4213.c' e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n i) ∧
    (i ≤ n → (aux_sym_6180 t lam e om n i μ : ℝ) = AuxNs4213.a' e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n i) := by
  have H := aux_lem_7883 h hμ
  obtain ⟨aux_sym_2439, hqp, -, -⟩ := AuxNs4213.aux_le_lem_4025 H i
  have hw := H.fld_2652 i
  simp only [pS, aux_sym_6561, nnrealDef_223, nnrealDef_66, nnrealDef_9, nnrealDef_130, auxDef_222, aux_sym_6180, eq_of_nnreal_lem_164 _ _ _ _ _ _ hμ]
  refine ⟨max_eq_left (by linarith), max_eq_left aux_sym_2439, fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨hX, hY, -, -⟩ := AuxNs4213.aux_le_lem_7703 H i hi
    obtain ⟨h_step_51427, h_step_20570⟩ := AuxNs4213.aux_eq_lem_10562 H i hi
    simp only [if_pos hi]
    refine ⟨max_eq_left ?_, max_eq_left ?_, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left ?_⟩
    · rw [← h_step_51427]
      exact le_max_right _ _
    · rw [← h_step_20570]
      exact le_max_right _ _
    · unfold AuxNs4213.c'
      linarith
  · simp only [if_pos hi]
    refine max_eq_left ?_
    unfold AuxNs4213.a'
    linarith

theorem aux_lem_19954 (h : NnrealStruct4 t lam e S k i₀ n om) :
    AuxNs5949 n (pS t lam e om n) ∧ AuxNs5949 n (aux_sym_6561 t lam e om n) ∧ AuxNs5949 n (nnrealDef_223 t lam e om n) ∧
      AuxNs5949 n (nnrealDef_66 t lam e om n) := by
  obtain ⟨hA, hP, hW⟩ := measurable_lem_152 h
  have hS : ∀ μ i, aux_decl_232 om μ i ≤ S := fun μ i => h.aux_sym_9560 i μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine of_nnreal_lem_269 (fun e al aux_sym_4184 ω => AuxNs4213.p e al aux_sym_4184 ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_lem_167 hA hP hW i) (fun i μ hμ => ?_)
      (fun i μ hμ => le_max_of_le_left (aux_le_lem_1861 (aux_lem_7883 h hμ) i))
      (fun i μ hμ hi => (aux_eq_zero_lem_213 (aux_lem_7883 h hμ) hi).le)
    exact (AuxNs4213.aux_le_lem_4025 (aux_lem_7883 h hμ) i).2.2.1.trans (aux_le_lem_6717 (aux_lem_7883 h hμ) (hS μ))
  · refine of_nnreal_lem_269 (fun e al aux_sym_4184 ω => AuxNs4213.q e al aux_sym_4184 ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_lem_99 hA hP hW i) (fun i μ hμ => ?_)
      (fun i μ hμ => le_max_of_le_left (aux_lem_23822 (aux_lem_7883 h hμ) i))
      (fun i μ hμ hi => (aux_eq_zero_lem_1274 (aux_lem_7883 h hμ) hi).le)
    exact ((AuxNs4213.aux_le_lem_4025 (aux_lem_7883 h hμ) i).2.1.trans (AuxNs4213.aux_le_lem_4025 (aux_lem_7883 h hμ) i).2.2.1).trans
      (aux_le_lem_6717 (aux_lem_7883 h hμ) (hS μ))
  · exact of_nnreal_lem_269 (fun e al aux_sym_4184 ω => AuxNs4213.aux_sym_3582 e al aux_sym_4184 ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_lem_105 hA hP hW i) (fun i μ hμ => aux_le_lem_4577 (aux_lem_7883 h hμ) (hS μ) i)
      (fun i μ hμ => aux_lem_25894 (aux_lem_7883 h hμ) i) (fun i μ hμ hi => (aux_eq_zero_lem_893 (aux_lem_7883 h hμ) hi).le)
  · exact of_nnreal_lem_269 (fun e al aux_sym_4184 ω => AuxNs4213.aux_sym_9477 e al aux_sym_4184 ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_lem_10 hA hP hW i) (fun i μ hμ => aux_le_lem_7857 (aux_lem_7883 h hμ) (hS μ) i)
      (fun i μ hμ => aux_le_lem_6392 (aux_lem_7883 h hμ) i) (fun i μ hμ hi => (aux_eq_zero_lem_347 (aux_lem_7883 h hμ) hi).le)

theorem aux_lem_14819 (h : NnrealStruct4 t lam e S k i₀ n om) :
    AuxNs5949 n (nnrealDef_9 t lam e om n) ∧ AuxNs5949 n (nnrealDef_130 t lam e om n) ∧ AuxNs5949 n (auxDef_222 t lam e om n) ∧
      AuxNs5949 (n + 1) (aux_sym_6180 t lam e om n) := by
  obtain ⟨hA, hP, hW⟩ := measurable_lem_152 h
  have hS : ∀ μ i, aux_decl_232 om μ i ≤ S := fun μ i => h.aux_sym_9560 i μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine of_nnreal_lem_269 (fun e al aux_sym_4184 ω i => if i < n then AuxNs4213.auxDef_6431 e al aux_sym_4184 ω n i - 1 / 2 else 0) t lam e om n
      (S + 1 + n)
      (fun i => Measurable.ite (MeasurableSet.const _) ((measurable_lem_148 hA hP hW i).sub_const _) measurable_const)
      (fun i μ hμ => aux_le_lem_9764 (aux_lem_7883 h hμ) (hS μ) i) (fun i μ hμ => aux_le_lem_5275 (aux_lem_7883 h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine of_nnreal_lem_269 (fun e al aux_sym_4184 ω i => if i < n then AuxNs4213.auxDef_6884 e al aux_sym_4184 ω n i - 1 / 2 else 0) t lam e om n
      (S + 1 + n)
      (fun i => Measurable.ite (MeasurableSet.const _) ((measurable_lem_151 hA hP hW i).sub_const _) measurable_const)
      (fun i μ hμ => aux_le_lem_4195 (aux_lem_7883 h hμ) (hS μ) i) (fun i μ hμ => aux_le_lem_4796 (aux_lem_7883 h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine of_nnreal_lem_269 (fun e al aux_sym_4184 ω i => if i < n then AuxNs4213.c' e al aux_sym_4184 ω n i else 0) t lam e om n
      (S + 1 + n) (fun i => Measurable.ite (MeasurableSet.const _) (measurable_lem_24 hA hP hW i) measurable_const)
      (fun i μ hμ => aux_sym_1813 (aux_lem_7883 h hμ) (hS μ) i) (fun i μ hμ => aux_lem_24899 (aux_lem_7883 h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine of_nnreal_lem_269 (fun e al aux_sym_4184 ω i => if i ≤ n then AuxNs4213.a' e al aux_sym_4184 ω n i else 0) t lam e om (n + 1)
      (S + 1 + n) (fun i => Measurable.ite (MeasurableSet.const _) (measurable_lem_92 hA hP hW i) measurable_const)
      (fun i μ hμ => aux_sym_3161 (aux_lem_7883 h hμ) (hS μ) i) (fun i μ hμ => aux_le_lem_5935 (aux_lem_7883 h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i ≤ n by omega), le_refl]

theorem aux_lem_1513 (h : NnrealStruct4 t lam e S k i₀ n om) :
    AuxNs5949 n (aux_sym_9833.auxDef_4841 (auxDef_8876 t lam) e om) ∧ AuxNs5949 n (aux_sym_9833.auxDef_2225 e om) := by
  obtain ⟨hA, hP, hW⟩ := measurable_lem_152 h
  have he := h.aux_sym_1729
  have hn : i₀ + 3 ≤ n := aux_le_lem_5711 (aux_lem_7883 h one_pos)
  have hanti : ∀ μ, Antitone (aux_decl_232 om μ) := fun μ =>
    antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.aux_sym_3831.2.2.1 i μ)
  have hz : ∀ μ i, i₀ ≤ i → aux_decl_232 om μ i = 0 := fun μ i hi => by simp [aux_decl_232, h.aux_sym_3831.2.2.2 i hi]
  have hS : ∀ μ i, aux_decl_232 om μ i ≤ S := fun μ i => h.aux_sym_9560 i μ
  refine ⟨⟨fun i => (measurable_lem_34 hA hP hW i).real_toNNReal, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi => ?_⟩, ⟨fun i => ?_, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩⟩
  · exact Real.toNNReal_le_toNNReal (aux_le_lem_3768 _ (aux_le_lem_5212 h μ) he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (aux_le_lem_5923 _ (hanti μ) i)
  · funext μ
    simp only [aux_sym_9833.auxDef_4841, Pi.zero_apply]
    rw [aux_eq_zero_lem_177 (w := fun j => (om j μ : ℝ)) _ he (hz μ) hn hi, Real.toNNReal_zero]
  · unfold aux_sym_9833.auxDef_2225 AuxNs5789.auxDef_2225
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const |>.real_toNNReal
  · exact Real.toNNReal_le_toNNReal (aux_le_lem_6790 he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (aux_le_lem_2812 (hanti μ) i)
  · funext μ
    simp only [aux_sym_9833.auxDef_2225, Pi.zero_apply]
    rw [aux_eq_zero_lem_1958 (w := fun j => (om j μ : ℝ)) he (hz μ) hn hi, Real.toNNReal_zero]

theorem eq_of_nnreal_lem_166 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) :
    (aux_sym_9833.auxDef_4841 (auxDef_8876 t lam) e om i μ : ℝ) = AuxNs4213.aux_sym_768 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) i ∧
      (aux_sym_9833.auxDef_2225 e om i μ : ℝ) = AuxNs4213.aux_sym_4699 e (aux_decl_232 om μ) i := by
  exact ⟨Real.coe_toNNReal _ (le_max_right _ _), Real.coe_toNNReal _ (le_max_right _ _)⟩

theorem aux_le_lem_1851 (h : NnrealStruct4 t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (aux_sym_6561 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (nnrealDef_223 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (nnrealDef_66 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (nnrealDef_9 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (nnrealDef_130 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (aux_sym_6180 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (auxDef_222 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (aux_sym_9833.auxDef_4841 (auxDef_8876 t lam) e om i μ : ℝ) ≤ S + n + 2 ∧ (aux_sym_9833.auxDef_2225 e om i μ : ℝ) ≤ S + n + 2 := by
  have hS : ∀ i, aux_decl_232 om μ i ≤ S := fun i => h.aux_sym_9560 i μ
  have hw0 : 0 ≤ aux_decl_232 om μ 0 := (om 0 μ).2
  have hS0 : 0 ≤ S := hw0.trans (hS 0)
  have hB0 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have h_step_45557 : ∀ x : ℝ, x ≤ S + 1 + n → x ≤ S + n + 2 := fun x hx => by linarith
  refine ⟨aux_le_lem_10689 (fun e al aux_sym_4184 ω => AuxNs4213.p e al aux_sym_4184 ω n) t lam e om i μ _ hB0 fun hμ => h_step_45557 _
      ((AuxNs4213.aux_le_lem_4025 (aux_lem_7883 h hμ) i).2.2.1.trans (aux_le_lem_6717 (aux_lem_7883 h hμ) hS)),
    aux_le_lem_10689 (fun e al aux_sym_4184 ω => AuxNs4213.q e al aux_sym_4184 ω n) t lam e om i μ _ hB0 fun hμ => h_step_45557 _
      (((AuxNs4213.aux_le_lem_4025 (aux_lem_7883 h hμ) i).2.1.trans (AuxNs4213.aux_le_lem_4025 (aux_lem_7883 h hμ) i).2.2.1).trans
        (aux_le_lem_6717 (aux_lem_7883 h hμ) hS)),
    aux_le_lem_10689 (fun e al aux_sym_4184 ω => AuxNs4213.aux_sym_3582 e al aux_sym_4184 ω n) t lam e om i μ _ hB0 fun hμ => h_step_45557 _
      (aux_le_lem_4577 (aux_lem_7883 h hμ) hS i),
    aux_le_lem_10689 (fun e al aux_sym_4184 ω => AuxNs4213.aux_sym_9477 e al aux_sym_4184 ω n) t lam e om i μ _ hB0 fun hμ => h_step_45557 _
      (aux_le_lem_7857 (aux_lem_7883 h hμ) hS i),
    aux_le_lem_10689 (fun e al aux_sym_4184 ω i => if i < n then AuxNs4213.auxDef_6431 e al aux_sym_4184 ω n i - 1 / 2 else 0) t lam e om i μ _ hB0
      fun hμ => h_step_45557 _ (aux_le_lem_9764 (aux_lem_7883 h hμ) hS i),
    aux_le_lem_10689 (fun e al aux_sym_4184 ω i => if i < n then AuxNs4213.auxDef_6884 e al aux_sym_4184 ω n i - 1 / 2 else 0) t lam e om i μ _ hB0
      fun hμ => h_step_45557 _ (aux_le_lem_4195 (aux_lem_7883 h hμ) hS i),
    aux_le_lem_10689 (fun e al aux_sym_4184 ω i => if i ≤ n then AuxNs4213.a' e al aux_sym_4184 ω n i else 0) t lam e om i μ _ hB0
      fun hμ => h_step_45557 _ (aux_sym_3161 (aux_lem_7883 h hμ) hS i),
    aux_le_lem_10689 (fun e al aux_sym_4184 ω i => if i < n then AuxNs4213.c' e al aux_sym_4184 ω n i else 0) t lam e om i μ _ hB0
      fun hμ => h_step_45557 _ (aux_sym_1813 (aux_lem_7883 h hμ) hS i), ?_, ?_⟩
  · rw [(eq_of_nnreal_lem_166 t lam e om i μ).1]
    have h1 : AuxNs4213.aux_sym_768 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) i ≤ S + 1 :=
      aux_le_lem_3768 _ (aux_le_lem_5212 h μ) h.aux_sym_1729 hS hw0 i
    linarith
  · rw [(eq_of_nnreal_lem_166 t lam e om i μ).2]
    have h1 : AuxNs4213.aux_sym_4699 e (aux_decl_232 om μ) i ≤ S + 1 := aux_le_lem_6790 h.aux_sym_1729 hS hw0 i
    linarith

end aux_sym_9833.AuxNs6633
