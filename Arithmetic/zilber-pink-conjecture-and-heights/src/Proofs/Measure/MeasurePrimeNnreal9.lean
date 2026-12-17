module
public import Proofs.Measure.MeasurableMeasureNnreal8
public import Proofs.Measure.MeasureZmodPrime172
public import Proofs.Measure.MeasureMatrixDetDefs6
public import Proofs.Measure.MeasurableMeasureIntegrable171
public import Proofs.Measure.MeasurableMeasureIntegralLt8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs1532
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 AuxNs6633 Cone MeasurableMeasureNs33

def nnrealDef_11 (t : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then t.toNNReal * (om i μ + 1) else 0

def auxDef_6095 (t : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => t.toNNReal * om i μ

def auxDef_8061 (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then om i μ + 1 else 0

def aux_sym_5446 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then aux_sym_6180 t lam e om n i μ else 0

def aux_sym_7793 (t : ℝ) : ℝ → ℝ≥0 := fun μ => (min μ t).toNNReal

def nnrealDef_3 : ℝ → ℝ≥0 := fun μ => μ.toNNReal

def nnrealDef_49 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := aux_sym_9833.auxDef_4841 (auxDef_8876 t lam) e om

def nnrealDef_77 (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := aux_sym_9833.auxDef_2225 e om

def aux_sym_2121 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => pS t lam e om n i μ - aux_sym_6561 t lam e om n i μ

def nnrealDef_141 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => lam.toNNReal * (aux_sym_2121 t lam e om n i μ + nnrealDef_49 t lam e om i μ - nnrealDef_77 e om i μ)

def aux_sym_8378 (p : ℕ) [Fact p.Prime] (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  aux_decl_156 p n (fun i μ => a i μ + c i μ) (aux_sym_6561 t lam e om n) +
    ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c i)) (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n i))

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
private lemma aux_lem_26656 (hw : auxDef_5356) : aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p nnrealDef_3 μ : ℝ)) := aux_lem_11571 hw

omit [Fact p.Prime] in
private lemma aux_lem_31819 (t : ℝ) : aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (aux_sym_7793 t) μ : ℝ)) := (aux_sym_7922.aux_sym_7793 t).aux_sym_2756

private lemma aux_eq_lem_11368 (h : NnrealStruct4 t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) : (aux_sym_7793 t μ : ℝ) = min μ t :=
  Real.coe_toNNReal _ (le_min hμ.le h.aux_sym_2130.le)

private lemma aux_eq_lem_3580 {μ : ℝ} (hμ : 0 < μ) : (nnrealDef_3 μ : ℝ) = μ := Real.coe_toNNReal _ hμ.le

private lemma aux_eq_lem_2296 (h : NnrealStruct4 t lam e S k i₀ n om) {i : ℕ} (hi : i < n) (μ : ℝ) :
    (nnrealDef_11 t om n i μ : ℝ) = t * (AuxNs6633.aux_decl_232 om μ i + 1) := by
  simp only [nnrealDef_11, hi, ite_true, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ h.aux_sym_2130.le]
  rfl

private lemma aux_eq_lem_6895 (h : NnrealStruct4 t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (auxDef_6095 t om i μ : ℝ) = t * AuxNs6633.aux_decl_232 om μ i := by
  simp only [auxDef_6095, NNReal.coe_mul, Real.coe_toNNReal _ h.aux_sym_2130.le]
  rfl

private lemma aux_eq_lem_5327 {i : ℕ} (hi : i < n) (μ : ℝ) :
    (auxDef_8061 om n i μ : ℝ) = AuxNs6633.aux_decl_232 om μ i + 1 := by
  simp only [auxDef_8061, hi, ite_true, NNReal.coe_add, NNReal.coe_one]
  rfl

private lemma aux_lem_18125 (h : NnrealStruct4 t lam e S k i₀ n om) {i : ℕ} (hi : i < n) {μ : ℝ} (hμ : 0 < μ) :
    (aux_sym_5446 t lam e om n i μ : ℝ) =
      AuxNs4213.a' e (AuxNs6633.aux_decl_274 t μ) (AuxNs6633.aux_sym_4184 lam μ) (AuxNs6633.aux_decl_232 om μ) n i := by
  simp only [aux_sym_5446, hi, ite_true]
  exact (AuxNs6633.aux_le_lem_7806 h hμ i).2.2.2 hi.le

private lemma aux_eq_lem_9405 (i : ℕ) (μ : ℝ) :
    (nnrealDef_49 t lam e om i μ : ℝ) = AuxNs4213.aux_sym_768 e (AuxNs6633.aux_decl_274 t μ) (AuxNs6633.aux_sym_4184 lam μ) (AuxNs6633.aux_decl_232 om μ) i :=
  (AuxNs6633.eq_of_nnreal_lem_166 t lam e om i μ).1

private lemma aux_eq_lem_12708 (i : ℕ) (μ : ℝ) : (nnrealDef_77 e om i μ : ℝ) = AuxNs4213.aux_sym_4699 e (AuxNs6633.aux_decl_232 om μ) i :=
  (AuxNs6633.eq_of_nnreal_lem_166 1 1 e om i μ).2

private lemma aux_le_lem_8783 (h : NnrealStruct4 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    nnrealDef_77 e om i μ ≤ nnrealDef_49 t lam e om i μ := by
  rw [← NNReal.coe_le_coe, aux_eq_lem_9405, aux_eq_lem_12708]
  exact (AuxNs4213.aux_le_lem_2357 (AuxNs6633.aux_lem_7883 h hμ) i).1

private lemma nnreal_lem_37 (h : NnrealStruct4 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ((nnrealDef_49 t lam e om i μ - nnrealDef_77 e om i μ : ℝ≥0) : ℝ) =
      AuxNs4213.aux_sym_768 e (AuxNs6633.aux_decl_274 t μ) (AuxNs6633.aux_sym_4184 lam μ) (AuxNs6633.aux_decl_232 om μ) i - AuxNs4213.aux_sym_4699 e (AuxNs6633.aux_decl_232 om μ) i := by
  rw [NNReal.coe_sub (aux_le_lem_8783 h i hμ), aux_eq_lem_9405, aux_eq_lem_12708]

private lemma aux_eq_lem_366 (h : NnrealStruct4 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (aux_sym_2121 t lam e om n i μ : ℝ) = AuxNs4213.aux_sym_358 e (AuxNs6633.aux_decl_274 t μ) (AuxNs6633.aux_sym_4184 lam μ) (AuxNs6633.aux_decl_232 om μ) i := by
  obtain ⟨hp, hq, -⟩ := AuxNs6633.aux_le_lem_7806 h hμ i
  have hle := (AuxNs4213.aux_le_lem_4025 (AuxNs6633.aux_lem_7883 h hμ) i).2.1
  unfold aux_sym_2121
  rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe, hp, hq]; exact hle), hp, hq]
  unfold AuxNs4213.p
  ring

private lemma aux_eq_lem_5536 (h : NnrealStruct4 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (nnrealDef_141 t lam e om n i μ : ℝ) = lam * (AuxNs4213.aux_sym_358 e (AuxNs6633.aux_decl_274 t μ) (AuxNs6633.aux_sym_4184 lam μ) (AuxNs6633.aux_decl_232 om μ) i +
      AuxNs4213.aux_sym_768 e (AuxNs6633.aux_decl_274 t μ) (AuxNs6633.aux_sym_4184 lam μ) (AuxNs6633.aux_decl_232 om μ) i - AuxNs4213.aux_sym_4699 e (AuxNs6633.aux_decl_232 om μ) i) := by
  unfold nnrealDef_141
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (aux_sym_9855 h).le,
    NNReal.coe_sub ((aux_le_lem_8783 h i hμ).trans le_add_self), NNReal.coe_add, aux_eq_lem_366 h i hμ, aux_eq_lem_9405, aux_eq_lem_12708]

theorem aux_lem_3743 (h : NnrealStruct4 t lam e S k i₀ n om) :
    AuxNs5949 n (nnrealDef_11 t om n) ∧ AuxNs5949 n (auxDef_6095 t om) ∧ AuxNs5949 n (auxDef_8061 om n) ∧ AuxNs5949 n (aux_sym_5446 t lam e om n) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := h.aux_sym_3831
  have aux_sym_7472 := aux_le_lem_5711 h
  obtain ⟨-, -, -, ⟨h_step_5902, ⟨aux_sym_4949, hBA⟩, hAa, -⟩⟩ := AuxNs6633.aux_lem_14819 h
  refine ⟨⟨fun m => ?_, ⟨t.toNNReal * (B + 1), fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨t.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨B + 1, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨aux_sym_4949, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩⟩
  · have := hm m; unfold nnrealDef_11; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [nnrealDef_11]; split_ifs <;> first | exact bot_le | (have := hB m μ; gcongr)
  · simp only [nnrealDef_11]; split_ifs <;> first | omega | exact bot_le | (have := ha m μ; gcongr)
  · funext μ; simp only [nnrealDef_11, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have := hm m; unfold auxDef_6095; fun_prop
  · have := hB m μ; dsimp only [auxDef_6095]; gcongr
  · have := ha m μ; dsimp only [auxDef_6095]; gcongr
  · funext μ; simp [auxDef_6095, hz m (aux_sym_7472.trans hnm)]
  · have := hm m; unfold auxDef_8061; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [auxDef_8061]; split_ifs <;> first | exact bot_le | (have := hB m μ; gcongr)
  · simp only [auxDef_8061]; split_ifs <;> first | omega | exact bot_le | (have := ha m μ; gcongr)
  · funext μ; simp only [auxDef_8061, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have := h_step_5902 m; unfold aux_sym_5446; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [aux_sym_5446]; split_ifs <;> first | exact bot_le | exact hBA m μ
  · simp only [aux_sym_5446]; split_ifs <;> first | omega | exact bot_le | exact hAa m μ
  · funext μ; simp only [aux_sym_5446, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)

theorem aux_decl_171 (hw : auxDef_5356) (h : NnrealStruct4 t lam e S k i₀ n om) :
    (k : ℝ) * (aux_decl_156 p n (fun i μ => nnrealDef_11 t om n i μ + auxDef_6095 t om i μ) (nnrealDef_77 e om) +
        ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (fun μ => auxDef_6095 t om i μ + aux_sym_7793 t μ))
          (aux_sym_9833.aux_sym_23 p (fun μ => nnrealDef_49 t lam e om i μ - nnrealDef_77 e om i μ))) -
      ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (fun μ => nnrealDef_49 t lam e om i μ - nnrealDef_77 e om i μ)) (aux_sym_9833.aux_sym_23 p nnrealDef_3) -
      lam * AuxNs4213.aux_sym_5344 e * (aux_sym_127 p n (nnrealDef_49 t lam e om) + aux_sym_127 p n (nnrealDef_77 e om)) =
    lam * (aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) + aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om)) := by
  obtain ⟨hA, hC, -, -⟩ := aux_lem_3743 h
  obtain ⟨hbx, hby⟩ : AuxNs5949 n (nnrealDef_49 t lam e om) ∧ AuxNs5949 n (nnrealDef_77 e om) := AuxNs6633.aux_lem_1513 h
  have aux_sym_9841 := fun i => (aux_sym_7922.aux_sym_3831 hbx i).aux_sym_2756 (p := p)
  have h_step_16708 := fun i => (aux_sym_7922.aux_sym_3831 hby i).aux_sym_2756 (p := p)
  have h_step_19442 := fun i => ((aux_sym_7922.aux_sym_3831 hA i).add (aux_sym_7922.aux_sym_3831 hC i)).aux_sym_2756 (p := p)
  have h_step_22892 : ∀ i, aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (fun μ => auxDef_6095 t om i μ + aux_sym_7793 t μ) μ : ℝ)) :=
    fun i => ((aux_sym_7922.aux_sym_3831 hC i).add (aux_sym_7922.aux_sym_7793 t)).aux_sym_2756
  have aux_sym_5718 := fun i => ((aux_sym_7922.aux_sym_3831 hbx i).aux_sym_60 (aux_sym_7922.aux_sym_3831 hby i)).aux_sym_2756 (p := p)
  unfold aux_decl_156
  rw [integral_finset_mem_of_nnreal_lem h_step_19442 h_step_16708, integral_finset_mem_of_nnreal_lem h_step_22892 aux_sym_5718, integral_finset_mem_of_nnreal_lem aux_sym_5718 (fun _ => aux_lem_26656 hw), aux_sym_10508 aux_sym_9841, aux_sym_10508 h_step_16708,
    integral_finset_mem_of_nnreal_lem aux_sym_9841 aux_sym_9841, integral_finset_mem_of_nnreal_lem h_step_16708 h_step_16708, aux_lem_32405 (finset_sum_mem_of_nnreal_lem_2 h_step_19442 h_step_16708) (finset_sum_mem_of_nnreal_lem_2 h_step_22892 aux_sym_5718), aux_lem_509 p (k : ℝ),
    aux_lem_32405 (finset_sum_mem_of_nnreal_lem_3 aux_sym_9841) (finset_sum_mem_of_nnreal_lem_3 h_step_16708), aux_lem_509 p (lam * AuxNs4213.aux_sym_5344 e),
    aux_lem_5364 (((finset_sum_mem_of_nnreal_lem_2 h_step_19442 h_step_16708).add (finset_sum_mem_of_nnreal_lem_2 h_step_22892 aux_sym_5718)).aux_lem_188 _) (finset_sum_mem_of_nnreal_lem_2 aux_sym_5718 (fun _ => aux_lem_26656 hw)),
    aux_lem_5364 ((((finset_sum_mem_of_nnreal_lem_2 h_step_19442 h_step_16708).add (finset_sum_mem_of_nnreal_lem_2 h_step_22892 aux_sym_5718)).aux_lem_188 _).aux_sym_60 (finset_sum_mem_of_nnreal_lem_2 aux_sym_5718 (fun _ => aux_lem_26656 hw)))
      (((finset_sum_mem_of_nnreal_lem_3 aux_sym_9841).add (finset_sum_mem_of_nnreal_lem_3 h_step_16708)).aux_lem_188 _),
    aux_lem_32405 (finset_sum_mem_of_nnreal_lem_2 aux_sym_9841 aux_sym_9841) (finset_sum_mem_of_nnreal_lem_2 h_step_16708 h_step_16708), aux_lem_509 p lam]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
  · have h0 := aux_lt_lem_862 hw hμ
    have hs := AuxNs4213.finset_sum_mem_lem_83 (AuxNs6633.aux_lem_7883 h h0)
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hs
    simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← mul_zero lam, ← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [NNReal.coe_add]
    rw [nnreal_lem_37 h i h0, aux_eq_lem_2296 h hi', aux_eq_lem_6895 h, aux_eq_lem_11368 h h0, aux_eq_lem_3580 h0, aux_eq_lem_9405, aux_eq_lem_12708]
    have aux_sym_2099 := aux_eq_lem_6488 h h0
    have hph := aux_eq_lem_16625 h h0
    have hl := h.aux_sym_2466
    generalize AuxNs4213.aux_sym_768 e (AuxNs6633.aux_decl_274 t μ) (AuxNs6633.aux_sym_4184 lam μ) (AuxNs6633.aux_decl_232 om μ) i = X
    generalize AuxNs4213.aux_sym_4699 e (AuxNs6633.aux_decl_232 om μ) i = Y
    generalize AuxNs6633.aux_decl_274 t μ = A at aux_sym_2099 ⊢
    generalize AuxNs6633.aux_sym_4184 lam μ = F at hph ⊢
    generalize AuxNs6633.aux_decl_232 om μ i = W
    generalize min μ t = m at aux_sym_2099 ⊢
    linear_combination (-((2 * W + 1) * Y + W * (X - Y) + A * (X - Y))) * hl - ((k : ℝ) * (X - Y)) * aux_sym_2099 +
      (X - Y) * hph
  · simp [aux_sym_9833.aux_sym_23, hμ]

theorem aux_sym_7026 (hw : auxDef_5356) (h : NnrealStruct4 t lam e S k i₀ n om) :
    aux_sym_8378 p t lam e om n (aux_sym_5446 t lam e om n) (auxDef_222 t lam e om n) - aux_sym_8378 p t lam e om n (auxDef_8061 om n) om =
      aux_decl_156 p n (pS t lam e om n) (pS t lam e om n) + aux_decl_156 p n (aux_sym_6561 t lam e om n) (aux_sym_6561 t lam e om n) ∧
    aux_decl_156 p n (pS t lam e om n) (pS t lam e om n) = aux_sym_6029 p n (auxDef_222 t lam e om n) om ∧
    aux_decl_156 p n (aux_sym_6561 t lam e om n) (aux_sym_6561 t lam e om n) = aux_sym_6029 p n (aux_sym_5446 t lam e om n) (auxDef_8061 om n) := by
  obtain ⟨hp, hq, -, -⟩ := AuxNs6633.aux_lem_19954 h
  obtain ⟨-, -, hc, -⟩ := AuxNs6633.aux_lem_14819 h
  obtain ⟨-, -, hO, hA⟩ := aux_lem_3743 h
  have hT : ∀ i, aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n i) μ : ℝ)) := fun i =>
    (aux_sym_7922.aux_sym_60 (aux_sym_7922.aux_sym_3831 hp i) (aux_sym_7922.aux_sym_3831 hq i)).aux_sym_2756
  have aux_sym_9583 := fun i => (aux_sym_7922.aux_sym_3831 hp i).aux_sym_2756 (p := p)
  have bQ := fun i => (aux_sym_7922.aux_sym_3831 hq i).aux_sym_2756 (p := p)
  have aux_sym_10347 := fun i => (aux_sym_7922.aux_sym_3831 hc i).aux_sym_2756 (p := p)
  have aux_sym_2422 := fun i => (aux_sym_7922.aux_sym_3831 h.aux_sym_3831 i).aux_sym_2756 (p := p)
  have aux_sym_5053 := fun i => (aux_sym_7922.aux_sym_3831 hA i).aux_sym_2756 (p := p)
  have aux_sym_7225 := fun i => (aux_sym_7922.aux_sym_3831 hO i).aux_sym_2756 (p := p)
  have h_step_19442 := fun i => ((aux_sym_7922.aux_sym_3831 hA i).add (aux_sym_7922.aux_sym_3831 hc i)).aux_sym_2756 (p := p)
  have h_step_50701 := fun i => ((aux_sym_7922.aux_sym_3831 hO i).add (aux_sym_7922.aux_sym_3831 h.aux_sym_3831 i)).aux_sym_2756 (p := p)
  refine ⟨?_, ?_, ?_⟩
  · unfold aux_sym_8378 aux_decl_156
    rw [integral_finset_mem_of_nnreal_lem h_step_19442 bQ, integral_finset_mem_of_nnreal_lem aux_sym_10347 hT, integral_finset_mem_of_nnreal_lem h_step_50701 bQ, integral_finset_mem_of_nnreal_lem aux_sym_2422 hT, integral_finset_mem_of_nnreal_lem aux_sym_9583 aux_sym_9583, integral_finset_mem_of_nnreal_lem bQ bQ,
      aux_lem_32405 (finset_sum_mem_of_nnreal_lem_2 h_step_19442 bQ) (finset_sum_mem_of_nnreal_lem_2 aux_sym_10347 hT), aux_lem_32405 (finset_sum_mem_of_nnreal_lem_2 h_step_50701 bQ) (finset_sum_mem_of_nnreal_lem_2 aux_sym_2422 hT), aux_lem_32405 (finset_sum_mem_of_nnreal_lem_2 aux_sym_9583 aux_sym_9583) (finset_sum_mem_of_nnreal_lem_2 bQ bQ),
      aux_lem_5364 ((finset_sum_mem_of_nnreal_lem_2 h_step_19442 bQ).add (finset_sum_mem_of_nnreal_lem_2 aux_sym_10347 hT)) ((finset_sum_mem_of_nnreal_lem_2 h_step_50701 bQ).add (finset_sum_mem_of_nnreal_lem_2 aux_sym_2422 hT))]
    refine integral_congr_ae (ae_of_all _ fun μ => ?_)
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
    · have h0 := aux_lt_lem_862 hw hμ
      obtain ⟨hp', hq', hx, -⟩ := AuxNs6633.aux_le_lem_7806 h h0 i
      obtain ⟨-, -, -, -, hc'⟩ := hx hi'
      simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, NNReal.coe_add]
      rw [aux_lem_18125 h hi' h0, hc', hq', hp', aux_eq_lem_366 h i h0, aux_eq_lem_5327 hi']
      unfold AuxNs4213.a' AuxNs4213.c' AuxNs4213.p; rw [show AuxNs6633.aux_decl_232 om μ i = (om i μ : ℝ) from rfl]; ring
    · simp [aux_sym_9833.aux_sym_23, hμ]
  · unfold aux_decl_156
    rw [integral_finset_mem_of_nnreal_lem aux_sym_9583 aux_sym_9583, integral_finset_eq_of_nnreal_lem aux_sym_10347 aux_sym_2422]
    refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
    · have h0 := aux_lt_lem_862 hw hμ
      obtain ⟨hp', -, hx, -⟩ := AuxNs6633.aux_le_lem_7806 h h0 i
      obtain ⟨-, -, -, -, hc'⟩ := hx hi'
      simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
      rw [hc', hp']
      unfold AuxNs4213.c'; rw [show AuxNs6633.aux_decl_232 om μ i = (om i μ : ℝ) from rfl]; ring
    · simp [aux_sym_9833.aux_sym_23, hμ]
  · unfold aux_decl_156
    rw [integral_finset_mem_of_nnreal_lem bQ bQ, integral_finset_eq_of_nnreal_lem aux_sym_5053 aux_sym_7225]
    refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
    · have h0 := aux_lt_lem_862 hw hμ
      obtain ⟨-, hq', -, -⟩ := AuxNs6633.aux_le_lem_7806 h h0 i
      simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
      rw [aux_lem_18125 h hi' h0, hq', aux_eq_lem_5327 hi']
      unfold AuxNs4213.a'; ring
    · simp [aux_sym_9833.aux_sym_23, hμ]

theorem finset_sum_mem_lem_27 (hw : auxDef_5356) (h : NnrealStruct4 t lam e S k i₀ n om) :
    ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_7793 t)) (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n i)) =
      ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n i)) (aux_sym_9833.aux_sym_23 p nnrealDef_3) := by
  obtain ⟨hp, hq, -, -⟩ := AuxNs6633.aux_lem_19954 h
  have hT : ∀ i, aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n i) μ : ℝ)) := fun i =>
    (aux_sym_7922.aux_sym_60 (aux_sym_7922.aux_sym_3831 hp i) (aux_sym_7922.aux_sym_3831 hq i)).aux_sym_2756
  rw [integral_finset_mem_of_nnreal_lem (fun _ => aux_lem_31819 t) hT, integral_finset_mem_of_nnreal_lem hT (fun _ => aux_lem_26656 hw)]
  refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i _ => ?_)
  by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
  · have h0 := aux_lt_lem_862 hw hμ
    simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
    rw [aux_eq_lem_11368 h h0, aux_eq_lem_3580 h0, mul_comm]
    rcases (NNReal.coe_nonneg (aux_sym_2121 t lam e om n i μ)).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul, zero_mul]
    · have h2 := AuxNs4213.aux_le_lem_2934 (AuxNs6633.aux_lem_7883 h h0) i
      rw [aux_eq_lem_366 h i h0] at h1
      have h3 := aux_eq_lem_6488 h h0
      have ht := h.aux_sym_2130
      have h4 : min μ t < t := by rw [← h3]; nlinarith
      rw [min_eq_left ((min_lt_iff.1 h4).resolve_right (lt_irrefl t)).le]
  · simp [aux_sym_9833.aux_sym_23, hμ]

theorem finset_sum_mem_lem_66 (hw : auxDef_5356) (h : NnrealStruct4 t lam e S k i₀ n om) :
    (k : ℝ) * t * (aux_decl_156 p n (fun i μ => nnrealDef_223 t lam e om n i μ + nnrealDef_66 t lam e om n i μ) (aux_sym_6561 t lam e om n) +
        ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (nnrealDef_223 t lam e om n i)) (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n i))) -
      ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n i)) (aux_sym_9833.aux_sym_23 p nnrealDef_3) =
    lam * (aux_decl_156 p n (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ) (pS t lam e om n) +
      aux_decl_156 p n (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ) (aux_sym_6561 t lam e om n)) := by
  obtain ⟨hp, hq, hx, hy⟩ := AuxNs6633.aux_lem_19954 h
  obtain ⟨hbx, hby⟩ : AuxNs5949 n (nnrealDef_49 t lam e om) ∧ AuxNs5949 n (nnrealDef_77 e om) := AuxNs6633.aux_lem_1513 h
  have hT : ∀ i, aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n i) μ : ℝ)) := fun i =>
    (aux_sym_7922.aux_sym_60 (aux_sym_7922.aux_sym_3831 hp i) (aux_sym_7922.aux_sym_3831 hq i)).aux_sym_2756
  have aux_sym_9583 := fun i => (aux_sym_7922.aux_sym_3831 hp i).aux_sym_2756 (p := p)
  have bQ := fun i => (aux_sym_7922.aux_sym_3831 hq i).aux_sym_2756 (p := p)
  have aux_sym_768 := fun i => (aux_sym_7922.aux_sym_3831 hx i).aux_sym_2756 (p := p)
  have h_step_8707 := fun i => ((aux_sym_7922.aux_sym_3831 hx i).add (aux_sym_7922.aux_sym_3831 hy i)).aux_sym_2756 (p := p)
  have h_step_22842 := fun i => ((aux_sym_7922.aux_sym_3831 hp i).add (aux_sym_7922.aux_sym_3831 hbx i)).aux_sym_2756 (p := p)
  have h_step_47307 := fun i => ((aux_sym_7922.aux_sym_3831 hq i).add (aux_sym_7922.aux_sym_3831 hby i)).aux_sym_2756 (p := p)
  unfold aux_decl_156
  rw [integral_finset_mem_of_nnreal_lem h_step_8707 bQ, integral_finset_mem_of_nnreal_lem aux_sym_768 hT, integral_finset_mem_of_nnreal_lem hT (fun _ => aux_lem_26656 hw), integral_finset_mem_of_nnreal_lem h_step_22842 aux_sym_9583, integral_finset_mem_of_nnreal_lem h_step_47307 bQ,
    aux_lem_32405 (finset_sum_mem_of_nnreal_lem_2 h_step_8707 bQ) (finset_sum_mem_of_nnreal_lem_2 aux_sym_768 hT), aux_lem_32405 (finset_sum_mem_of_nnreal_lem_2 h_step_22842 aux_sym_9583) (finset_sum_mem_of_nnreal_lem_2 h_step_47307 bQ), aux_lem_509 p ((k : ℝ) * t), aux_lem_509 p lam,
    aux_lem_5364 (((finset_sum_mem_of_nnreal_lem_2 h_step_8707 bQ).add (finset_sum_mem_of_nnreal_lem_2 aux_sym_768 hT)).aux_lem_188 _) (finset_sum_mem_of_nnreal_lem_2 hT (fun _ => aux_lem_26656 hw))]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
  · have h0 := aux_lt_lem_862 hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := AuxNs6633.aux_le_lem_7806 h h0 i
    obtain ⟨h_step_51427, h_step_20570, -, -, -⟩ := hxy hi'
    simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, NNReal.coe_add]
    have hτ := NNReal.coe_nonneg (aux_sym_2121 t lam e om n i μ)
    rw [h_step_51427, h_step_20570, hq', hp', aux_eq_lem_366 h i h0, aux_eq_lem_3580 h0, aux_eq_lem_9405, aux_eq_lem_12708]
    rw [aux_eq_lem_366 h i h0] at hτ
    have hk : AuxNs4213.aux_sym_358 e (AuxNs6633.aux_decl_274 t μ) (AuxNs6633.aux_sym_4184 lam μ) (AuxNs6633.aux_decl_232 om μ) i *
        AuxNs4213.aux_sym_10288 e (AuxNs6633.aux_decl_274 t μ) (AuxNs6633.aux_sym_4184 lam μ) (AuxNs6633.aux_decl_232 om μ) i =
        AuxNs4213.aux_sym_358 e (AuxNs6633.aux_decl_274 t μ) (AuxNs6633.aux_sym_4184 lam μ) (AuxNs6633.aux_decl_232 om μ) i * AuxNs6633.aux_sym_4184 lam μ := by
      rcases hτ.eq_or_lt with h1 | h1
      · rw [← h1, zero_mul, zero_mul]
      · rw [(AuxNs4213.aux_le_lem_414 (AuxNs6633.aux_lem_7883 h h0) i hi' h1).1]
    have hph := aux_eq_lem_16625 h h0
    have hl := h.aux_sym_2466
    unfold AuxNs4213.aux_sym_3582 AuxNs4213.aux_sym_9477 AuxNs4213.p
    generalize AuxNs4213.aux_sym_358 e (AuxNs6633.aux_decl_274 t μ) (AuxNs6633.aux_sym_4184 lam μ) (AuxNs6633.aux_decl_232 om μ) i = T at hk ⊢
    generalize AuxNs4213.aux_sym_10288 e (AuxNs6633.aux_decl_274 t μ) (AuxNs6633.aux_sym_4184 lam μ) (AuxNs6633.aux_decl_232 om μ) i = K at hk ⊢
    generalize AuxNs6633.aux_sym_4184 lam μ = F at hk hph ⊢
    generalize AuxNs4213.q e (AuxNs6633.aux_decl_274 t μ) F (AuxNs6633.aux_decl_232 om μ) n i = Q
    generalize AuxNs4213.aux_sym_768 e (AuxNs6633.aux_decl_274 t μ) F (AuxNs6633.aux_decl_232 om μ) i = X
    generalize AuxNs4213.aux_sym_4699 e (AuxNs6633.aux_decl_232 om μ) i = Y
    linear_combination ((k : ℝ) * t) * hk - (T * F + ((Q + T + X) * (Q + T) + (Q + Y) * Q)) * hl + T * hph
  · simp [aux_sym_9833.aux_sym_23, hμ]

theorem aux_lem_503 (hw : auxDef_5356) (h : NnrealStruct4 t lam e S k i₀ n om) :
    aux_decl_156 p n (fun i μ => lam.toNNReal * (nnrealDef_223 t lam e om n i μ + nnrealDef_66 t lam e om n i μ))
        (fun i μ => lam.toNNReal * (nnrealDef_223 t lam e om n i μ + nnrealDef_66 t lam e om n i μ)) / 2 +
      aux_decl_156 p n (nnrealDef_141 t lam e om n) (nnrealDef_141 t lam e om n) / 2 =
    lam ^ 2 * (aux_decl_156 p n (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ)
        (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ) +
      aux_decl_156 p n (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ) (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ)) := by
  obtain ⟨hp, hq, hx, hy⟩ := AuxNs6633.aux_lem_19954 h
  obtain ⟨hbx, hby⟩ : AuxNs5949 n (nnrealDef_49 t lam e om) ∧ AuxNs5949 n (nnrealDef_77 e om) := AuxNs6633.aux_lem_1513 h
  have bG : ∀ i, aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (nnrealDef_141 t lam e om n i) μ : ℝ)) := fun i =>
    (((aux_sym_7922.aux_sym_60 (aux_sym_7922.aux_sym_3831 hp i) (aux_sym_7922.aux_sym_3831 hq i)).add (aux_sym_7922.aux_sym_3831 hbx i)).aux_sym_60 (aux_sym_7922.aux_sym_3831 hby i)).aux_lem_188 _ |>.aux_sym_2756
  have bL : ∀ i, aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p
      (fun μ => lam.toNNReal * (nnrealDef_223 t lam e om n i μ + nnrealDef_66 t lam e om n i μ)) μ : ℝ)) :=
    fun i => (((aux_sym_7922.aux_sym_3831 hx i).add (aux_sym_7922.aux_sym_3831 hy i)).aux_lem_188 _).aux_sym_2756
  have h_step_22842 := fun i => ((aux_sym_7922.aux_sym_3831 hp i).add (aux_sym_7922.aux_sym_3831 hbx i)).aux_sym_2756 (p := p)
  have h_step_47307 := fun i => ((aux_sym_7922.aux_sym_3831 hq i).add (aux_sym_7922.aux_sym_3831 hby i)).aux_sym_2756 (p := p)
  unfold aux_decl_156
  rw [integral_finset_mem_of_nnreal_lem bL bL, integral_finset_mem_of_nnreal_lem bG bG, integral_finset_mem_of_nnreal_lem h_step_22842 h_step_22842, integral_finset_mem_of_nnreal_lem h_step_47307 h_step_47307, div_eq_inv_mul, div_eq_inv_mul,
    aux_lem_509 p (2 : ℝ)⁻¹, aux_lem_509 p (2 : ℝ)⁻¹,
    aux_lem_32405 ((finset_sum_mem_of_nnreal_lem_2 bL bL).aux_lem_188 _) ((finset_sum_mem_of_nnreal_lem_2 bG bG).aux_lem_188 _), aux_lem_32405 (finset_sum_mem_of_nnreal_lem_2 h_step_22842 h_step_22842) (finset_sum_mem_of_nnreal_lem_2 h_step_47307 h_step_47307),
    aux_lem_509 p (lam ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
  · have h0 := aux_lt_lem_862 hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := AuxNs6633.aux_le_lem_7806 h h0 i
    obtain ⟨h_step_51427, h_step_20570, -, -, -⟩ := hxy hi'
    simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, NNReal.coe_add, NNReal.coe_mul]
    rw [aux_eq_lem_5536 h i h0, h_step_51427, h_step_20570, hq', hp', aux_eq_lem_9405, aux_eq_lem_12708, Real.coe_toNNReal _ (aux_sym_9855 h).le]
    unfold AuxNs4213.aux_sym_3582 AuxNs4213.aux_sym_9477 AuxNs4213.p; ring
  · simp [aux_sym_9833.aux_sym_23, hμ]

end aux_sym_9833.AuxNs1532
