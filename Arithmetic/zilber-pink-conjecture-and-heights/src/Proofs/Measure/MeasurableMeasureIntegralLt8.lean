module
public import Proofs.Measure.MeasurableMeasureNnreal8
public import Proofs.Measure.MeasureZmodPrime172
public import Proofs.Measure.MeasurableMeasureIntegrable171

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.MeasurableMeasureNs33
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 AuxNs6633 Cone AuxNs1532

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
theorem aux_lt_lem_862 (hw : auxDef_5356) {μ : ℝ} (hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p) : 0 < μ := by
  rw [hw.1 p] at hμ
  exact one_pos.trans hμ.1

omit [Fact p.Prime] in
theorem aux_lt_lem_833 (hw : auxDef_5356) {μ : ℝ} (hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p) : μ < p := by
  rw [hw.1 p] at hμ
  exact hμ.2


def aux_sym_7922 (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B

omit [Fact p.Prime] in
theorem aux_sym_7922.aux_sym_2756 {γ : ℝ → ℝ≥0} (h : aux_sym_7922 γ) : aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p γ μ : ℝ)) :=
  of_measurable_nnreal_lem_17 h.1 fun μ _ => h.2.choose_spec μ

theorem aux_sym_7922.add {f g : ℝ → ℝ≥0} (hf : aux_sym_7922 f) (hg : aux_sym_7922 g) : aux_sym_7922 (fun μ => f μ + g μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  obtain ⟨hg, C, hC⟩ := hg
  exact ⟨hf.add hg, B + C, fun μ => add_le_add (hB μ) (hC μ)⟩

theorem aux_sym_7922.aux_sym_60 {f g : ℝ → ℝ≥0} (hf : aux_sym_7922 f) (hg : aux_sym_7922 g) : aux_sym_7922 (fun μ => f μ - g μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  exact ⟨hf.sub hg.1, B, fun μ => tsub_le_self.trans (hB μ)⟩

theorem aux_sym_7922.aux_lem_188 {f : ℝ → ℝ≥0} (hf : aux_sym_7922 f) (c : ℝ≥0) : aux_sym_7922 (fun μ => c * f μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  exact ⟨measurable_const.mul hf, c * B, fun μ => by have := hB μ; dsimp only; gcongr⟩

theorem aux_sym_7922.aux_sym_3831 {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : AuxNs5949 m a) (i : ℕ) : aux_sym_7922 (a i) :=
  ⟨h.1 i, h.2.1.choose, fun μ => h.2.1.choose_spec i μ⟩

theorem aux_sym_7922.aux_sym_7793 (t : ℝ) : aux_sym_7922 (fun μ => (min μ t).toNNReal) :=
  ⟨(measurable_id.min measurable_const).real_toNNReal, t.toNNReal, fun _ =>
    Real.toNNReal_le_toNNReal (min_le_right _ _)⟩

omit [Fact p.Prime] in
theorem aux_lem_11571 (hw : auxDef_5356) : aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (fun μ => μ.toNNReal) μ : ℝ)) :=
  of_measurable_nnreal_lem_17 measurable_id.real_toNNReal (B := (p : ℝ).toNNReal) fun _ hμ =>
    Real.toNNReal_le_toNNReal (aux_lt_lem_833 hw hμ).le

theorem integral_finset_mem_of_nnreal_lem {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (f i) μ : ℝ)))
    (hg : ∀ i, aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (g i) μ : ℝ))) :
    ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f i)) (aux_sym_9833.aux_sym_23 p (g i)) =
      ∫ μ, ∑ i ∈ Finset.range n, (aux_sym_9833.aux_sym_23 p (f i) μ : ℝ) * aux_sym_9833.aux_sym_23 p (g i) μ ∂aux_sym_4249.aux_sym_1256.measureEnnrealDef p :=
  integral_sum_eq_of_prime_lem _ fun i _ => (hf i).mul (hg i)

theorem aux_sym_10508 {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (f i) μ : ℝ))) :
    aux_sym_127 p n f = ∫ μ, ∑ i ∈ Finset.range n, (aux_sym_9833.aux_sym_23 p (f i) μ : ℝ) ∂aux_sym_4249.aux_sym_1256.measureEnnrealDef p :=
  integral_sum_eq_of_prime_lem _ fun i _ => hf i

theorem integral_finset_eq_of_nnreal_lem {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (f i) μ : ℝ)))
    (hg : ∀ i, aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (g i) μ : ℝ))) :
    aux_sym_6029 p n f g = ∫ μ, ∑ i ∈ Finset.range n, ((aux_sym_9833.aux_sym_23 p (f i) μ : ℝ) - aux_sym_9833.aux_sym_23 p (g i) μ) ^ 2
      ∂aux_sym_4249.aux_sym_1256.measureEnnrealDef p :=
  integral_sum_eq_of_prime_lem _ fun i _ => by have := (hf i).aux_sym_60 (hg i); simpa only [sq] using this.mul this

theorem aux_le_lem_5711 (h : NnrealStruct4 t lam e S k i₀ n om) : i₀ ≤ n := by
  have h1 := h.fld_2754
  have h2 : 0 < 1 / (2 * e) := by have := h.aux_sym_1729; positivity
  exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)


theorem aux_sym_9855 (h : NnrealStruct4 t lam e S k i₀ n om) : 0 < lam := by
  have ht := h.aux_sym_2130
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  rw [h.aux_sym_2466]
  positivity

theorem aux_eq_lem_6488 (h : NnrealStruct4 t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    t * AuxNs6633.aux_decl_274 t μ = min μ t := by
  have ht := h.aux_sym_2130
  unfold AuxNs6633.aux_decl_274 auxDef_6450
  rw [max_eq_left hμ.le]
  rcases le_total μ t with hle | hle
  · rw [min_eq_right ((div_le_one ht).2 hle), min_eq_left hle, mul_div_cancel₀ _ ht.ne']
  · rw [min_eq_left ((one_le_div ht).2 hle), min_eq_right hle, mul_one]

theorem aux_eq_lem_16625 (h : NnrealStruct4 t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    lam * AuxNs6633.aux_sym_4184 lam μ = μ := by
  unfold AuxNs6633.aux_sym_4184 auxDef_5522
  rw [max_eq_left hμ.le, mul_div_cancel₀ _ (aux_sym_9855 h).ne']


omit [Fact p.Prime] in
theorem finset_sum_mem_of_nnreal_lem_2 {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (f i) μ : ℝ)))
    (hg : ∀ i, aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (g i) μ : ℝ))) :
    aux_sym_10922 (fun μ => ∑ i ∈ Finset.range n, (aux_sym_9833.aux_sym_23 p (f i) μ : ℝ) * aux_sym_9833.aux_sym_23 p (g i) μ) :=
  aux_sym_10922.aux_sym_39 _ fun i _ => (hf i).mul (hg i)

omit [Fact p.Prime] in
theorem finset_sum_mem_of_nnreal_lem_3 {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (f i) μ : ℝ))) :
    aux_sym_10922 (fun μ => ∑ i ∈ Finset.range n, (aux_sym_9833.aux_sym_23 p (f i) μ : ℝ)) :=
  aux_sym_10922.aux_sym_39 _ fun i _ => hf i

end aux_sym_9833.MeasurableMeasureNs33
