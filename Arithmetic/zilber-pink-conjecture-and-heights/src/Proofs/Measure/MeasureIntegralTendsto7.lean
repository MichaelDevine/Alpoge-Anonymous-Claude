module

public import Proofs.Measure.MeasurableMeasureIntegrableLe61

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

theorem AuxNs1460.aux_lem_250 {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : AuxNs1460 φ :=
  ⟨mono, C, fun a => by nlinarith [h a, h 0, abs_nonneg (φ 0), abs_nonneg a]⟩

theorem of_nnreal_lem_289 (t : ℝ≥0) : AuxNs1460 fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => by gcongr, t, fun a => by
    simp only [abs_mul, NNReal.abs_eq]
    nlinarith [t.coe_nonneg, abs_nonneg a]⟩

private theorem eq_of_nnreal_lem_446 {φ ψ : ℝ → ℝ} (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) {K : ℝ≥0}
    (e : ψ + φ = fun a => (K : ℝ) * a) (z V : aux_sym_6440 L) :
    z ⊞₂ comp φ hφ V ⊞₂ comp ψ hψ V = z ⊞₂ K • V := by
  have h : AuxNs1460 (ψ + φ) := by rw [e]; exact of_nnreal_lem_289 K
  rw [aux_sym_7494 (z ⊞₂ _), aux_sym_7494 z, aux_eq_lem_9626 _ _ hψ hφ h, eq_of_nnreal_lem_81 K (of_nnreal_lem_289 K),
    aux_sym_7494]
  congr

theorem eq_of_nnreal_lem_367 (x V : aux_sym_6440 L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  rw [eq_of_nnreal_lem_81 s (of_nnreal_lem_289 s), eq_of_nnreal_lem_81 t (of_nnreal_lem_289 t)]
  exact eq_of_nnreal_lem_446 _ _ (by ext; simp; ring) x V

theorem dist_le_of_nnreal_lem_76 {φ : ℝ → ℝ} (hφ : AuxNs1460 φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a)
    (V x y : aux_sym_6440 L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  obtain ⟨C, hC⟩ := hφ.aux_sym_1741
  have hψ : AuxNs1460 fun a => (K : ℝ) * a - φ a := ⟨h, K + C, fun a => by
    have := abs_sub ((K : ℝ) * a) (φ a)
    rw [abs_mul, NNReal.abs_eq] at this
    nlinarith [hC a, abs_nonneg a, K.coe_nonneg]⟩
  have e := eq_of_nnreal_lem_446 (L := L) hφ hψ (K := K) (by funext a; simp)
  rw [← e x, ← e y]
  simpa using dist_nnreal_lem_4 (comp _ hψ V) (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) zero_le_one

def aux_sym_3831 (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def aux_sym_10216 (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ :=
  ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

private theorem aux_le_lem_3617 {a b g : ℝ} (h : a ≤ b) :
    (if g ≤ a then (ρ : ℝ) else 0) ≤ if g ≤ b then (ρ : ℝ) else 0 := by
  split_ifs with h1 h2 <;> first | exact le_rfl | exact ρ.coe_nonneg | exact absurd (h1.trans h) h2

private theorem sum_le_lem_201 {f : ℝ → ℝ} (h : ∀ g, 0 ≤ f g ∧ f g ≤ ρ) :
    |∑ g ∈ s, f g| ≤ s.card * ρ := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun g _ => (h g).1)]
  simpa using Finset.sum_le_sum fun g (_ : g ∈ s) => (h g).2

theorem aux_lem_17639 : Monotone (aux_sym_3831 s ρ) := fun _ _ hab =>
  Finset.sum_le_sum fun _ _ => aux_le_lem_3617 ρ hab

theorem aux_le_lem_6834 (a : ℝ) : |aux_sym_3831 s ρ a| ≤ s.card * ρ :=
  sum_le_lem_201 s ρ fun g => by split_ifs <;> simp

theorem aux_lem_10757 : AuxNs1460 (aux_sym_3831 s ρ) := AuxNs1460.aux_lem_250 (aux_lem_17639 s ρ) (aux_le_lem_6834 s ρ)

theorem aux_le_lem_843 {g a : ℝ} (hg : g ∈ s) (h : a < g) : aux_sym_3831 s ρ a + ρ ≤ aux_sym_3831 s ρ g := by
  unfold aux_sym_3831
  rw [← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg]
  simp only [not_le.2 h, le_refl, ite_true, ite_false, zero_add]
  linarith [Finset.sum_le_sum fun g' (_ : g' ∈ s.erase g) => aux_le_lem_3617 ρ (g := g') h.le]

private theorem aux_le_lem_7740 {a b g : ℝ} (n : ℕ) (h : a ≤ b) :
    ρ * max 0 (min 1 (n * (b - g) + 1)) - ρ * max 0 (min 1 (n * (a - g) + 1)) ≤
      ρ * (n * (b - a)) := by
  rw [← mul_sub]
  gcongr
  simp only [max_def, min_def]
  split_ifs <;> linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem card_le_lem_410 (n : ℕ) (a : ℝ) : |aux_sym_10216 s ρ n a| ≤ s.card * ρ :=
  sum_le_lem_201 s ρ fun _ => ⟨mul_nonneg ρ.coe_nonneg (le_max_left _ _),
    mul_le_of_le_one_right ρ.coe_nonneg (max_le zero_le_one (min_le_left _ _))⟩

theorem aux_lem_30852 (n : ℕ) : AuxNs1460 (aux_sym_10216 s ρ n) :=
  AuxNs1460.aux_lem_250 (fun a b hab => by unfold aux_sym_10216; gcongr) (card_le_lem_410 s ρ n)

theorem nnreal_card_mono_lem (n : ℕ) :
    Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - aux_sym_10216 s ρ n a := by
  intro a b hab
  have := Finset.sum_le_sum fun g (_ : g ∈ s) => aux_le_lem_7740 ρ (g := g) n hab
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
  simp only [aux_sym_10216]
  push_cast
  linarith

theorem tendsto_nhds_lem_181 (a : ℝ) : Tendsto (fun n => aux_sym_10216 s ρ n a) atTop (𝓝 (aux_sym_3831 s ρ a)) := by
  unfold aux_sym_10216 aux_sym_3831
  refine tendsto_finsetSum _ fun g _ => tendsto_const_nhds.congr' ?_
  by_cases hg : g ≤ a
  · exact .of_forall fun n => by simp [hg, mul_nonneg n.cast_nonneg (sub_nonneg.2 hg)]
  · have hga : 0 < g - a := by linarith [not_le.1 hg]
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1 / (g - a))]
      with n hn
    have : (n : ℝ) * (a - g) + 1 ≤ 0 := by linarith [(div_lt_iff₀ hga).1 hn]
    simp [hg, min_eq_right (this.trans zero_le_one), max_eq_left this]

theorem tendsto_nhds_lem_235 (V : aux_sym_6440 L) :
    Tendsto (fun n => comp _ (aux_lem_30852 s ρ n) V) atTop (𝓝 (comp _ (aux_lem_10757 s ρ) V)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hint : Tendsto (fun n : ℕ => ∫ a, (aux_sym_10216 s ρ n a - aux_sym_3831 s ρ a) ^ 2 ∂V.aux_decl_3) atTop
      (𝓝 (∫ _a, (0 : ℝ) ∂V.aux_decl_3)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2)
      (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun a => ?_)
      (Eventually.of_forall fun a => ?_)
    · exact (((aux_lem_30852 s ρ n).mono.measurable.sub (aux_lem_17639 s ρ).measurable).pow_const
        2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow, two_mul]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (card_le_lem_410 s ρ n a) (aux_le_lem_6834 s ρ a))) 2
    · simpa using ((tendsto_nhds_lem_181 s ρ a).sub_const (aux_sym_3831 s ρ a)).pow 2
  rw [integral_zero] at hint
  refine (Real.sqrt_zero ▸ hint.sqrt).congr fun n => ?_
  rw [← integral_dist_eq_lem_7 _ _ (aux_lem_30852 s ρ n) (aux_lem_10757 s ρ) V, Real.sqrt_sq dist_nonneg]

theorem dist_nnreal_le_lem_25 (V x y : aux_sym_6440 L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (aux_lem_10757 s ρ) V) (y ⊞₂ comp _ (aux_lem_10757 s ρ) V) := by
  have hc (z : aux_sym_6440 L) := (continuous_lem_69.tendsto _).comp
    ((tendsto_const_nhds (x := z)).prodMk_nhds (tendsto_nhds_lem_235 s ρ V))
  refine ge_of_tendsto ((hc x).dist (hc y)) (Eventually.of_forall fun n => ?_)
  exact (ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _).trans
    (dist_le_of_nnreal_lem_76 (aux_lem_30852 s ρ n) (nnreal_card_mono_lem s ρ n) V x y)

theorem aux_le_lem_9255 {φ : ℝ → ℝ} (hφ : AuxNs1460 φ) (V : aux_sym_6440 L) (g : ℝ) :
    V.step g ≤ (comp φ hφ V).step (φ g) := by
  rw [aux_sym_9987]
  exact le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g
    (le_refl (φ g)) le_rfl

theorem aux_le_lem_4085 {φ : ℝ → ℝ} (hφ : AuxNs1460 φ) (V : aux_sym_6440 L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g := by
  rw [aux_sym_9987]
  exact iSup₂_le fun b hb => V.anti (not_lt.1 fun hbg => (h b hbg).not_ge hb)

theorem aux_le_lem_10670 {φ : ℝ → ℝ} (hφ : AuxNs1460 φ) (V : aux_sym_6440 L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g := by
  by_cases hb : ∃ b ≤ g, a ≤ φ b
  · obtain ⟨b, hbg, hab⟩ := hb
    exact .inl ((V.anti hbg).trans ((aux_le_lem_9255 hφ V b).trans ((comp φ hφ V).anti hab)))
  · push Not at hb
    exact .inr (aux_le_lem_4085 hφ V fun b hbg => hb b hbg.le)

theorem aux_le_lem_10506 {x Z : aux_sym_6440 L} {A α β : ℝ} (hx : AuxNs381 x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (aux_sym_10411 : α + 2 * A ≤ β) (t : ℝ) :
    c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  by_cases ht : t ≤ β - A
  · have e := aux_le_lem_6193 x Z (-A) (t + A)
    simp [hx.low (-A) le_rfl] at e
    exact .inl (hβ.trans ((Z.anti (by linarith)).trans e))
  · right
    rw [aux_lem_27740]
    refine (iInf₂_le ((α + A + t) / 2) (Set.mem_Iio.2 (by linarith))).trans (iSup_le fun a => ?_)
    by_cases ha : a ≤ A
    · exact inf_le_right.trans (hα _ (by linarith))
    · simp [hx.high a (not_le.1 ha)]

theorem le_of_nnreal_lem_152 {x : aux_sym_6440 L} {A : ℝ≥0} (hx : AuxNs381 x A) (V : aux_sym_6440 L) {g : ℝ}
    (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (aux_lem_10757 s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (aux_lem_10757 s (2 * A)) V).step t ≤ V.step g := by
  refine aux_le_lem_10506 (α := aux_sym_3831 s (2 * A) g - 2 * A) hx
    (aux_le_lem_9255 (aux_lem_10757 s (2 * A)) V g)
    (fun a ha => aux_le_lem_4085 (aux_lem_10757 s (2 * A)) V fun b hb => ?_) (by linarith) t
  have := aux_le_lem_843 s (2 * A) hg hb
  push_cast at this
  linarith
end aux_sym_6440

end aux_sym_4249
