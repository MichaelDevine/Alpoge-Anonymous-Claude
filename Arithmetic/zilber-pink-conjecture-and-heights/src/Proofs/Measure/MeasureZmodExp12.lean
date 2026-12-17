module
public import Proofs.Metric.DistExpLog7
public import Proofs.Measure.MeasureZmodDist66

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private theorem AuxNs38.aux_lem_32991 {g : aux_sym_6503} (S : AuxNs38 g) {n : ℕ} (hf : ∀ i, S.f i ≤ n) : AuxNs5949 n S.aux_sym_3831 := by
  refine ⟨fun m => ?_, ⟨g.K, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold AuxNs38.aux_sym_3831
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact (measurable_const.indicator measurableSet_Ioc).const_mul _
    · exact measurable_const
  · unfold AuxNs38.aux_sym_3831
    calc _ ≤ ∑ _i ∈ Finset.range g.K, (1 : ℝ≥0) := Finset.sum_le_sum fun i _ => by
          split_ifs
          · calc S.φ i * (g.aux_sym_2084 i).indicator 1 μ ≤ 1 * 1 :=
                mul_le_mul' (S.fld_1363 i) (Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
              _ = 1 := one_mul 1
          · exact zero_le_one
      _ = g.K := by simp
  · unfold AuxNs38.aux_sym_3831
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : m + 1 < S.f i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · funext μ
    unfold AuxNs38.aux_sym_3831
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hf i
    rw [if_neg (by omega)]

variable {g : aux_sym_6503} {Lp : ℕ}

theorem AuxStruct14.aux_lem_10630 (t : AuxStruct14 g Lp) {r n : ℕ} (hr : r ≤ n) : AuxNs5949 n (t.trunc r).aux_sym_3831 :=
  (t.trunc r).aux_lem_32991 fun i => (t.aux_le_lem_4793 r i).trans hr

theorem AuxStruct14.aux_eq_zero_lem_1870 (t : AuxStruct14 g Lp) : (t.trunc 0).aux_sym_3831 = 0 := by
  funext m μ
  unfold AuxNs38.aux_sym_3831
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [t.aux_eq_zero_lem_270 i, if_neg (by omega)]

namespace AuxNs1641
variable (L : AuxNs1641)

def aux_sym_225 (r : ℕ) (hr : r < L.n) (j : ℕ) : Option (Fin r ⊕ Fin (L.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < L.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨L.n - r - 1, by omega⟩)

theorem aux_eq_lem_16346 {r : ℕ} (hr : r < L.n) {j : ℕ} (hj : j ≤ L.n) : L.optionDef_5 r (L.aux_sym_225 r hr j) = j := by
  unfold aux_sym_225
  split_ifs with h1 h2 h3 <;> simp [optionDef_5] <;> omega

theorem aux_eq_lem_6698 (t : AuxStruct14 g Lp) {r : ℕ} (hr : r < L.n) (j : ℕ) :
    L.nnrealOptionDef_2 t r (L.aux_sym_225 r hr j) = (t.trunc (L.n - j)).aux_sym_3831 := by
  unfold nnrealOptionDef_2
  by_cases hj : j ≤ L.n
  · rw [L.aux_eq_lem_16346 hr hj]
  · have h : L.optionDef_5 r (L.aux_sym_225 r hr j) = L.n := by
      unfold aux_sym_225
      split_ifs with h1 h2 h3 <;> simp [optionDef_5] <;> omega
    rw [h, Nat.sub_self, show L.n - j = 0 by omega]

theorem aux_lem_32138 {r : ℕ} (hr : r < L.n) {i j : ℕ} (hi : i ≤ L.n) (hj : j ≤ L.n) (h : L.aux_sym_225 r hr i = L.aux_sym_225 r hr j) :
    i = j := by
  rw [← L.aux_eq_lem_16346 hr hi, ← L.aux_eq_lem_16346 hr hj, h]

theorem eq_of_option_lem_46 {r : ℕ} (hr : r < L.n) (α : Option (Fin r ⊕ Fin (L.n - r))) (hα : L.optionDef_5 r α < L.n) :
    L.aux_sym_225 r hr (L.optionDef_5 r α) = α := by
  rcases α with _ | a | b
  · simp [optionDef_5, aux_sym_225]
  · have := a.2
    simp [optionDef_5, aux_sym_225, a.2]
  · have := b.2
    simp only [optionDef_5] at hα ⊢
    unfold aux_sym_225
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x => some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

theorem eq_of_nnreal_lem_480 {w : AuxNs1686} {ω : AuxNs26} {q : ℕ} [NeZero q] {n : ℕ} {a a' : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (h : a = a') (J : w.AuxStruct96 ω q n a R B e τ ε) :
    (cast (congrArg (fun b => w.AuxStruct96 ω q n b R B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem of_exp_log_lem_5 (w : AuxNs1686) {sc : AuxStruct286} (t : AuxStruct14 g Lp) {r : ℕ} (hr : r < L.n) (hn : L.n ≤ sc.n)
    {G₀ e₀ ε₀ : ℝ} {ι : Type} (s : Finset ι) (cd : ι → ℕ) (hcd : ∀ i ∈ s, cd i < L.n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, cd i = cd j → i = j) (hcov : ∀ j < L.n, ∃ i ∈ s, cd i = j)
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (J : ∀ i, w.AuxStruct96 sc.ω (q i) sc.n (t.trunc (L.n - cd i)).aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ i, aux_sym_1797 → ZMod (q i)) (aux_sym_5944 : ∀ i ∈ s, AuxNs2909 (Z i)) (V : Option (Fin r ⊕ Fin (L.n - r)) → aux_sym_1797 → ℤ)
    (hV : ∀ i ∈ s, V (L.aux_sym_225 r hr (cd i)) = aux_sym_1850 (Z i)) (he₀ : 0 < e₀)
    (hε : ((L.n : ℝ) + 1) * ε₀ + sc.e / 2 ≤ 1 / 10) (he : 60 * ((L.n : ℝ) + 1) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (h_step_13977 : Real.log (G₀ / e₀) ≤ sc.T) (hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T)
    (hG : 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.AuxNs6522 sc (L.nnrealOptionDef_2 t r) V (aux_sym_4518 s fun i => (J i).Y (Z i)) := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := hcov 0 (by omega)
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((J i₀).names (Z i₀) (aux_sym_5944 i₀ hi₀))
  let J' : ∀ i, w.AuxStruct96 sc.ω (q i) sc.n (L.nnrealOptionDef_2 t r (L.aux_sym_225 r hr (cd i))) G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    cast (congrArg (fun b => w.AuxStruct96 sc.ω (q i) sc.n b G₀ G₀ e₀ sc.τ ε₀) (L.aux_eq_lem_6698 t hr (cd i)).symm) (J i)
  have hY : ∀ i, (J' i).Y = (J i).Y := fun i => eq_of_nnreal_lem_480 (L.aux_eq_lem_6698 t hr (cd i)).symm (J i)
  have hcard : s.card ≤ L.n + 1 := by
    have : s.card ≤ (Finset.range L.n).card :=
      Finset.card_le_card_of_injOn cd (fun i hi => Finset.mem_coe.2 (Finset.mem_range.2 (hcd i hi)))
        fun i hi j hj h => hinj i hi j hj h
    rw [Finset.card_range] at this
    omega
  have h_step_21209 : ∀ i ∈ s, ∀ j ∈ s, L.aux_sym_225 r hr (cd i) = L.aux_sym_225 r hr (cd j) → i = j := fun i hi j hj h =>
    hinj i hi j hj (L.aux_lem_32138 hr (hcd i hi).le (hcd j hj).le h)
  have ha0 : ∀ α, (∀ i ∈ s, L.aux_sym_225 r hr (cd i) ≠ α) → L.nnrealOptionDef_2 t r α = 0 := by
    intro α hα
    by_cases h : L.optionDef_5 r α < L.n
    · obtain ⟨i, hi, hci⟩ := hcov _ h
      exact absurd (by rw [hci, L.eq_of_option_lem_46 hr α h]) (hα i hi)
    · unfold nnrealOptionDef_2
      rw [show L.n - L.optionDef_5 r α = 0 by omega]
      exact t.aux_eq_zero_lem_1870
  have ha : ∀ α, AuxNs5949 sc.n (L.nnrealOptionDef_2 t r α) := fun α =>
    t.aux_lem_10630 ((Nat.sub_le _ _).trans hn)
  have key := w.of_exp_log_lem_4 (sc := sc) s hcard (by omega) (fun i => L.aux_sym_225 r hr (cd i)) h_step_21209
    (L.nnrealOptionDef_2 t r) ha0 ha J' hε₀ Z aux_sym_5944 V hV he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ h_step_13977
    (by push_cast; linarith) (by push_cast; linarith)
  simpa only [hY] using key

theorem aux_lem_17867 {k : ℕ} (hk : k < L.n) : AuxNs2909 (L.X k) := by
  have h1 := aux_sym_1069.aux_sym_9113 (E := fun ω (k : Fin L.n) => L.X k ω)
    (E' := fun ω => (L.Z ω, L.R ω, fun j : Fin L.N => (L.aux_sym_491 j ω, L.aux_sym_1100 j ω))) L.aux_sym_4795
  exact (aux_iff_lem_1763.1 h1).1 ⟨k, hk⟩

end AuxNs1641
end aux_sym_9833
