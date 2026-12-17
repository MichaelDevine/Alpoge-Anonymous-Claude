module

public import Proofs.Measure.MeasurableMeasureZmodDefs
public import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasureZmodPrimeDefs22
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Measure.MeasureZmodPrime147
public import Proofs.Measure.MeasurableMeasureMatrix7
public import Proofs.Measure.MeasurableMeasureIntegrableMem3
public import Proofs.Measure.MeasurableMeasurePrimeLe5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

theorem of_nnreal_finset_lem {n : ℕ} (s : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0) (hg : ∀ k ∈ s, aux_sym_9833.AuxNs5949 n (g k)) :
    aux_sym_9833.AuxNs5949 n (fun j μ => s.sup fun k => g k j μ) := by
  classical
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · have e : (fun μ => s.sup fun k => g k j μ) = s.sup (fun k => g k j) := by
      funext μ
      exact (Finset.sup_apply s (fun k => g k j) μ).symm
    show Measurable (fun μ => s.sup fun k => g k j μ)
    rw [e]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp only [Finset.sup_empty]
      exact measurable_const
    · rw [← Finset.sup'_eq_sup hs]
      exact Finset.measurable_sup' hs fun k hk => (hg k hk).1 j
  · let B : ℕ → ℝ≥0 := fun k => if h : k ∈ s then (hg k h).2.1.choose else 0
    refine ⟨s.sup B, fun j μ => Finset.sup_le fun k hk => ?_⟩
    have hB : g k j μ ≤ B k := by
      simp only [B, dif_pos hk]
      exact (hg k hk).2.1.choose_spec j μ
    exact hB.trans (Finset.le_sup hk)
  · exact Finset.sup_mono_fun fun k hk => (hg k hk).2.2.1 j μ
  · show (fun μ => s.sup fun k => g k j μ) = 0
    funext μ
    refine le_antisymm (Finset.sup_le fun k hk => ?_) zero_le
    rw [(hg k hk).2.2.2 j hj]

theorem aux_lem_17467 (hf : AuxNs3906 p n ϖ f) : auxDef_3059 n (aux_sym_3755 r m k f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if (i : ℕ) + j < t then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · unfold aux_sym_3755
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold aux_sym_3755
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold aux_sym_3755
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem aux_lem_18417 : auxDef_13596 p (aux_sym_3755 r m k f) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · unfold aux_sym_3755
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · unfold aux_sym_3755
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl

theorem aux_lem_27094 {a : aux_decl_584 m} (ha : auxDef_3059 n a) : auxDef_3059 n (aux_decl_837 r k a) := by
  intro i
  by_cases h : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m
  · have e : aux_decl_837 r k a i = a ⟨(i : ℕ) - k, by omega⟩ := by
      funext j μ
      simp only [aux_decl_837, dif_pos h]
    rw [e]
    exact ha _
  · have e : aux_decl_837 r k a i = fun _ _ => 0 := by
      funext j μ
      simp only [aux_decl_837, dif_neg h]
    rw [e]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem aux_lem_27058 (hf : AuxNs3906 p n ϖ f) : auxDef_3059 n (finsetDef_111 r k f) := by
  intro i
  exact of_nnreal_finset_lem (Finset.range (k + 1)) (fun k' => aux_decl_837 r k' (aux_sym_3755 r (r - k') k' f) i)
    fun k' _ => aux_lem_27094 (aux_lem_17467 hf) i

theorem aux_lem_27407 (hf : AuxNs3906 p n ϖ f) : auxDef_3059 n (aux_sym_2849 r f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((6 * r : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if j < t then ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - t) : ℕ) : ℝ≥0) else 0)).comp
        hf.measurable
  · unfold aux_sym_2849
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold aux_sym_2849
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold aux_sym_2849
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem le_of_zmod_lem_41 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AuxNs3906 p n ϖ f)
    (aux_sym_1068 : m + k = r) {Z : aux_sym_1797 → Fin (m + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) :
    primeSumDef p n (aux_sym_3755 r m k f) (aux_sym_3755 r m k f) ≤ aux_sym_6129 (aux_decl_212 S n ϖ m k f Z) (zmodDef_34 S n (aux_sym_3755 r m k f) Z 0) :=
  MeasureZmodNs133.le_of_zmod_lem_41 S hW hp hn hϖ hf aux_sym_1068 aux_sym_5944

theorem eq_of_zmod_lem_348 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AuxNs3906 p n ϖ f)
    {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) :
    aux_sym_6129 (aux_decl_212 S n ϖ r 0 f Z) (aux_sym_9505 W Z) = 5 * r * (r + 1) * aux_sym_9833.Cone.aux_sym_127 p n (aux_sym_294 f) :=
  MeasurableMeasureNs85.eq_of_zmod_lem_348 S hW hp hn hϖ hf aux_sym_5944

theorem aux_lem_28403 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AuxNs3906 p n ϖ f) :
    Eqv (aux_decl_212 S n ϖ m k f) :=
  MeasurableMeasureNs85.aux_lem_28403 S hW hp hn hϖ hf

theorem nnreal_lem_36 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AuxNs3906 p n ϖ f) :
    distDef_23 0 (aux_decl_212 S n ϖ r 0 f) fun Z => ((10 * r : ℕ) : ℝ≥0) • aux_sym_9505 W Z :=
  MeasurableMeasureNs85.nnreal_lem_36 S hW hp hn hϖ hf

theorem aux_eq_lem_3919 (hf : AuxNs3906 p n ϖ f) : aux_sym_8858 p n (aux_sym_2849 r f) = 5 * r * (r + 1) * aux_sym_9833.Cone.aux_sym_127 p n (aux_sym_294 f) :=
  MeasurableMeasureNs46.aux_eq_lem_3919 hf

theorem aux_eq_lem_9756 (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) : finsetDef_111 r r f i j μ = aux_sym_2849 r f i j μ := by
  have hi := i.isLt
  have key : ∀ k' ∈ Finset.range (r + 1), aux_decl_837 r k' (aux_sym_3755 r (r - k') k' f) i j μ =
      if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then ((5 * r - k' + (r - (i : ℕ) - j) : ℕ) : ℝ≥0) else 0 := by
    intro k' hk'
    rw [Finset.mem_range] at hk'
    unfold aux_decl_837 aux_sym_3755
    by_cases h1 : k' ≤ (i : ℕ)
    · rw [dif_pos ⟨h1, by omega⟩]
      simp only [h1, true_and, Fin.val_mk]
      split_ifs with h2
      · norm_cast
        omega
      · rfl
    · rw [dif_neg (by omega)]
      simp [h1]
  unfold finsetDef_111
  rw [Finset.sup_congr rfl key]
  by_cases hj : j < f μ
  · apply le_antisymm
    · apply Finset.sup_le
      intro k' _
      split_ifs with h
      · unfold aux_sym_2849
        rw [if_pos hj]
        exact_mod_cast (by omega)
      · exact zero_le
    · have hmem : (i : ℕ) + j + 1 - f μ ∈ Finset.range (r + 1) := by
        rw [Finset.mem_range]; omega
      refine le_trans ?_ (Finset.le_sup (f := fun k' => if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then
        ((5 * r - k' + (r - (i : ℕ) - j) : ℕ) : ℝ≥0) else 0) hmem)
      rw [if_pos ⟨by omega, by omega⟩]
      unfold aux_sym_2849
      rw [if_pos hj]
      exact_mod_cast (by omega)
  · unfold aux_sym_2849
    rw [if_neg hj]
    exact le_antisymm (Finset.sup_le fun k' _ => by rw [if_neg (by omega)]) zero_le

theorem measurable_nnreal_le_lem (hf : AuxNs3906 p n ϖ f) {k : ℕ} (hk : k < r) :
    ∃ c : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, Measurable (c i)) ∧
      (∀ i j, ∀ μ ∈ aux_decl_165 p, aux_decl_837 r (k + 1) (aux_sym_3755 r (r - (k + 1)) (k + 1) f) i j μ - c i μ ≤
        finsetDef_111 r k f i j μ - c i μ) ∧
      ∀ i j, ∀ μ ∈ aux_decl_165 p, min (finsetDef_111 r k f i j μ) (c i μ) ≤
        min (aux_decl_837 r (k + 1) (aux_sym_3755 r (r - (k + 1)) (k + 1) f) i j μ) (c i μ) :=
  MeasurableMeasureNs106.measurable_nnreal_le_lem hf hk

end aux_sym_10207.aux_sym_305
