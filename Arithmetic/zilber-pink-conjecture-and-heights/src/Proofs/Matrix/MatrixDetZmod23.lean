module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.Metric.ZmodDistNnrealLe6
public import Proofs.Measure.MeasureIntegralZmodLe6
public import Proofs.Metric.ZmodDistExpLe9
public import Proofs.ZMod.ZmodExpLogLe7
public import Proofs.General.AuxLeLemmas167
public import Proofs.Matrix.MatrixDetAlgHomLe3
public import Proofs.Matrix.MatrixDetZmod20
public import Proofs.ZMod.ZmodNnreal15
public import Proofs.Metric.ZmodDistExpNeZero4
public import Proofs.Metric.DistNnrealLe16
public import Proofs.Metric.ZmodDistExpLe7
public import Proofs.General.LogNnrealLe14
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Topology.PrimeFilterDistEqZero2
public import Proofs.Metric.ZmodDistLogLe15

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 AuxNs5429

theorem aux_sym_4519 (h : expNnrealDef_4) : distLogDef_4 := by
  obtain ⟨c', h_step_14888, hL⟩ := zmod_dist_le_lem_19 h
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g h_step_4520 q₀ hq₀ σ₀ σ₁ _ _ _ _ j hcard a hst hti hle aux_sym_998 lo hi h_step_6938 h_step_8832 h_step_38957 hlh h_step_44299 h_step_28292 hint aux_sym_3898
    N _ h_step_41925 h_step_39495 _ _ _ _ X T₀ T₁ h_step_44881 h_step_49748 h_step_1663 aux_sym_4014 _ U hU hU₀ hU₁ hQb hE h_step_17581 hN u u' h_step_22072 hu hu' V₀ V₀' h_step_47763 h_step_15491
    h_step_2013 h_step_52534 x x' hx hx'
  have h_step_34429 : AuxNs1240 c' sc g := AuxNs1240.mono (by omega) h_step_4520
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have : NeZero (q₀ : ℕ) := ⟨q₀.prop.ne_zero⟩
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans h_step_4520.2.2.2.1
  obtain ⟨k, h_step_4589⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have h_step_3121 : sc.T ^ 60 ≤ k := h_step_4589 ▸ Nat.le_ceil _
  have h_step_4343 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos aux_sym_4786 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ (by linarith)
    rw [h_step_4589]; linarith only [h1, h2, h3]
  have aux_sym_9068 : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ (by linarith) (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, h_step_3121, hT]
    exact_mod_cast this
  have h_step_47088 := AuxNs1140.log_le_lem_477 hT (Nat.cast_nonneg k) h_step_4343 (Nat.cast_nonneg ((q₀ : ℕ))) hq₀
  obtain ⟨cN, ul, h_step_55393, hcb, h_step_10158, h_step_754, h_step_42245, h_step_46782⟩ :=
    zmod_log_le_lem_12 sc.ω (T := sc.T ^ 2) (by nlinarith) k (q₀ : ℕ) (u := u) (u' := u')
      (by rw [← Int.cast_abs]; nlinarith only [hu, hT]) (by rw [← Int.cast_abs]; nlinarith only [hu', hT]) h_step_47088
  have h_step_17974 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 (by linarith)
  have h_step_33655 : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := AuxNs26.sum_eq_of_finset_lem_168 sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.aux_sym_7862 P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  have h_step_56020 : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ aux_sym_4014 β ∧ (aux_sym_4014 β : ℝ) ≤ Real.exp sc.T := fun β =>
    ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_17974 (by omega)) (by positivity)) (hQb β).1,
      (hQb β).2⟩
  have h_step_49332 : (aux_sym_4014 (.inr j) : ℝ) * sc.T ^ c' ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (Nat.cast_nonneg _)) h_step_17581
  have aux_sym_9320 := fun v : Fin k => hL w sc g h_step_34429 σ₀ σ₁ j hcard a hst hti hle aux_sym_998 h_step_6938 h_step_8832 N h_step_41925 h_step_39495 X T₀ T₁ h_step_1663 aux_sym_4014 U
    hU hU₀ hU₁ h_step_56020 hE h_step_49332 hN k h_step_4343 (cN v) (by linarith [(hcb v).1]) (hcb v).2.1
  choose z h_step_45221 hzint h_step_11302 h_step_52892 using aux_sym_9320
  let D : aux_sym_10033.AuxStruct29 w.A.M k :=
    { g := fun v => aux_sym_3825 (cN v)
      det := fun v => by simp [aux_sym_3825, Matrix.det_fin_two]
      aux_sym_6434 := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply h_step_55393
        simp [aux_sym_3825] at hc
        exact_mod_cast hc.symm
      z := z
      R := fun _ => ⌈2 * aux_sym_998 * sc.T ^ 4⌉₊ + 4
      int := hzint }

  set V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ := fun α => α.elim (aux_sym_1850 X) fun β => aux_sym_1850 (U β) with h_step_49860
  set b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0 := fun α m μ => aux_sym_998.toNNReal * a α m μ with h_step_48490
  set aux_sym_1872 : ℝ := g.β * sc.T ^ 2 with h_step_19789
  set R₀ : ℕ := ⌈2 * aux_sym_998 * sc.T ^ 4⌉₊ + 4 with h_step_12208
  have h_step_47831 : 0 ≤ aux_sym_998 := g.fld_2271.le.trans h_step_6938
  obtain ⟨h_step_19939, h_step_10671, h_step_40053, he₁, h_step_38418, h_step_30779, aux_sym_969, h_step_54443, h_step_18315⟩ := aux_le_lem_9085 (c := 2000 * (c' + 100)) (by omega) hT
    h_step_4520.2.2.2.1 h_step_47831 h_step_8832 sc.aux_sym_1729 h_step_4520.1.1 h_step_44299 h_step_3121
  have h_step_10953 : 1 ≤ g.β := by
    obtain ⟨-, -, -, h_step_49283, -⟩ := h_step_4520
    exact (one_le_pow₀ (by linarith)).trans h_step_49283
  have h_step_32484 : g.β * Real.exp (g.K * g.η) < sc.lo := by
    obtain ⟨-, -, h_step_27655, -, h_step_36290, -⟩ := h_step_4520
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt h_step_10953 (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_step_27655 g.fld_2271.le
      _ < (g.β * sc.T) ^ (2000 * (c' + 100)) := lt_self_pow₀ h1 (by omega)
      _ ≤ sc.lo := h_step_36290
  have aux_sym_9897 := ne_zero_of_exp_nnreal_lem_2 hst hti hle (h_step_47293 := sc.lo) h_step_47831 h_step_10953 h_step_32484
  have hb : ∀ α, AuxNs5949 sc.n (b α) := by
    exact aux_sym_9897.1
  have h_step_16565 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872 := by
    exact fun α m μ => (aux_sym_9897.2.1 α m μ).trans h_step_8832
  have hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    exact aux_sym_9897.2.2
  have aux_sym_9839 : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ) := by
    exact fun P hP => (sc.aux_sym_7862 P hP).1
  have h_step_29166 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.aux_sym_7862 P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.log_fld_46
  have hsg := ne_zero_of_nnreal_lem_4 (n := sc.n) (i := (none : Option (σ₀ ⊕ σ₁))) (j := some (Sum.inr j)) (aux_sym_1872 := aux_sym_1872) (lo := lo) (hi := hi)
    (lt_of_lt_of_le g.fld_2271 h_step_6938) h_step_44299 (by omega) aux_sym_969 hint aux_sym_3898
  have h_step_37813 : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ := by
    exact hsg.1
  have h_step_11357 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    exact hsg.2.1
  have h_step_34745 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ aux_sym_1872 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    exact hsg.2.2
  have h_step_25688 : ∀ α, Loc (V α) := by
    intro α
    cases α with
    | none => exact h_step_1663.1.comp (fun t => ((t.1).val : ℤ))
    | some β => exact (hU β).1.comp (fun t => (t.val : ℤ))
  have aux_sym_1020 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs1163 (sc.τ / 4) E V := by
    exact of_zmod_lem_191 (by omega) h_step_4520 j h_step_1663 hU₀ hU₁ hQb hE h_step_17581
  have h_step_20842 : sc.T ^ (100 * c' + 10000) ≤ g.β :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) h_step_4520.2.2.2.1
  have h_step_31285 : (g.β * sc.T) ^ (100 * c' + 10000) ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ h_step_17974 (by omega)) h_step_4520.2.2.2.2.2.1
  have he : sc.e ≤ (sc.T ^ (100 * c' + 10000))⁻¹ :=
    h_step_4520.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)))
  have h_step_1097 : sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.fld_2523
  have h_step_29810 : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.fld_1990
  have h_step_23817 : ∀ (u₁ : ℤ) (V₁ : aux_sym_1797 → ℤ) (y : w.A.M.F), Real.log (1 + |(u₁ : ℝ)|) ≤ sc.T → (∀ v, cN v ≠ u₁) →
      sc.ω.AuxNs6603 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
        (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u₁) →
      Loc V₁ → aux_sym_297 (fun ω => V₁ ω ≠ aux_sym_1850 X ω + u₁ * aux_sym_1850 (U (.inr j)) ω) ≤ sc.τ / 4 →
      w.AuxNs6522 sc a (fun α => α.elim V₁ fun β => aux_sym_1850 (U β)) y →
      dist ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u₁ : ℚ), 1)).aux_sym_2728) (aux_sym_998.toNNReal • y) ≤
        3 * (g.β * (sc.T ^ 190)⁻¹ + aux_sym_998 * sc.e) + 2 * aux_sym_1872 * sc.T ^ 2 / k + 10 := by
    intro u₁ V₁ y hu₁ h_step_16657 aux_sym_10702 hV₁ h_step_40790 hy
    exact dist_nnreal_le_of_zmod_lem_5 w sc g j hst hT h_step_20842 h_step_31285 h_step_6938 h_step_8832 h_step_44299 hcard h_step_4343 aux_sym_9068 (by funext α m μ; rfl) hb h_step_16565 hsupp
      aux_sym_9839 h_step_29166 h_step_37813 h_step_11357 rfl (fun β => rfl) h_step_25688 aux_sym_1020 h_step_55393 h_step_754 D h_step_12208 (fun v => rfl) (fun v => rfl) h_step_45221
      h_step_11302 h_step_52892 u₁ V₁ y hu₁ h_step_16657 aux_sym_10702 hV₁ h_step_40790 hy
  have h_step_10119 : sc.ω.AuxNs6603 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
      (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u) :=
    AuxNs26.AuxNs6603.mono _ h_step_46782 le_rfl fun P _ hP => ⟨hP.1, fun v => (hP.2 v).1⟩
  have h_step_53322 : sc.ω.AuxNs6603 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
      (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u') :=
    AuxNs26.AuxNs6603.mono _ h_step_46782 le_rfl fun P _ hP => ⟨hP.1, fun v => (hP.2 v).2⟩
  have aux_sym_1538 := h_step_23817 u V₀ x (by rw [← Int.cast_abs]; exact hu) (fun v => (hcb v).2.2.1) h_step_10119 h_step_47763 h_step_2013 hx
  have aux_sym_5488 := h_step_23817 u' V₀' x' (by rw [← Int.cast_abs]; exact hu') (fun v => (hcb v).2.2.2) h_step_53322 h_step_15491 h_step_52534 hx'
  obtain ⟨aux_sym_10135, h_step_5629⟩ : ∃ aux_sym_10135 : ℕ, aux_sym_10135 = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have h_step_4237 : g.β / sc.T ^ 10 ≤ aux_sym_10135 := h_step_5629 ▸ Nat.le_ceil _
  have h_step_52724 : (aux_sym_10135 : ℝ) ≤ g.β / sc.T ^ 10 + 1 := h_step_5629 ▸ (Nat.ceil_lt_add_one (by linarith only [h_step_54443])).le
  have h_step_8192 : 1 ≤ aux_sym_10135 := by
    have : (1 : ℝ) ≤ aux_sym_10135 := by linarith only [h_step_4237, h_step_54443]
    exact_mod_cast this
  have h_step_55655 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := div_nonneg (by positivity) sc.ω.fld_258.le
  have h_step_25659 : sc.ω.AuxNs6603 ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective fun v => (cN v : ZMod (P : ℕ)) :=
    AuxNs26.AuxNs6603.mono _ h_step_46782 (le_add_of_nonneg_left (inv_nonneg.2 (pow_nonneg aux_sym_4786.le _))) fun P _ hP => hP.1
  have h_step_25780 : ∀ v, sc.ω.AuxNs6603 ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
        AuxNs1163 (sc.τ / 4) E (fun α => α.elim (aux_sym_1850 X) fun β => aux_sym_1850 (U β)) →
        dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P sc.n (aux_sym_998.toNNReal • a)
          (zmodDef_11 E none (some (.inr j)) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹ :=
    fun v => AuxNs26.AuxNs6603.mono _ (h_step_52892 v) (le_add_of_nonneg_right h_step_55655) fun P _ hP => hP
  have h_step_12883 : aux_sym_83 q₀ D.aux_sym_228 (u : ZMod (q₀ : ℕ)) aux_sym_10135 ≤ g.β ^ 2 * sc.T ^ 40 :=
    le_of_zmod_dist_lem_2 w sc g h_step_14888 h_step_4520 q₀ hq₀ j hcard a hst hti hle h_step_6938 h_step_8832 h_step_38957 hlh h_step_44299 h_step_28292 hint aux_sym_3898 X T₀ T₁
      h_step_44881 h_step_49748 h_step_1663 U hU hU₀ hU₁ hQb hE h_step_17581 hN h_step_4589 cN h_step_55393 (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) ul h_step_10158 h_step_754
      h_step_42245 rfl h_step_25659 D (fun v => rfl) (fun v => rfl) h_step_45221 h_step_11302 h_step_25780 h_step_5629 _
  have aux_sym_5603 : ∀ u₁ : ℤ, (∀ v, cN v ≠ u₁) → D.aux_sym_10349 ((u₁ : ℚ), 1) := by
    intro u₁ hu₁
    refine ⟨by simp [Prod.ext_iff], fun v aux_sym_6589 => hu₁ v ?_⟩
    simp [aux_sym_10033.AuxStruct29.aux_sym_378, D, aux_sym_3825] at aux_sym_6589
    exact_mod_cast (by linarith : (cN v : ℚ) = u₁)
  have aux_sym_6822 := dist_nnreal_le_lem_9 q₀ D (by omega) (R₀ := R₀) (fun v => le_rfl) h_step_8192 (h_step_22072.symm.dvd)
    (aux_sym_5603 u fun v => (hcb v).2.2.1) (aux_sym_5603 u' fun v => (hcb v).2.2.2)
  have hnum := aux_le_lem_279 (β := g.β) (T := sc.T) (aux_sym_998 := aux_sym_998) (aux_sym_1872 := aux_sym_1872) (e := sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹)
    (R₀ := R₀) (Ord := aux_sym_83 q₀ D.aux_sym_228 (u : ZMod (q₀ : ℕ)) aux_sym_10135) (k := k) (q := aux_sym_10135) hT h_step_18315 le_rfl h_step_19939 h_step_10671 h_step_40053
    he₁ h_step_38418 h_step_3121 h_step_4237 h_step_52724 (Nat.cast_nonneg _) h_step_30779 (aux_le_lem_9833 _ _ _ _) h_step_12883
  have hmid : dist ((w.A.pl q₀).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u : ℚ), 1)).aux_sym_2728))
      ((w.A.pl q₀).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u' : ℚ), 1)).aux_sym_2728)) ≤
      √(4 * (8 * aux_sym_10135 * R₀ + 4 * (R₀ + 1) * aux_sym_83 q₀ D.aux_sym_228 (u : ZMod (q₀ : ℕ)) aux_sym_10135 / (aux_sym_10135 * k) + 20 * (R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by exact_mod_cast aux_sym_6822))
  calc dist ((w.A.pl q₀).aux_sym_344 (aux_sym_998.toNNReal • x)) ((w.A.pl q₀).aux_sym_344 (aux_sym_998.toNNReal • x'))
      ≤ dist ((w.A.pl q₀).aux_sym_344 (aux_sym_998.toNNReal • x)) ((w.A.pl q₀).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u : ℚ), 1)).aux_sym_2728)) +
        dist ((w.A.pl q₀).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u : ℚ), 1)).aux_sym_2728))
          ((w.A.pl q₀).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u' : ℚ), 1)).aux_sym_2728)) +
        dist ((w.A.pl q₀).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u' : ℚ), 1)).aux_sym_2728)) ((w.A.pl q₀).aux_sym_344 (aux_sym_998.toNNReal • x')) :=
        dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by
        have e1 := (aux_sym_4249.aux_sym_9762.dist_le_lem_381 (w.A.pl q₀) _ _).trans ((dist_comm _ _).le.trans aux_sym_1538)
        have e2 := (aux_sym_4249.aux_sym_9762.dist_le_lem_381 (w.A.pl q₀) _ _).trans aux_sym_5488
        linarith

end aux_sym_9833
