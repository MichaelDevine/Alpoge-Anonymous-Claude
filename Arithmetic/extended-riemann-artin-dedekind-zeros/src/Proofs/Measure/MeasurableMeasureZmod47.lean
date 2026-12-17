module
public import Proofs.Measure.MeasureNnrealFinset7
public import Proofs.Measure.MeasureZmodDistLe9
public import Proofs.Measure.MeasureZmodPrimeNeZero6
public import Proofs.Measure.MeasureExpNnreal
public import Proofs.ZMod.ZmodNnrealFinsetEqZero
public import Proofs.Metric.DistNnrealFinsetEq8
public import Proofs.Metric.ZmodDistLog2
public import Proofs.Finset.LogNnrealFinsetEq2
public import Proofs.Measure.MeasurableIndicatorLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs4137

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

private theorem aux_lem_12915 {g : aux_sym_6503} (hβ : 0 ≤ g.β) {i j : ℕ} (hij : i < j) {μ : ℝ}
    (hi : μ ∈ g.aux_sym_2084 i) (hj : μ ∈ g.aux_sym_2084 j) : False := by
  unfold aux_sym_6503.aux_sym_2084 at hi hj
  obtain ⟨hi1, aux_sym_3241⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  rcases le_or_gt 0 g.η with hη | hη
  · have h1 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((j : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hij' hη)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    linarith
  · have h1 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    linarith

private theorem aux_eq_lem_7828 {g : aux_sym_6503} (hβ : 0 ≤ g.β) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i)
    (hj : μ ∈ g.aux_sym_2084 j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (aux_lem_12915 hβ h hi hj).elim
  · exact h
  · exact (aux_lem_12915 hβ h hj hi).elim

private theorem finset_i_union_iff_lem {g : aux_sym_6503} (hβ : 0 ≤ g.β) {l L i : ℕ} {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) :
    μ ∈ (⋃ k ∈ Finset.Ico l (l + L), g.aux_sym_2084 k) ↔ i ∈ Finset.Ico l (l + L) := by
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk, hk'⟩
    rwa [aux_eq_lem_7828 hβ hμ hk']
  · intro h
    exact ⟨i, h, hμ⟩

private theorem aux_lem_29654 {g : aux_sym_6503} (hβ : 0 ≤ g.β) {m l L : ℕ} (hK : l + L ≤ g.K) :
    g.AuxNs4445 (nnrealFinsetIUnionDef g m l L) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold nnrealFinsetIUnionDef aux_sym_9833.aux_sym_55
    split_ifs
    · by_cases h : i ∈ Finset.Ico l (l + L)
      · rw [Set.indicator_of_mem ((finset_i_union_iff_lem hβ hμ).2 h), Set.indicator_of_mem ((finset_i_union_iff_lem hβ hμ').2 h)]
        simp only [Pi.one_apply]
      · rw [Set.indicator_of_notMem (fun h' => h ((finset_i_union_iff_lem hβ hμ).1 h')),
          Set.indicator_of_notMem (fun h' => h ((finset_i_union_iff_lem hβ hμ').1 h'))]
    · rfl
  · unfold nnrealFinsetIUnionDef aux_sym_9833.aux_sym_55
    split_ifs
    · apply Set.indicator_of_notMem
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro k hk hk'
      exact hμ k (by have := (Finset.mem_Ico.1 hk).2; omega) hk'
    · rfl

private theorem finset_ne_zero_lem_2 {g : aux_sym_6503} {m l L : ℕ} :
    ∀ j μ, nnrealFinsetIUnionDef g m l L j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.aux_sym_2084 i := by
  intro j μ h
  unfold nnrealFinsetIUnionDef aux_sym_9833.aux_sym_55 at h
  split_ifs at h
  · by_contra hc
    apply h
    apply Set.indicator_of_notMem
    simp only [Set.mem_iUnion, exists_prop]
    exact hc
  · exact absurd rfl h

private theorem measurable_finset_mem_lem (g : aux_sym_6503) (l L : ℕ) :
    MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.aux_sym_2084 i) :=
  Finset.measurableSet_biUnion _ fun i _ => by unfold aux_sym_6503.aux_sym_2084; exact measurableSet_Ioc

private theorem aux_lem_1977 {c k j : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} (hW : aux_sym_4585 c sc g sc.T) (hk : 1 ≤ k)
    (hkj : k * j ≤ c) : aux_sym_4585 j sc g (sc.T ^ k) := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hW.2.2.1
  have h_step_23329 : sc.T ≤ sc.T ^ k := le_self_pow₀ aux_sym_9572 (by omega)
  have aux_sym_5406 : (sc.T ^ k) ^ j ≤ sc.T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ aux_sym_9572 hkj
  have hb : (g.β * sc.T ^ k) ^ j ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ k ≤ (g.β * sc.T) ^ k := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ h_step_10953 (by omega)
    calc (g.β * sc.T ^ k) ^ j ≤ ((g.β * sc.T) ^ k) ^ j := by
          gcongr
      _ = (g.β * sc.T) ^ (k * j) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572) hkj
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := hW
  refine ⟨h1.trans h_step_23329, h2.trans h_step_23329, aux_sym_5406.trans h3, hb.trans h4, hb.trans h5, aux_sym_10106, fun P hP => ?_, h_step_21241⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ j)⁻¹ := inv_anti₀ (by positivity) aux_sym_5406
  gcongr

private theorem finset_eq_lem_87 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {B' : aux_sym_1797 → Box Q} (hB : AuxNs2909 B') :
    aux_sym_9505 w.A.toAuxStruct53 B' = aux_sym_4518 Finset.univ fun α => aux_sym_9505 w.A.toAuxStruct53 fun o => B' o α := by
  obtain ⟨hU, hI⟩ := (aux_iff_lem_1763 (E := fun α o => B' o α)).1 hB
  have h := sum_eq_lem_546 w.A.toAuxStruct53 ⟨(2 : ℚ), by norm_num, by norm_num⟩ hI (fun α => (hU α).1)
    (e := id) Function.injective_id
  refine h.trans ?_
  unfold aux_sym_9833.aux_sym_4646
  refine aux_eq_lem_11186 fun α _ => ?_
  simp [Finset.sum_apply, Pi.single_apply]

theorem zmod_prime_le_lem_3 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)],
      q₀.Prime → (q₀ : ℝ) ≤ sc.T → l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) → m ≤ sc.n →
      (∀ α, (q₀ : ℝ) ^ m * sc.T ^ c ≤ N α) → (∀ α, (N α : ℝ) * sc.T ^ c ≤ Q α) →
      (∀ α, Real.log (Q α) ≤ sc.T / 100) → (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Q α) →
      (Fintype.card σ : ℝ) ≤ 2 →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
    ∀ (x : w.A.M.F) (δ : ℝ), 0 ≤ δ →
      sc.ω.AuxNs6603 (1 / 4) (fun P =>
        ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun ω α => E α ω) →
          (∀ α, aux_sym_297 (fun ω => E α ω ≠ aux_sym_4713 _ (aux_sym_1850 fun o => zmodDef_292 (B' o) (Z o) α) ω) ≤ sc.τ) →
          aux_sym_6129 (w.A.auxDef_6224 P x) (aux_sym_9505 (w.A.res P) B') ≤
            aux_sym_6129 (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (nnrealFinsetIUnionDef g m l L) (E α)) (aux_sym_9505 (w.A.res P) B') + δ) →
      aux_sym_6129 x (aux_sym_9505 w.A.toAuxStruct53 B') ≤ (sc.T ^ c₁)⁻¹ + δ := by
  obtain ⟨cf, h_step_19489⟩ := aux_sym_10207.AuxNs204.zmod_prime_ne_zero_lem_5 hS (c₁ + 1)
  obtain ⟨cF, h_step_20624⟩ := nnreal_le_lem_23 hS
  refine ⟨(c₁ + 10 + cf) * (cF + 1) + 10, ?_⟩
  intro c hc w sc g hR hG σ _ _ m l L q₀ N Q _ _ hq₀ h_step_26731 hK aux_sym_4200 hm h_step_48168 h_step_17581 h_step_6634 h_step_53018 hcard B' Z hU x δ hδ hP
  have hc1 : c₁ + 10 + cf ≤ c := by nlinarith
  have aux_sym_514 : (c₁ + 10 + cf) * cF ≤ c := by nlinarith
  have hc3 : 10 ≤ c := by omega
  have hcf : cf ≤ c := by omega
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hR' := hR
  obtain ⟨⟨he, h_step_37521⟩, hW⟩ := hR'
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hW.2.2.1
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.aux_sym_7409]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.aux_sym_7862 P₀ hP₀).2
  have h_step_29079 : 0 ≤ sc.Y ^ sc.n := pow_nonneg hY _
  have h_step_17208 : ∀ α, (0 : ℝ) < Q α := fun α => by
    have := NeZero.ne (Q α)
    positivity
  have hpc : (0 : ℝ) < sc.T ^ (c₁ + 10 + cf) := by positivity
  have hee' : sc.e ≤ (sc.T ^ (c₁ + 10 + cf))⁻¹ :=
    he.trans (inv_anti₀ hpc (pow_le_pow_right₀ aux_sym_9572 hc1))
  have h_step_1284 : 0 < (sc.T ^ (c₁ + 10 + cf))⁻¹ := inv_pos.2 hpc
  have h_step_38746 : (sc.T ^ (c₁ + 10 + cf))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]
    exact inv_anti₀ aux_sym_4786 (le_self_pow₀ aux_sym_9572 (by omega))
  have h_step_1097 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one aux_sym_4786]
      have := sc.aux_sym_2272
      have : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; exact aux_sym_9572
      linarith
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.aux_sym_1729.le aux_sym_4786.le
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.fld_2523
      _ ≤ sc.e / sc.T := pow_le_of_le_one h0 h1 (by norm_num)
      _ ≤ sc.e := div_le_self sc.aux_sym_1729.le aux_sym_9572
  have h_step_13443 : sc.τ ≤ ((sc.e / sc.T) ^ 4) := sc.fld_2523
  have hτ' : sc.τ ≤ ((sc.T ^ (c₁ + 10 + cf))⁻¹ / sc.T) ^ 4 :=
    h_step_13443.trans (pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le)
      (div_le_div_of_nonneg_right hee' aux_sym_4786.le) 4)
  have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_10381]
  have h_step_46660 : (sc.G / (sc.T ^ (c₁ + 10 + cf))⁻¹) ^ 20 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (div_nonneg h_step_41509 h_step_1284.le)
      (div_le_div_of_nonneg_left h_step_41509 sc.aux_sym_1729 hee') 20) sc.fld_1990
  let sc' : AuxStruct286 := ⟨sc.ω, sc.n, sc.T, (sc.T ^ (c₁ + 10 + cf))⁻¹, sc.τ, sc.G, sc.lo, sc.Y, sc.aux_sym_7862,
    sc.aux_sym_1418, sc.log_fld_46, sc.aux_sym_5686, sc.aux_sym_10381, h_step_1284, h_step_38746, sc.aux_sym_3445, hτ', h_step_46660⟩
  have h_step_6004 : (g.β * sc.T ^ (c₁ + 10 + cf)) ^ cF ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ (c₁ + 10 + cf) ≤ (g.β * sc.T) ^ (c₁ + 10 + cf) := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ h_step_10953 (by omega)
    calc (g.β * sc.T ^ (c₁ + 10 + cf)) ^ cF ≤ ((g.β * sc.T) ^ (c₁ + 10 + cf)) ^ cF := by
          gcongr
      _ = (g.β * sc.T) ^ ((c₁ + 10 + cf) * cF) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ h_step_17974 aux_sym_514
  have h_step_30031 : AuxNs5949 sc.n (nnrealFinsetIUnionDef g m l L) := aux_lem_710 hm (measurable_finset_mem_lem g l L)
  have hon : g.AuxNs4445 (nnrealFinsetIUnionDef g m l L) := aux_lem_29654 (by linarith) hK
  have h_step_22516 : ∀ j μ, nnrealFinsetIUnionDef g m l L j μ ≤ 1 := fun j μ => aux_le_lem_7582 _ _ _ _
  have aux_sym_5952 : ∀ α, Nonempty (w.AuxNs3805 sc' (Q α) (nnrealFinsetIUnionDef g m l L)) := fun α => by
    refine h_step_20624 w sc' g (sc.T ^ (c₁ + 10 + cf)) (le_self_pow₀ aux_sym_9572 (by omega)) le_rfl
      (aux_lem_1977 hW (by omega) aux_sym_514) (h_step_6004.trans hG) ?_ h_step_37521 _ (Q α) h_step_30031 hon h_step_22516 ?_ ?_
    · have h1 : sc.e ≤ ((sc.T ^ (c₁ + 10 + cf)) ^ cF)⁻¹ := by
        refine he.trans (inv_anti₀ (by positivity) ?_)
        rw [← pow_mul]
        exact pow_le_pow_right₀ aux_sym_9572 aux_sym_514
      exact h_step_1097.trans h1
    · exact (mul_le_mul_of_nonneg_left h_step_6004 h_step_29079).trans (h_step_53018 α)
    · rw [← Real.exp_log (h_step_17208 α)]
      exact Real.exp_le_exp.2 (by linarith [h_step_6634 α])
  let J : ∀ α, w.AuxNs3805 sc' (Q α) (nnrealFinsetIUnionDef g m l L) := fun α => (aux_sym_5952 α).some
  have hUp : AuxNs2909 fun ω α => (B' ω α, Z ω α) :=
    hU.comp (aux_lem_18682 (Equiv.arrowProdEquivProdArrow σ (fun α => ZMod (Q α)) (fun α => ZMod (N α))).symm)
  obtain ⟨h_step_36029, h_step_23585⟩ := (aux_iff_lem_1763 (E := fun α ω => (B' ω α, Z ω α))).1 hUp
  have h_step_46137 : ∀ α, AuxNs2909 (aux_sym_352 (fun o => B' o α) (fun o => Z o α)) := h_step_36029
  have h_step_8147 : ∀ α, AuxNs2909 fun o => B' o α := fun α => (aux_sym_3104.1 (h_step_46137 α)).1
  have h_step_45997 : ∀ α, AuxNs2909 fun o => zmodDef_292 (B' o) (Z o) α := fun α => by
    obtain ⟨h1, -, h3⟩ := aux_sym_3104.1 (h_step_46137 α)
    exact (Indep.aux_sym_4519 h1 h3 fun d => Equiv.addRight ((d.val : ZMod (Q α)))).1
  have h_step_55675 : ∀ α, auxDef_10189 (fun o => zmodDef_292 (B' o) (Z o) α) (fun ω => (B' ω α, Z ω α)) := fun α ω ω' h => by
    have h1 : B' ω α = B' ω' α := congrArg Prod.fst h
    have h2 : Z ω α = Z ω' α := congrArg Prod.snd h
    simp only [zmodDef_292, h1, h2]
  have h_step_13230 : AuxNs2909 fun ω α => zmodDef_292 (B' ω) (Z ω) α := aux_lem_13269 hUp h_step_55675 h_step_45997
  have h_step_46249 : Loc B' := (aux_sym_3104.1 hU).1.1
  have aux_sym_8532 : H B' ≤ sc.T := by
    have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    calc H B' ≤ Real.log (Fintype.card (Box Q)) := aux_sym_9833.log_card_le_lem_38 h_step_46249
      _ = ∑ α, Real.log (Q α) := by
          rw [Fintype.card_pi]
          push_cast
          simp only [ZMod.card]
          exact Real.log_prod fun α _ => (h_step_17208 α).ne'
      _ ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_step_6634 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ 2 * (sc.T / 100) := by gcongr
      _ ≤ sc.T := by linarith
  have hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc'.Y ^ sc'.n / Q α) ≤ sc'.τ / 4 := fun α => by
    show (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.τ / 4
    have hD : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
    have hD1 : 100 * g.β ≤ (g.β * sc.T) ^ c := by
      calc 100 * g.β ≤ g.β * sc.T := by nlinarith
        _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h_step_17974 (by omega)
    have h1 : 10 * sc.Y ^ sc.n / Q α ≤ 10 / (g.β * sc.T) ^ c := by
      rw [div_le_div_iff₀ (h_step_17208 α) hD]
      nlinarith [h_step_53018 α]
    have h2 : 10 / (g.β * sc.T) ^ c ≤ g.β⁻¹ / 10 := by
      have aux_sym_989 : (0 : ℝ) < g.β := by linarith
      calc 10 / (g.β * sc.T) ^ c ≤ 10 / (100 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hD1
        _ = g.β⁻¹ / 10 := by field_simp; norm_num
    have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    calc (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ Fintype.card σ * (10 / (g.β * sc.T) ^ c) :=
          mul_le_mul_of_nonneg_left h1 hc0
      _ ≤ 2 * (10 / (g.β * sc.T) ^ c) := by gcongr
      _ ≤ 2 * (g.β⁻¹ / 10) := by gcongr
      _ ≤ sc.τ / 4 := by
          have : 0 ≤ g.β⁻¹ := inv_nonneg.2 (by linarith)
          linarith
  have h_step_16745 : 10 * (Fintype.card σ : ℝ) ≤ sc'.T := by
    show 10 * (Fintype.card σ : ℝ) ≤ sc.T
    linarith
  have key := aux_sym_10207.AuxNs204.card_le_of_zmod_nnreal_lem_7 w (sc := sc') (q := Q) (s := fun _ => nnrealFinsetIUnionDef g m l L) J
    (B := fun α ω => zmodDef_292 (B' ω) (Z ω) α) h_step_13230 hq h_step_16745 h_step_46249 aux_sym_8532 x zero_le_one hδ
    (by simp only [one_mul]; exact hP)
  have hfα : ∀ α, aux_sym_6129 ((J α).Y fun o => zmodDef_292 (B' o) (Z o) α) (aux_sym_9505 w.A.toAuxStruct53 fun o => B' o α) ≤
      (sc.T ^ (c₁ + 1))⁻¹ := fun α => by
    have heq : (fun o => zmodDef_292 (B' o) (Z o) α) = aux_sym_76 (fun o => B' o α) (aux_sym_1850 fun o => Z o α) := by
      funext o
      simp [zmodDef_292, aux_sym_76, aux_sym_1850]
    rw [heq]
    have h_step_5876 : AuxNs1240 cf sc' g :=
      ⟨⟨inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)), h_step_37521⟩, aux_sym_4585.aux_lem_21635 hW aux_sym_9572 hcf⟩
    refine h_step_19489 w sc' g h_step_5876 ((pow_le_pow_right₀ h_step_17974 hcf).trans hG) q₀ hq₀ h_step_26731 l L hK aux_sym_4200 _ m hm
        (aux_lem_710 le_rfl (measurable_finset_mem_lem g l L)) h_step_22516 hon finset_ne_zero_lem_2 (N α) ?_ (Q α) ?_ ?_ (J α) _ _
        (h_step_46137 α)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 hcf) (by positivity)) (h_step_48168 α)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by omega)) (Nat.cast_nonneg _))
        (h_step_17581 α)
    · linarith [h_step_6634 α]
  have h_step_5568 : AuxNs2909 B' := (aux_sym_3104.1 hU).1
  have h_step_20499 : aux_sym_6129 (w.nnrealFinsetDef J fun α ω => zmodDef_292 (B' ω) (Z ω) α) (aux_sym_9505 w.A.toAuxStruct53 B') ≤
      Fintype.card σ * (sc.T ^ (c₁ + 1))⁻¹ := by
    have hx : ∀ α, ((J α).Y fun o => zmodDef_292 (B' o) (Z o) α).aux_sym_181 = 0 ∧
        aux_sym_34 (fun ω => (B' ω α, Z ω α)) ((J α).Y fun o => zmodDef_292 (B' o) (Z o) α) := fun α =>
      ⟨(J α).toAuxStruct96.mean _ (h_step_45997 α), ((J α).toAuxStruct96.fix _ (h_step_45997 α)).mono (h_step_55675 α)⟩
    have hy : ∀ α, (aux_sym_9505 w.A.toAuxStruct53 fun o => B' o α).aux_sym_181 = 0 ∧
        aux_sym_34 (fun ω => (B' ω α, Z ω α)) (aux_sym_9505 w.A.toAuxStruct53 fun o => B' o α) := fun α =>
      ⟨aux_sym_9833.aux_eq_zero_lem_1234 _ (h_step_8147 α).1, (aux_sym_9660 (h_step_8147 α).1).mono fun ω ω' h => congrArg Prod.fst h⟩
    have hreg := (aux_sym_9833.aux_sym_2044 h_step_23585 hx hy).2.2
    show aux_sym_6129 (aux_sym_4518 Finset.univ fun α => (J α).Y fun o => zmodDef_292 (B' o) (Z o) α) (aux_sym_9505 w.A.toAuxStruct53 B') ≤ _
    rw [finset_eq_lem_87 (w := w) h_step_5568, hreg]
    calc ∑ α, aux_sym_6129 ((J α).Y fun o => zmodDef_292 (B' o) (Z o) α) (aux_sym_9505 w.A.toAuxStruct53 fun o => B' o α)
        ≤ ∑ _α : σ, (sc.T ^ (c₁ + 1))⁻¹ := Finset.sum_le_sum fun α _ => hfα α
      _ = _ := by simp
  have hu : 0 < (sc.T ^ c₁)⁻¹ := by positivity
  have hA : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ / 100 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) hu.le
  have hB : (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T ≤ (sc.T ^ c₁)⁻¹ / 10000 := by
    have h1 : (sc.T ^ (c₁ + 10 + cf))⁻¹ ≤ (sc.T ^ (c₁ + 3))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))
    have h2 : (sc.T ^ (c₁ + 3))⁻¹ * sc.T = (sc.T ^ c₁)⁻¹ / sc.T ^ 2 := by
      field_simp
      ring
    have h3 : (sc.T ^ c₁)⁻¹ / sc.T ^ 2 ≤ (sc.T ^ c₁)⁻¹ / 10000 :=
      div_le_div_of_nonneg_left hu.le (by norm_num) (by nlinarith)
    calc (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T ≤ (sc.T ^ (c₁ + 3))⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_right h1 aux_sym_4786.le
      _ = _ := h2
      _ ≤ _ := h3
  have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_step_35281 : 1 * aux_sym_6129 (w.nnrealFinsetDef J fun α ω => zmodDef_292 (B' ω) (Z ω) α) (aux_sym_9505 w.A.toAuxStruct53 B') ≤
      2 * ((sc.T ^ c₁)⁻¹ / 100) := by
    rw [one_mul]
    refine h_step_20499.trans ?_
    have h0 : (0 : ℝ) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by positivity
    calc (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 1))⁻¹ ≤ 2 * (sc.T ^ (c₁ + 1))⁻¹ := by gcongr
      _ ≤ 2 * ((sc.T ^ c₁)⁻¹ / 100) := by gcongr
  have h_step_1806 : 1000 * 1 * sc'.e * sc'.T * Fintype.card σ ≤ 1000 * ((sc.T ^ c₁)⁻¹ / 10000) * 2 := by
    show 1000 * 1 * (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T * Fintype.card σ ≤ _
    have h0 : 0 ≤ (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T := by positivity
    calc 1000 * 1 * (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T * Fintype.card σ =
          1000 * ((sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T) * Fintype.card σ := by ring
      _ ≤ 1000 * ((sc.T ^ c₁)⁻¹ / 10000) * 2 := by gcongr
  refine key.trans ((add_le_add (add_le_add h_step_35281 (le_refl δ)) h_step_1806).trans ?_)
  linarith

end aux_sym_10207.AuxNs124.AuxNs4137
