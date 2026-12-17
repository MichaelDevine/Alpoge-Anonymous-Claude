module
public import Proofs.Measure.MeasurableMeasureZmod41
public import Proofs.Measure.MeasurableMeasurePrime9
public import Proofs.Measure.MeasurableMeasureNnreal3
public import Proofs.Measure.MeasureMatrixZmod25
public import Proofs.Measure.MeasurableMeasureZmod17
public import Proofs.LinearMap.LinearMapZmodFilterIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs5876

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem aux_le_lem_8883 (L : NnrealStruct2 p n) {aux_sym_5046 : aux_decl_584 r}
    (h_step_29218 : ∀ i j μ, μ ∈ auxDef_1974 L.a → nnrealIndicatorDef_4 r L.a L.b L.c i j μ ≤ aux_sym_5046 i j μ) :
    ∀ i j, ∀ μ ∈ aux_decl_165 p, nnrealIndicatorDef_4 r L.a L.b L.c i j μ ≤ indicatorDef_2 (auxDef_1974 L.a) aux_sym_5046 i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ auxDef_1974 (L.a : ℝ)
  · simpa [indicatorDef_2, Set.indicator_of_mem hμ] using h_step_29218 i j μ hμ
  · simp [nnrealIndicatorDef_4, Set.indicator_apply, hμ]

theorem aux_ne_zero_lem_538 (L : NnrealStruct2 p n) {B : Set ℝ} (hB : measurableDef L B) {j : ℕ} {μ : ℝ} (h_step_12300 : μ ∉ auxDef_1974 L.a)
    (hμB : μ ∈ B) (hj : j < L.aux_sym_7644) : L.c 0 μ ≠ 0 := by
  intro h0
  have hb : L.b 0 μ = 1 := by rw [hB.2 0 μ h_step_12300, if_pos ⟨by omega, hμB⟩]
  have h := L.fld_2702 0 μ
  rw [hb, h0] at h
  exact absurd h (not_le.2 (zero_lt_one.trans_le le_self_add))

theorem aux_le_lem_3644 (L : NnrealStruct2 p n) {B : Set ℝ} (hB : measurableDef L B) {aux_sym_5046 : aux_decl_584 r}
    (h_step_22929 : ∀ i j μ, μ ∉ auxDef_1974 L.a → aux_sym_5046 i j μ = aux_sym_5046 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_step_6444 : ∀ j μ, μ ∉ auxDef_1974 L.a → j < L.aux_sym_7644 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ aux_sym_5046 0 j μ)
    (e : ℕ) : ∀ i j, ∀ μ ∈ aux_decl_165 p, nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ ≤ indicatorDef_2 (auxDef_12375 L.a B e) aux_sym_5046 i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ auxDef_12375 (L.a : ℝ) B e
  · have hμB : μ ∈ B := hμ.1.1
    have h_step_12300 : μ ∉ auxDef_1974 (L.a : ℝ) := hμ.1.2
    have hlt : |(L.a : ℝ) - e * μ| < μ / 3 := hμ.2
    have hpos : 0 < μ := by linarith [abs_nonneg ((L.a : ℝ) - e * μ)]
    simp only [nnrealIndicatorDef_2, indicatorDef_2, Set.indicator_of_mem hμ]
    split_ifs with hj
    · rw [Real.toNNReal_le_iff_le_coe, h_step_22929 i j μ h_step_12300]
      have hM := h_step_6444 j μ h_step_12300 hj (aux_ne_zero_lem_538 L hB h_step_12300 hμB hj)
      have hg0 : 0 ≤ aux_sym_8722 L.a e μ := le_max_left _ _
      have h_step_16997 : aux_sym_8722 L.a e μ ≤ μ :=
        max_le hpos.le (by linarith [abs_nonneg ((L.a : ℝ) - e * μ)])
      have h_step_40165 : AuxNs829.aux_sym_7793 r i ≤ r / 2 := by
        simp only [AuxNs829.aux_sym_7793]
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hgr : aux_sym_8722 L.a e μ * AuxNs829.aux_sym_7793 r i ≤ μ * r / 2 := by
        calc aux_sym_8722 L.a e μ * AuxNs829.aux_sym_7793 r i ≤ aux_sym_8722 L.a e μ * (r / 2) := mul_le_mul_of_nonneg_left h_step_40165 hg0
          _ ≤ μ * (r / 2) := mul_le_mul_of_nonneg_right h_step_16997 (by positivity)
          _ = μ * r / 2 := by ring
      have h1 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) ≤ 3 * L.a * (c₀ + r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hc₀ j μ]) (by positivity)
      linarith
    · exact zero_le
  · simp [nnrealIndicatorDef_2, Set.indicator_apply, hμ]

theorem aux_le_lem_10332 (L : NnrealStruct2 p n) {B : Set ℝ} {aux_sym_5046 : aux_decl_584 r}
    (h_step_22929 : ∀ i j μ, μ ∉ auxDef_1974 L.a → aux_sym_5046 i j μ = aux_sym_5046 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_step_6444 : ∀ j μ, μ ∉ auxDef_1974 L.a → j < L.aux_sym_7644 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ aux_sym_5046 0 j μ) :
    ∀ i j, ∀ μ ∈ aux_decl_165 p, nnrealIndicatorDef_8 r L.a L.lo L.b L.c B i j μ ≤ indicatorDef_2 (iUnionDef_2 L.a L.lo B) aux_sym_5046 i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ iUnionDef_2 (L.a : ℝ) L.lo B
  · have h_step_12300 : μ ∉ auxDef_1974 (L.a : ℝ) := fun h => hμ (Set.mem_union_left _ h)
    simp only [nnrealIndicatorDef_8, indicatorDef_2, Set.indicator_of_mem hμ]
    have aux_sym_989 : ∀ {m}, L.c m μ = 0 → L.b m μ = 0 := fun {m} h =>
      le_antisymm ((le_self_add.trans (L.fld_2702 m μ)).trans_eq h) zero_le
    by_cases hc : L.c 0 μ = 0
    · have hanti : L.c j μ ≤ L.c 0 μ :=
        antitone_nat_of_succ_le (f := fun m => L.c m μ) (fun m => L.fld_1563.2.2.1 m μ) (Nat.zero_le j)
      have hcj : L.c j μ = 0 := le_antisymm (hanti.trans_eq hc) zero_le
      simp [hcj, aux_sym_989 hcj]
    · by_cases hj : j < L.aux_sym_7644
      · rw [Real.toNNReal_le_iff_le_coe, h_step_22929 i j μ h_step_12300]
        have hM := h_step_6444 j μ h_step_12300 hj hc
        have hpos : 0 < μ := by linarith [L.fld_1020, (L.fld_2915 0 μ hc).1]
        have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.fld_1478 j μ
        have aux_sym_9763 : (r : ℝ) * L.b j μ ≤ r := mul_le_of_le_one_right (Nat.cast_nonneg r) hb1
        have h1 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * L.b j μ / 2) ≤ 3 * L.a * (c₀ + r / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hc₀ j μ]) (by positivity)
        have h2 : 0 ≤ μ * r / 2 := by positivity
        linarith
      · have hcj : L.c j μ = 0 := by rw [L.fld_1563.2.2.2 j (by omega)]; rfl
        simp [hcj, aux_sym_989 hcj]
  · simp [nnrealIndicatorDef_8, Set.indicator_apply, hμ]

end aux_sym_10207.AuxNs4689.AuxNs5876

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_10207.AuxNs4689

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem of_zmod_finset_lem_8 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : NnrealStruct2 p n)
    {N : Finset (OnePoint (ZMod p))} {Z₁ : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (h_step_50207 : AuxNs2909 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : measurableDef L B) {aux_sym_5046 : aux_decl_584 r}
    (h_step_13727 : auxDef_3059 n aux_sym_5046) (h_step_29218 : ∀ i j μ, μ ∈ auxDef_1974 L.a → nnrealIndicatorDef_4 r L.a L.b L.c i j μ ≤ aux_sym_5046 i j μ)
    (h_step_22929 : ∀ i j μ, μ ∉ auxDef_1974 L.a → aux_sym_5046 i j μ = aux_sym_5046 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_step_6444 : ∀ j μ, μ ∉ auxDef_1974 L.a → j < L.aux_sym_7644 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ aux_sym_5046 0 j μ)
    (s : AuxNs269) (u : ℕ → AuxNs269) :
    (zmodDef_156 S L B Z s u ⊞₂ aux_sym_312 p N (fun _ => (0 : W.M.F)) (s.aux_sym_205 p)) ⊞₂ zmodDef_159 S n aux_sym_5046 Z₁ s =
      (zmodDef_156 S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ aux_sym_312 p N (fun _ => (0 : W.M.F)) (s.aux_sym_205 p)) ⊞₂ zmodDef_159 S n aux_sym_5046 Z₁ s := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have aux_sym_6184 : MeasurableSet B := hB.1
  have hZ' : AuxNs2909 fun ω => (Z ω + Z₁ ω, Z₁ ω) := AuxNs1767.aux_lem_15142 (A := Z) (B := Z₁) h_step_50207
  have aux_sym_8976 : ∀ e ∈ finsetDef_406 L.a L.lo,
      zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e) ⊞₂ zmodDef_159 S n (AuxNs5876.indicatorDef_2 (auxDef_12375 L.a B e) aux_sym_5046) Z₁ (u e) =
        zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) (fun ω => Z ω + Z₁ ω) (u e) ⊞₂
          zmodDef_159 S n (AuxNs5876.indicatorDef_2 (auxDef_12375 L.a B e) aux_sym_5046) Z₁ (u e) := fun e _ =>
    AuxNs5876.eq_of_zmod_lem_274 S (AuxNs4331.of_measurable_lem_25 L aux_sym_6184 e)
      (AuxNs5876.of_measurable_lem_37 (AuxNs5876.measurable_lem_78 aux_sym_6184 e) h_step_13727)
      (AuxNs5876.aux_le_lem_3644 L hB h_step_22929 hc₀ h_step_6444 e) h_step_50207 (u e)
  rw [AuxNs5099.aux_eq_zero_lem_2115, aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_sym_4274,
    AuxNs5876.of_zmod_lem_98 S hW hn L hB h_step_13727 h_step_22929 h_step_50207 s u,
    AuxNs5876.of_zmod_lem_98 S hW hn L hB h_step_13727 h_step_22929 hZ' s u,
    AuxNs5876.eq_of_zmod_lem_274 S (AuxNs4331.aux_lem_10648 L)
      (AuxNs5876.of_measurable_lem_37 (AuxNs5876.measurable_lem_5 _) h_step_13727) (AuxNs5876.aux_le_lem_8883 L h_step_29218) h_step_50207 s,
    AuxNs5876.eq_of_zmod_lem_274 S (AuxNs4331.of_measurable_lem_18 L aux_sym_6184)
      (AuxNs5876.of_measurable_lem_37 (AuxNs5876.measurable_lem_48 aux_sym_6184) h_step_13727)
      (AuxNs5876.aux_le_lem_10332 L h_step_22929 hc₀ h_step_6444) h_step_50207 s,
    aux_eq_lem_11186 aux_sym_8976]

end aux_sym_10207.AuxNs4689
