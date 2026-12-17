module
public import Proofs.Measure.MeasurableMeasureZmod54
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureFilterNnreal14
public import Proofs.Measure.MeasureZmodPrimeEq82

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.MeasurableMeasureNs101
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

theorem measurable_lem_170 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (aux_sym_9676 U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem aux_sym_2097 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) (μ : ℝ) : aux_sym_9676 U μ ≤ (p : ℝ≥0) := by
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    simp only [aux_sym_9676, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    push_cast
    linarith
  · simp [aux_sym_9676, hμ]

omit [Fact p.Prime] in
theorem aux_eq_lem_9078 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) : aux_sym_9833.aux_sym_23 p (aux_sym_9676 U) = aux_sym_9676 U := by
  funext μ
  by_cases h : μ ∈ aux_decl_165 p
  · simp [aux_sym_9833.aux_sym_23, h]
  · have hμ : μ ∉ U := fun hμ => h (hUI hμ)
    simp [aux_sym_9833.aux_sym_23, h, aux_sym_9676, hμ]

theorem le_of_nnreal_lem_100 {c : ℝ≥0} (hc : c ≤ 1) (g : ℝ → ℝ≥0) (μ : ℝ) : (c • g) μ ≤ g μ := by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left zero_le hc

theorem aux_lem_26925 : AuxNs5949 n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem of_nnreal_lem_244 {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB i μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd i μ
  · simp [hz i hi]

theorem of_nnreal_lem_191 {a b : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) : AuxNs5949 n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.add_apply]
    exact add_le_add (hB i μ) (hB' i μ)
  · simp only [Pi.add_apply]
    exact add_le_add (hd i μ) (hd' i μ)
  · simp [hz i hi, hz' i hi]

theorem sum_mem_of_nnreal_finset_lem_8 {κ : Type} (t : Finset κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ t, AuxNs5949 n (a i)) :
    AuxNs5949 n (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (aux_lem_26925 (n := n))
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact of_nnreal_lem_191 (ha i (Finset.mem_insert_self i t)) (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

omit [Fact p.Prime] in
theorem aux_lem_15404 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {j : ℕ} (hj : j ≤ n) :
    AuxNs5949 n (auxDef_5939 j (aux_sym_9676 U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold auxDef_5939
    split_ifs
    · exact measurable_lem_170 hU
    · exact measurable_const
  · unfold auxDef_5939
    split_ifs
    · exact aux_sym_2097 hUI μ
    · simp
  · unfold auxDef_5939
    split_ifs <;> first | omega | simp
  · unfold auxDef_5939
    simp only [show ¬ i < j by omega, ↓reduceIte]

omit [Fact p.Prime] in
theorem of_measurable_nnreal_lem_4 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} : AuxNs5949 n (nnrealDef_63 U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold nnrealDef_63
    split_ifs
    · exact measurable_lem_170 hU
    · exact (measurable_lem_170 hU).const_smul _
    · exact measurable_const
  · unfold nnrealDef_63
    split_ifs
    · exact aux_sym_2097 hUI μ
    · exact (le_of_nnreal_lem_100 tsub_le_self _ μ).trans (aux_sym_2097 hUI μ)
    · simp
  · unfold nnrealDef_63
    split_ifs <;> first | omega | exact le_rfl | exact le_of_nnreal_lem_100 tsub_le_self _ μ | simp
  · unfold nnrealDef_63
    simp only [show ¬ i < m by omega, show i ≠ m by omega, ↓reduceIte]

omit [Fact p.Prime] in
theorem of_measurable_nnreal_lem_18 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} (hε : ε ≤ 1) : AuxNs5949 n (nnrealDef_76 U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold nnrealDef_76
    split_ifs
    · exact measurable_lem_170 hU
    · exact (measurable_lem_170 hU).const_smul _
    · exact measurable_const
  · unfold nnrealDef_76
    split_ifs
    · exact aux_sym_2097 hUI μ
    · exact (le_of_nnreal_lem_100 hε _ μ).trans (aux_sym_2097 hUI μ)
    · simp
  · unfold nnrealDef_76
    split_ifs <;> first | omega | exact le_rfl | exact le_of_nnreal_lem_100 hε _ μ | simp
  · unfold nnrealDef_76
    simp only [show ¬ i < m by omega, show i ≠ m by omega, ↓reduceIte]

theorem aux_le_lem_3543 {U : Set ℝ} {m : ℕ} {ε : ℝ≥0} (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) :
    nnrealDef_76 U m ε i μ ≤ nnrealDef_63 U m ε i μ := by
  unfold nnrealDef_76 nnrealDef_63
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

theorem aux_mem_lem_868 {X σ : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {𝒦 : Set X} (h : AuxNs938 𝒦)
    (s : Finset σ) (u : σ → X) (hu : ∀ i ∈ s, u i ∈ 𝒦) : aux_sym_4518 s u ∈ 𝒦 := by
  unfold aux_sym_4518
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => exact fun _ => h.zero
    | cons a l ih =>
      intro hl
      exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem sum_le_of_finset_lem_48 {X σ : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (z : X) (s : Finset σ)
    (u : σ → X) : ∑ i ∈ s, aux_sym_6129 z (u i) ≤ aux_sym_6129 z (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  have key : ∀ l : List σ, (l.map fun i => aux_sym_6129 z (u i)).sum ≤ aux_sym_6129 z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      linarith [aux_lem_27896 z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]
  rw [← Finset.sum_map_toList]
  exact key _

theorem nnreal_mem_of_zmod_lem (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧
      ∀ a c : ℕ → ℝ → ℝ≥0, AuxNs5949 n a → AuxNs5949 n c → zmodNnrealDef_14 S n a c E₁ E₂ s ∈ ℒ := by
  obtain ⟨ℒ, h_step_50765, hG, -⟩ := AuxNs2241.aux_lem_4759 S (aux_lem_14401 (p := p) hE s).1
  have hpf : ∀ a : ℕ → ℝ → ℝ≥0, AuxNs5949 n a → ∀ m, aux_sym_8188 p (aux_sym_9833.aux_sym_23 p (a m - a (m + 1))) := by
    intro a ha m
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
    refine ⟨⟨((hm m).sub (hm (m + 1))).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩, fun μ hμ => ?_⟩
    · rintro _ ⟨μ, -, rfl⟩
      by_cases h : μ ∈ aux_decl_165 p
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem h]
        exact tsub_le_self.trans (hB m μ)
      · simp [aux_sym_9833.aux_sym_23, h]
    · simp [aux_sym_9833.aux_sym_23, hμ]
  refine ⟨ℒ, h_step_50765, fun a c ha hc => ?_⟩
  simp only [zmodNnrealDef_14, aux_sym_5829]
  exact h_step_50765.box _ (aux_mem_lem_868 h_step_50765 _ _ fun m hm => (hG (hpf a ha m) (Finset.mem_range.1 hm)).1) _
    (aux_mem_lem_868 h_step_50765 _ _ fun m hm => (hG (hpf c hc m) (Finset.mem_range.1 hm)).2)

theorem eq_of_zmod_nnreal_lem_53 {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (t : ℝ≥0) (s : OnePoint (ZMod p)) : zmodNnrealDef_14 S n (t • a) (t • c) E₁ E₂ s = t • zmodNnrealDef_14 S n a c E₁ E₂ s := by
  have hl := (aux_lem_14401 (p := p) hE s).1
  simp only [zmodNnrealDef_14, aux_sym_5829]
  rw [aux_lem_17964 S ha t hl.aux_decl_90, aux_lem_17964 S hc t hl.snd, aux_sym_7451]

theorem eq_zero_of_zmod_lem_4 (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) : zmodNnrealDef_14 S n 0 0 E₁ E₂ s = 0 := by
  have hl := (aux_lem_14401 (p := p) hE s).1
  simp only [zmodNnrealDef_14, aux_sym_5829]
  rw [aux_eq_zero_lem_1251 S hl.aux_decl_90, aux_eq_zero_lem_1251 S hl.snd, aux_sym_4274]

theorem sum_mem_of_zmod_nnreal_lem {κ : Type} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) (t : Finset κ)
    (w : κ → ℝ≥0) (a c : κ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ t, AuxNs5949 n (a i)) (hc : ∀ i ∈ t, AuxNs5949 n (c i)) :
    aux_sym_4518 t (fun i => w i • zmodNnrealDef_14 S n (a i) (c i) E₁ E₂ s) =
      zmodNnrealDef_14 S n (∑ i ∈ t, w i • a i) (∑ i ∈ t, w i • c i) E₁ E₂ s := by
  classical
  obtain ⟨ℒ, h_step_50765, hmem⟩ := nnreal_mem_of_zmod_lem S hE s
  induction t using Finset.induction_on with
  | empty => simp [eq_zero_of_zmod_lem_4 S hE s]
  | insert i t hi ih =>
    have ha' : ∀ j ∈ t, AuxNs5949 n (a j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hc' : ∀ j ∈ t, AuxNs5949 n (c j) := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self i t)
    have hci := hc i (Finset.mem_insert_self i t)
    rw [aux_sym_7945.AuxNs3828.aux_lem_218 ⟨ℒ, h_step_50765, fun j hj => h_step_50765.smul _ _ (hmem _ _ (ha j hj) (hc j hj))⟩ hi,
      ih ha' hc', Finset.sum_insert hi, Finset.sum_insert hi,
      eq_of_zmod_lem_200 S (of_nnreal_lem_244 hai _) (sum_mem_of_nnreal_finset_lem_8 t fun j hj => of_nnreal_lem_244 (ha' j hj) _)
        (of_nnreal_lem_244 hci _) (sum_mem_of_nnreal_finset_lem_8 t fun j hj => of_nnreal_lem_244 (hc' j hj) _) hE s,
      eq_of_zmod_nnreal_lem_53 S hai hci hE]

theorem aux_eq_lem_2898 {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M M' : aux_sym_3844.{0} K}
    (φ : M.toAuxStruct26.Hom M'.toAuxStruct26) (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (ξ η : AuxNs4528 Λ M) :
    AuxNs4528.hom φ hφ (ξ ⊞₂ η) = AuxNs4528.hom φ hφ ξ ⊞₂ AuxNs4528.hom φ hφ η :=
  aux_sym_6440.aux_eq_lem_7921 _ _ _ (aux_sym_8690.aux_eq_lem_10960 φ hφ) ξ η

theorem aux_lem_5346 {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M M' : aux_sym_3844.{0} K}
    (φ : M.toAuxStruct26.Hom M'.toAuxStruct26) (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (t : ℝ≥0)
    (ξ : AuxNs4528 Λ M) : AuxNs4528.hom φ hφ (t • ξ) = t • AuxNs4528.hom φ hφ ξ :=
  aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ t ξ

theorem eq_of_finset_lem_33 {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M M' : aux_sym_3844.{0} K}
    (φ : M.toAuxStruct26.Hom M'.toAuxStruct26) (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) {σ : Type}
    (s : Finset σ) (u : σ → AuxNs4528 Λ M) : AuxNs4528.hom φ hφ (aux_sym_4518 s u) = aux_sym_4518 s fun i => AuxNs4528.hom φ hφ (u i) := by
  unfold aux_sym_4518
  have key : ∀ l : List σ,
      AuxNs4528.hom φ hφ ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => AuxNs4528.hom φ hφ (u i)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => exact aux_sym_6440.aux_eq_zero_lem_473 _ _ _
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [aux_eq_lem_2898, ih]
  exact key _

omit [Fact p.Prime] in
theorem eq_of_nnreal_lem_120 (c : ℝ≥0) (g : ℝ → ℝ≥0) : aux_sym_9833.aux_sym_23 p (c • g) = c • aux_sym_9833.aux_sym_23 p g := by
  funext μ
  by_cases h : μ ∈ aux_decl_165 p <;> simp [aux_sym_9833.aux_sym_23, h]

theorem eq_of_nnreal_lem_230 (c d : ℝ≥0) (g g' : ℝ → ℝ≥0) : integralPrimeNnrealDef p (c • g) (d • g') = c * d * integralPrimeNnrealDef p g g' := by
  simp only [integralPrimeNnrealDef, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem finset_sum_of_nnreal_lem (α β : ℕ → ℝ≥0) (g g' : ℝ → ℝ≥0) :
    aux_decl_156 p n (fun k => α k • g) (fun k => β k • g') =
      (∑ k ∈ Finset.range n, (α k : ℝ) * β k) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p g) (aux_sym_9833.aux_sym_23 p g') := by
  simp only [aux_decl_156, eq_of_nnreal_lem_120, eq_of_nnreal_lem_230, Finset.sum_mul]

theorem finset_sum_eq_of_nnreal_lem_4 (a : ℕ → ℝ → ℝ≥0) (β : ℕ → ℝ≥0) (g : ℝ → ℝ≥0) :
    aux_decl_156 p n a (fun k => β k • g) = ∑ k ∈ Finset.range n, (β k : ℝ) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a k)) (aux_sym_9833.aux_sym_23 p g) := by
  simp only [aux_decl_156, eq_of_nnreal_lem_120]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := eq_of_nnreal_lem_230 (p := p) 1 (β k) (aux_sym_9833.aux_sym_23 p (a k)) (aux_sym_9833.aux_sym_23 p g)
  simpa using h

theorem aux_eq_zero_lem_1485 {U U' : Set ℝ} (h : Disjoint U U') : integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U') = 0 := by
  have h0 : ∀ μ, (aux_sym_9676 U μ : ℝ) * aux_sym_9676 U' μ = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · have hμ' : μ ∉ U' := Set.disjoint_left.1 h hμ
      simp [aux_sym_9676, hμ']
    · simp [aux_sym_9676, hμ]
  simp [integralPrimeNnrealDef, h0]

omit [Fact p.Prime] in
theorem nnreal_lt_lem_16 (j : ℕ) (g : ℝ → ℝ≥0) :
    auxDef_5939 j g = fun k => (if k < j then (1 : ℝ≥0) else 0) • g := by
  funext k
  unfold auxDef_5939
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem nnreal_lt_lem_29 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    nnrealDef_63 U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then 1 - ε else 0) • aux_sym_9676 U := by
  funext k
  unfold nnrealDef_63
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem nnreal_lt_lem_2 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    nnrealDef_76 U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then ε else 0) • aux_sym_9676 U := by
  funext k
  unfold nnrealDef_76
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem sum_eq_lem_180 {α : Type} (t : Finset α) (f : α → α → ℝ) (A B : ℝ) (hA : ∀ v ∈ t, f v v = A)
    (hB : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → f v w = B) :
    ∑ v ∈ t, ∑ w ∈ t, f v w = t.card * A + t.card * (t.card - 1) * B := by
  classical
  have h : ∀ v ∈ t, ∑ w ∈ t, f v w = A + (t.card - 1) * B := by
    intro v aux_sym_6589
    have h1 : 1 ≤ t.card := Finset.card_pos.2 ⟨v, aux_sym_6589⟩
    rw [← Finset.add_sum_erase t _ aux_sym_6589, hA v aux_sym_6589,
      Finset.sum_congr rfl fun w hw => hB v aux_sym_6589 w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm,
      Finset.sum_const, Finset.card_erase_of_mem aux_sym_6589, nsmul_eq_mul]
    push_cast [h1]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  ring

end aux_sym_9833.MeasurableMeasureNs101
