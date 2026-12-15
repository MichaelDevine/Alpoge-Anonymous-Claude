import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart2

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open scoped NNReal

namespace CombinatoricsGraphNs1070

variable {T : Arithmetic2.WittSubspaceNs848} {s : CoreArithmeticNs3364} {m : ℕ}

theorem combinatorics_graph_le_lem_2544 : (1 : ℝ≥0) / 2 ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem abs_exists_lem_98 (β β' : G.WittSubspaceNs122 T.dep) : (Pi.single β (1 : ℝ≥0) : G.WittSubspaceNs122 T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | coeff_ne_zero_of_val_lem
  · simp
  · simp [coeff_ne_zero_of_val_lem]

theorem core_arithmetic_ne_zero_lem_424 (h : T.MatrixLinearNs126) (l : T.ι) : ∃ β : G.WittSubspaceNs122 T.dep, G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

theorem card_le_lem_664 (h : T.MatrixLinearNs126) : Fintype.card (G.WittSubspaceNs122 T.dep) ≤ T.k ^ 2 := by
  have hinj : Fintype.card (G.WittSubspaceNs122 T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
    Fintype.card_le_of_injective
      (fun β : G.WittSubspaceNs122 T.dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h.dep _).2⟩ : Fin T.n))) (by
        intro a b e
        simp only [Prod.mk.injEq, Fin.mk.injEq] at e
        exact Subtype.ext (Prod.ext e.1 e.2))
  rw [Fintype.card_prod, Fintype.card_fin] at hinj
  rw [sq]
  exact hinj.trans (Nat.mul_le_mul h.card.1 h.card.2.1)

theorem core_arithmetic_le_lem_2048 (h : T.MatrixLinearNs126) (U : Finset T.ι) : G.absDef T.dep U ≤ T.k ^ 2 := by
  unfold G.absDef
  exact (Finset.card_le_univ _).trans (card_le_lem_664 h)

theorem matrix_linear_le_lem_14 (h : MatrixLinearNs104 T s m) : (1 : ℝ) ≤ m := by
  have : 1 ≤ m := (Nat.succ_le_of_lt h.wf.card.2.2).trans h.k
  exact_mod_cast this

theorem core_arithmetic_le_lem_5402 (h : MatrixLinearNs104 T s m) : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
  have h1 := matrix_linear_le_lem_14 h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m + 1))]

theorem abs_le_lem_1392 (h : MatrixLinearNs104 T s m) : |s.A| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := matrix_linear_le_lem_14 h
  have h3 := core_arithmetic_le_lem_5402 h
  have hA := h.A
  have h_ne_zero_hyp_1368 := s.combinatorics_graph_lt_lem_578
  rw [abs_le]; constructor <;> linarith

theorem abs_le_lem_1414 (h : MatrixLinearNs104 T s m) : |s.A + s.ε * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := matrix_linear_le_lem_14 h
  have h3 := core_arithmetic_le_lem_5402 h
  have hA := h.A
  have h_ne_zero_hyp_1368 := s.combinatorics_graph_lt_lem_578
  have h_step_hyp_8092 : s.ε * s.N ≤ 1 * s.N := mul_le_mul_of_nonneg_right h.e s.convex_measure_le_lem_744.le
  have hN := h.N
  have h_lt_hyp_2142 : 0 < s.ε * s.N := mul_pos s.ε_pos s.convex_measure_le_lem_744
  rw [abs_le]; constructor <;> linarith

theorem abs_le_lem_1422 (h : MatrixLinearNs104 T s m) {γ : ℝ} (h_le_hyp_8336 : 0 ≤ γ) (hγ : γ ≤ m) : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := matrix_linear_le_lem_14 h
  have h3 := core_arithmetic_le_lem_5402 h
  have hle : γ * s.N ≤ γ := mul_le_of_le_one_right h_le_hyp_8336 h.N
  have h0 : 0 ≤ γ * s.N := mul_nonneg h_le_hyp_8336 s.convex_measure_le_lem_744.le
  rw [abs_le]; constructor <;> linarith

theorem abs_le_lem_212 (h : MatrixLinearNs104 T s m) (U : Finset T.ι) {θ : ℝ} (h_ne_zero_hyp_2022 : 0 ≤ θ) (hθ : θ ≤ m) :
    |(G.absDef T.dep U : ℝ) * s.A - θ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := matrix_linear_le_lem_14 h
  have h3 := core_arithmetic_le_lem_5402 h
  have hnb : (G.absDef T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : G.absDef T.dep U ≤ m ^ 2 := (core_arithmetic_le_lem_2048 h.wf U).trans (Nat.pow_le_pow_left h.k 2)
    exact_mod_cast this
  have hA := h.A
  have h_ne_zero_hyp_1368 := s.combinatorics_graph_lt_lem_578
  have h_le_hyp_12412 : (G.absDef T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m := mul_le_mul hnb hA h_ne_zero_hyp_1368.le (sq_nonneg _)
  have h_step_hyp_36490 : (m : ℝ) ^ 2 * m = (m : ℝ) ^ 3 := by ring
  have h_le_hyp_3176 : 0 ≤ (G.absDef T.dep U : ℝ) * s.A := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_1368.le
  have h_le_hyp_7372 : θ * s.N ≤ θ := mul_le_of_le_one_right h_ne_zero_hyp_2022 h.N
  have h_le_hyp_6358 : 0 ≤ θ * s.N := mul_nonneg h_ne_zero_hyp_2022 s.convex_measure_le_lem_744.le
  rw [abs_le]; constructor <;> linarith

theorem combinatorics_graph_prop_of_abs_lem_28 (h : MatrixLinearNs104 T s m) (β : G.WittSubspaceNs122 T.dep) {α : ℝ} (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m (G.CoreArithmeticNs3364.convex_measure_eq_lem_7024 (V := ArtinGaloisNs1088 T) T.dep β α) ∧ ArtinGaloisNs1958.ArtinGaloisNs22 T (G.CoreArithmeticNs3364.convex_measure_eq_lem_7024 (V := ArtinGaloisNs1088 T) T.dep β α) := by
  refine ⟨?_, rfl, le_rfl⟩
  unfold ArtinGaloisNs1958.ConvexMeasureSitesNs2
  refine ⟨fun β' => ⟨abs_exists_lem_98 β β', abs_exists_lem_98 β β'⟩, ⟨β, Or.inl ?_⟩, hα, fun _ => h.wf.zero⟩
  show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.WittSubspaceNs122 T.dep → ℝ≥0) β
  rw [Pi.single_eq_same]
  exact combinatorics_graph_le_lem_2544

theorem combinatorics_graph_prop_lem_1090 (h : MatrixLinearNs104 T s m) (β : G.WittSubspaceNs122 T.dep) :
    ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m (⟨0, 0, Pi.single β 1, 0⟩ : ArtinGaloisNs1958 T) ∧ ArtinGaloisNs1958.ArtinGaloisNs22 T (⟨0, 0, Pi.single β 1, 0⟩ : ArtinGaloisNs1958 T) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold ArtinGaloisNs1958.ConvexMeasureSitesNs2
  refine ⟨fun β' => ⟨zero_le_one, abs_exists_lem_98 β β'⟩, ⟨β, Or.inr ?_⟩, ?_, fun _ => h.wf.zero⟩
  · show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.WittSubspaceNs122 T.dep → ℝ≥0) β
    rw [Pi.single_eq_same]
    exact combinatorics_graph_le_lem_2544
  · have := core_arithmetic_le_lem_5402 h
    have := matrix_linear_le_lem_14 h
    show |(0 : ℝ)| ≤ 2 * (m : ℝ) ^ 3
    rw [abs_zero]
    positivity

theorem combinatorics_graph_prop_of_abs_lem (h : MatrixLinearNs104 T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1) (h_step_hyp_25444 : ∃ l, 1 / 2 ≤ ω l)
    (hγ : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3) :
    ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m (G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2 (V := ArtinGaloisNs1088 T) T.dep s ω γ) ∧ ArtinGaloisNs1958.ArtinGaloisNs22 T (G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2 (V := ArtinGaloisNs1088 T) T.dep s ω γ) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold ArtinGaloisNs1958.ConvexMeasureSitesNs2
  obtain ⟨l, hl⟩ := h_step_hyp_25444
  obtain ⟨β, hβ⟩ := core_arithmetic_ne_zero_lem_424 h.wf l
  refine ⟨fun β' => ⟨zero_le_one, hω _⟩, ⟨β, Or.inr ?_⟩, hγ, fun _ => h.wf.zero⟩
  show 1 / 2 ≤ ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
  rw [hβ]
  exact hl

theorem combinatorics_graph_prop_lem_16 (h : MatrixLinearNs104 T s m) {y : ArtinGaloisNs1088 T} {U : Finset T.ι} {θ : ℝ} (hU : U.Nonempty) (h_ne_zero_hyp_2022 : 0 ≤ θ)
    (hθ : θ ≤ T.k) (hy : y.2 = false → y.1 ∈ T.small) :
    ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m (G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem (V := ArtinGaloisNs1088 T) T.dep s y U θ) := by
  unfold ArtinGaloisNs1958.ConvexMeasureSitesNs2
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, hβ⟩ := core_arithmetic_ne_zero_lem_424 h.wf l
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, Or.inl ?_⟩, abs_le_lem_212 h U h_ne_zero_hyp_2022 (hθ.trans hk), hy⟩
  · show (if G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β' ∈ U then (1 : ℝ≥0) else 0) ≤ 1
    split_ifs <;> simp
  · show (1 : ℝ≥0) / 2 ≤ if G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ U then 1 else 0
    rw [hβ]
    simp only [hl, ↓reduceIte]
    exact combinatorics_graph_le_lem_2544

theorem core_arithmetic_prop_lem_3962 (h : MatrixLinearNs104 T s m) :
    (G.CoreArithmeticNs3364.M (V := ArtinGaloisNs1088 T) T.dep s).CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.ArtinGaloisNs22 T a) := by
  have h_log_le_hyp_288 : ∀ β, (G.CoreArithmeticNs3364.coreArithmeticDef_504 (V := ArtinGaloisNs1088 T) T.dep s β).CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.ArtinGaloisNs22 T a) :=
    fun β => ⟨combinatorics_graph_prop_of_abs_lem_28 h β (abs_le_lem_1392 h), combinatorics_graph_prop_lem_1090 h β⟩
  obtain ⟨l⟩ := h.wf.ne
  obtain ⟨β₀, -⟩ := core_arithmetic_ne_zero_lem_424 h.wf l
  have coeff_ne_zero_of_val_lem : (Finset.univ : Finset (G.WittSubspaceNs122 T.dep)).toList ≠ [] := fun e => by
    have := Finset.mem_toList.2 (Finset.mem_univ β₀)
    rw [e] at this
    simp at this
  unfold G.CoreArithmeticNs3364.M
  split
  · rename_i he
    exact absurd he coeff_ne_zero_of_val_lem
  · exact (ArtinGaloisJoinNs.abs_iff_lem_158 ..).2 ⟨h_log_le_hyp_288 _, List.forall_mem_map.2 fun β _ => h_log_le_hyp_288 β⟩

theorem core_arithmetic_prop_lem_1902 (h : MatrixLinearNs104 T s m) :
    (G.CoreArithmeticNs3364.CoreArithmeticNs16 (V := ArtinGaloisNs1088 T) T.dep s).CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.ArtinGaloisNs22 T a) := by
  obtain ⟨l⟩ := h.wf.ne
  exact ⟨core_arithmetic_prop_lem_3962 h, (ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem ..).2 ⟨combinatorics_graph_prop_of_abs_lem h (fun _ => le_rfl) ⟨l, combinatorics_graph_le_lem_2544⟩
    (abs_le_lem_1422 h zero_le_one (matrix_linear_le_lem_14 h)), List.forall_mem_map.2 fun β _ => combinatorics_graph_prop_of_abs_lem_28 h β (abs_le_lem_1414 h)⟩⟩

end CombinatoricsGraphNs1070

open CombinatoricsGraphNs1070

theorem combinatorics_graph_eq_lem_4068 : IsCoreArithmeticEqPred1758 := fun _ _ _ h => ⟨core_arithmetic_prop_lem_3962 h, core_arithmetic_prop_lem_1902 h⟩

theorem combinatorics_graph_le_lem_138 : IsCoreArithmeticEqPred684 := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  have hfix : ∀ a : ArtinGaloisNs1958 T, ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.ArtinGaloisNs22 T a → ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T none a :=
    fun a ha => ⟨ha.1, by show a.y.2 = false; rw [ha.2.1]; rfl⟩
  refine ArtinGaloisJoinNs.CoreArithmeticNs186.polynomial_rings_eq_lem_4 (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    have h_le_hyp_8414 : (U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ)) ∧ z ∈ T.small := hℓ
    exact ⟨⟨ArtinGaloisJoinNs.CoreArithmeticNs186.mono hfix (core_arithmetic_prop_lem_3962 h), ⟨combinatorics_graph_prop_lem_16 h h_le_hyp_8414.1.1 h_le_hyp_8414.1.2.1 h_le_hyp_8414.1.2.2 (fun _ => h_le_hyp_8414.2), rfl⟩⟩,
      ArtinGaloisJoinNs.CoreArithmeticNs186.mono hfix (core_arithmetic_prop_lem_1902 h)⟩
  | c ω γ =>
    have h_le_hyp_8414 : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (T.k : ℝ) := hℓ.1
    exact ⟨⟨ArtinGaloisJoinNs.CoreArithmeticNs186.mono hfix (core_arithmetic_prop_lem_3962 h), hfix _ (combinatorics_graph_prop_of_abs_lem h h_le_hyp_8414.1 h_le_hyp_8414.2.1
      (abs_le_lem_1422 h h_le_hyp_8414.2.2.1 (h_le_hyp_8414.2.2.2.trans hk)))⟩, ArtinGaloisJoinNs.CoreArithmeticNs186.mono hfix (core_arithmetic_prop_lem_1902 h)⟩

theorem combinatorics_graph_le_lem_70 : IsCoreArithmeticEqPred1948 := by
  intro T s m h z U θ h_step_hyp_7150
  have h_eq_hyp_4860 : U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ) := h_step_hyp_7150
  have hfix : ∀ a : ArtinGaloisNs1958 T, ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.ArtinGaloisNs22 T a → ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T (some z) a :=
    fun a ha => ⟨ha.1, Or.inr ha.2⟩
  exact ⟨⟨ArtinGaloisJoinNs.CoreArithmeticNs186.mono hfix (core_arithmetic_prop_lem_3962 h),
    ⟨combinatorics_graph_prop_lem_16 h h_eq_hyp_4860.1 h_eq_hyp_4860.2.1 h_eq_hyp_4860.2.2 (fun e => by simp at e), Or.inl rfl⟩⟩, ArtinGaloisJoinNs.CoreArithmeticNs186.mono hfix (core_arithmetic_prop_lem_1902 h)⟩

end Arithmetic2.E.CoreArithmeticNs2322
