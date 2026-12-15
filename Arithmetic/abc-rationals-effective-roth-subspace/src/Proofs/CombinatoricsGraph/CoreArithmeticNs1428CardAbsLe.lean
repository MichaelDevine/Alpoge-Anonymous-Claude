import Proofs.CoreArithmetic.CoreArithmeticNs1428CoreArithmeticStruct68

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1428
open PlacedTensorLiouville Arithmetic2
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open scoped NNReal

variable {T : Arithmetic2.WittSubspaceNs848} {s : CoreArithmeticNs3364} {m : ℕ}

private theorem card_abs_le_lem_4 (h : CoreArithmeticNs400 T s m) : (1 : ℝ) ≤ m :=
  Nat.one_le_cast.2 (h.val_fld_320.card.2.2.trans_le h.mvpoly_poly_le_lem_180)

private theorem abs_le_lem_1208 (h : CoreArithmeticNs400 T s m) {x : ℝ} (h₁ : -(m : ℝ) ≤ x)
    (h₂ : x ≤ (m : ℝ) ^ 3 + m) : |x| ≤ 2 * (m : ℝ) ^ 3 := by
  have hm := card_abs_le_lem_4 h
  have := le_self_pow₀ hm (n := 3) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private theorem combinatorics_graph_exists_lem_56 (h : CoreArithmeticNs400 T s m) : 1 ≤ (m : ℝ) ^ 3 :=
  one_le_pow₀ (card_abs_le_lem_4 h)

private theorem combinatorics_graph_le_lem_2806 (h : T.MatrixLinearNs126) (l : T.ι) : ∃ β : G.WittSubspaceNs122 T.dep, G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

private theorem card_le_lem_1166 (h : T.MatrixLinearNs126) (U : Finset T.ι) : G.absDef T.dep U ≤ T.k ^ 2 := by
  refine (Finset.card_le_univ _).trans ?_
  calc Fintype.card (G.WittSubspaceNs122 T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
        Fintype.card_le_of_injective (fun β => (β.1.1, ⟨β.1.2, β.2.trans_le (h.dep _).2⟩))
          fun a b e => by
            simp only [Prod.mk.injEq, Fin.mk.injEq] at e
            exact Subtype.ext (Prod.ext e.1 e.2)
    _ ≤ T.k ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_fin, sq]
        exact Nat.mul_le_mul h.card.1 h.card.2.1

private theorem combinatorics_graph_prop_of_abs_lem_18 (h : CoreArithmeticNs400 T s m) {a : CoreArithmeticNs1098 T} (hy : a.y = 0)
    (hle : ∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) (h_le_hyp_1738 : ∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β)
    (h_step_hyp_33556 : |a.β| ≤ 2 * (m : ℝ) ^ 3) : CoreArithmeticNs1098.MatrixLinearNs106 T m a :=
  ⟨hle, h_le_hyp_1738, h_step_hyp_33556, fun _ => hy ▸ h.val_fld_320.zero⟩

private theorem abs_exists_lem_98 (β β' : G.WittSubspaceNs122 T.dep) :
    (Pi.single β (1 : ℝ≥0) : G.WittSubspaceNs122 T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | coeff_ne_zero_of_val_lem <;> simp [*]

private theorem combinatorics_graph_prop_of_abs_lem_2 (h : CoreArithmeticNs400 T s m) (β : G.WittSubspaceNs122 T.dep) {α : ℝ}
    (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    CoreArithmeticNs1098.MatrixLinearNs106 T m (G.CoreArithmeticNs3364.convex_measure_eq_lem_7024 T.dep β α) ∧ CoreArithmeticNs1098.ArtinGaloisNs22 T (G.CoreArithmeticNs3364.convex_measure_eq_lem_7024 T.dep β α) :=
  ⟨combinatorics_graph_prop_of_abs_lem_18 h rfl (fun β' => ⟨abs_exists_lem_98 β β', abs_exists_lem_98 β β'⟩)
    ⟨β, .inl (by simp [G.CoreArithmeticNs3364.convex_measure_eq_lem_7024])⟩ hα, rfl, le_rfl⟩

private theorem combinatorics_graph_prop_lem_1558 (h : CoreArithmeticNs400 T s m) (β : G.WittSubspaceNs122 T.dep) :
    CoreArithmeticNs1098.MatrixLinearNs106 T m ⟨0, 0, Pi.single β 1, 0⟩ ∧
      CoreArithmeticNs1098.ArtinGaloisNs22 T (⟨0, 0, Pi.single β 1, 0⟩ : CoreArithmeticNs1098 T) :=
  ⟨combinatorics_graph_prop_of_abs_lem_18 h rfl (fun β' => ⟨zero_le_one, abs_exists_lem_98 β β'⟩)
    ⟨β, .inr (by simp)⟩ (by simp), rfl, fun _ => zero_le⟩

private theorem combinatorics_graph_prop_lem_1450 (h : CoreArithmeticNs400 T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1)
    (h_le_hyp_1738 : ∃ l, 1 / 2 ≤ ω l) (h_step_hyp_46566 : 0 ≤ γ) (hγ : γ ≤ m) :
    CoreArithmeticNs1098.MatrixLinearNs106 T m (G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2 T.dep s ω γ) ∧
      CoreArithmeticNs1098.ArtinGaloisNs22 T (G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2 T.dep s ω γ) := by
  obtain ⟨l, hl⟩ := h_le_hyp_1738
  obtain ⟨β, rfl⟩ := combinatorics_graph_le_lem_2806 h.val_fld_320 l
  refine ⟨combinatorics_graph_prop_of_abs_lem_18 h rfl (fun _ => ⟨zero_le_one, hω _⟩) ⟨β, .inr hl⟩ ?_, rfl,
    fun _ => zero_le⟩
  have : γ * s.N ≤ γ := mul_le_of_le_one_right h_step_hyp_46566 h.exp_le_lem_612
  have := combinatorics_graph_exists_lem_56 h
  exact abs_le_lem_1208 h (x := γ * s.N) (by nlinarith [s.convex_measure_le_lem_744]) (by linarith)

private theorem combinatorics_graph_prop_lem_958 (h : CoreArithmeticNs400 T s m) {y : CoreArithmeticStruct68 T} {U : Finset T.ι} {θ : ℝ}
    (hU : U.Nonempty) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ m) (hy : y.2 = false → y.1 ∈ T.small) :
    CoreArithmeticNs1098.MatrixLinearNs106 T m (G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem T.dep s y U θ) := by
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, rfl⟩ := combinatorics_graph_le_lem_2806 h.val_fld_320 l
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, .inl ?_⟩, ?_, hy⟩
  · simp only [G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem]
    split_ifs <;> simp
  · simp [G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem, hl]
  have hnb : (G.absDef T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (card_le_lem_1166 h.val_fld_320 U).trans (Nat.pow_le_pow_left h.mvpoly_poly_le_lem_180 2)
  have hA : (G.absDef T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m :=
    mul_le_mul hnb h.core_arithmetic_le_lem_2526 s.combinatorics_graph_lt_lem_578.le (sq_nonneg _)
  have : θ * s.N ≤ θ := mul_le_of_le_one_right hθ₀ h.exp_le_lem_612
  have := mul_nonneg (Nat.cast_nonneg (G.absDef T.dep U)) s.combinatorics_graph_lt_lem_578.le
  have := mul_nonneg hθ₀ s.convex_measure_le_lem_744.le
  exact abs_le_lem_1208 h (by simp only [G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem]; linarith)
    (by simp only [G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem]; nlinarith)

private theorem combinatorics_graph_eq_lem_4946 (h : CoreArithmeticNs400 T s m) :
    (G.CoreArithmeticNs3364.M T.dep s : ArtinGaloisJoinNs (CoreArithmeticNs1098 T)).CoreArithmeticNs186
      (fun a => CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.ArtinGaloisNs22 T a) := by
  have := combinatorics_graph_exists_lem_56 h
  have hβ (β : G.WittSubspaceNs122 T.dep) : (G.CoreArithmeticNs3364.coreArithmeticDef_504 T.dep s β : ArtinGaloisJoinNs (CoreArithmeticNs1098 T)).CoreArithmeticNs186
      (fun a => CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.ArtinGaloisNs22 T a) :=
    ⟨combinatorics_graph_prop_of_abs_lem_2 h β (abs_le_lem_1208 h (by linarith [s.combinatorics_graph_lt_lem_578])
      (by linarith [h.core_arithmetic_le_lem_2526])), combinatorics_graph_prop_lem_1558 h β⟩
  obtain ⟨l⟩ := h.val_fld_320.ne
  obtain ⟨β₀, -⟩ := combinatorics_graph_le_lem_2806 h.val_fld_320 l
  unfold G.CoreArithmeticNs3364.M
  split
  · next he => exact ((Finset.univ_eq_empty_iff.1 (Finset.toList_eq_nil.1 he)).false β₀).elim
  · exact (ArtinGaloisJoinNs.abs_iff_lem_158 ..).2 ⟨hβ _, List.forall_mem_map.2 fun β _ => hβ β⟩

private theorem combinatorics_graph_eq_lem_5592 (h : CoreArithmeticNs400 T s m) :
    (G.CoreArithmeticNs3364.CoreArithmeticNs16 T.dep s : ArtinGaloisJoinNs (CoreArithmeticNs1098 T)).CoreArithmeticNs186
      (fun a => CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.ArtinGaloisNs22 T a) := by
  have hm := card_abs_le_lem_4 h
  obtain ⟨l⟩ := h.val_fld_320.ne
  have : s.ε * s.N ≤ 1 := by nlinarith [h.card_le_lem_534, h.exp_le_lem_612, s.ε_pos, s.convex_measure_le_lem_744]
  have := combinatorics_graph_exists_lem_56 h
  refine ⟨combinatorics_graph_eq_lem_4946 h, (ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem ..).2 ⟨combinatorics_graph_prop_lem_1450 h (fun _ => le_rfl)
    ⟨l, by norm_num⟩ zero_le_one hm, List.forall_mem_map.2 fun β _ => combinatorics_graph_prop_of_abs_lem_2 h β ?_⟩⟩
  exact abs_le_lem_1208 h (by nlinarith [s.combinatorics_graph_lt_lem_578, s.ε_pos, s.convex_measure_le_lem_744])
    (by linarith [h.core_arithmetic_le_lem_2526])

theorem combinatorics_graph_eq_lem_1970 (h : CoreArithmeticNs400 T s m) :
    (G.CoreArithmeticNs3364.M T.dep s : ArtinGaloisJoinNs (CoreArithmeticNs1098 T)).CoreArithmeticNs186
        (fun a => CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.ArtinGaloisNs22 T a) ∧
      (G.CoreArithmeticNs3364.CoreArithmeticNs16 T.dep s : ArtinGaloisJoinNs (CoreArithmeticNs1098 T)).CoreArithmeticNs186
        (fun a => CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.ArtinGaloisNs22 T a) :=
  ⟨combinatorics_graph_eq_lem_4946 h, combinatorics_graph_eq_lem_5592 h⟩

theorem combinatorics_graph_le_lem_2262 : IsCoreArithmeticEqPred540 := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.mvpoly_poly_le_lem_180
  have hfix (a : CoreArithmeticNs1098 T) (ha : CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.ArtinGaloisNs22 T a) :
      CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.absDef_152 T none a :=
    ⟨ha.1, congrArg Prod.snd ha.2.1⟩
  have hM := (combinatorics_graph_eq_lem_4946 h).mono hfix
  have hO := (combinatorics_graph_eq_lem_5592 h).mono hfix
  refine ArtinGaloisJoinNs.CoreArithmeticNs186.polynomial_rings_eq_lem_4 (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    obtain ⟨⟨hU, hθ₀, hθ⟩, hz⟩ := hℓ
    exact ⟨⟨hM, combinatorics_graph_prop_lem_958 h hU hθ₀ (hθ.trans hk) fun _ => hz, rfl⟩, hO⟩
  | c ω γ =>
    obtain ⟨⟨hω, h_le_hyp_1738, h_step_hyp_46566, hγ⟩, -⟩ := hℓ
    exact ⟨⟨hM, hfix _ (combinatorics_graph_prop_lem_1450 h hω h_le_hyp_1738 h_step_hyp_46566 (hγ.trans hk))⟩, hO⟩

theorem combinatorics_graph_eq_lem_1274 : IsCoreArithmeticEqPred1538 := by
  intro T s m h z U θ ⟨hU, hθ₀, hθ⟩
  have hfix (a : CoreArithmeticNs1098 T) (ha : CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.ArtinGaloisNs22 T a) :
      CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.absDef_152 T (some z) a :=
    ⟨ha.1, .inr ha.2⟩
  exact ⟨⟨(combinatorics_graph_eq_lem_4946 h).mono hfix, combinatorics_graph_prop_lem_958 h hU hθ₀ (hθ.trans (by exact_mod_cast h.mvpoly_poly_le_lem_180))
    nofun, .inl rfl⟩, (combinatorics_graph_eq_lem_5592 h).mono hfix⟩

end ExplicitBounds.CoreArithmeticNs1428
