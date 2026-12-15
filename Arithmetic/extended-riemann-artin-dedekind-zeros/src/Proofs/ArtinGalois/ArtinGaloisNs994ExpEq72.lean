module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs30

@[expose] public section

noncomputable section

open MeasureTheory

namespace ArtinDedekindLSeries.ConvexMeasureNs1634.ArtinGaloisNs994

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exp_eq_lem_72 (E : SchemesCurvesNs564 L) (j : ℕ) :
    E.artinGaloisDef_566 j = Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610) := by
  have hmono : Monotone fun t : ℕ => E.g.β * Real.exp (t * E.g.η) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ E.g.val_fld_5168.le
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) E.g.val_fld_6058.le
  have h := hmono.biUnion_Ico_Ioc_map_succ (j * E.N₁) ((j + 1) * E.N₁ - 1)
  have hN : 1 ≤ E.N₁ := le_trans (by norm_num) E.prop_fld_1156
  have e1 : E.expDef_24 j = E.g.β * Real.exp (((j * E.N₁ : ℕ) : ℝ) * E.g.η) := by
    simp only [SchemesCurvesNs564.expDef_24]; push_cast; ring_nf
  have e2 : E.expDef_24 j * Real.exp E.artinGaloisDef_610 =
      E.g.β * Real.exp ((((j + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η) := by
    have hle : 1 ≤ (j + 1) * E.N₁ := le_trans hN (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
    simp only [SchemesCurvesNs564.expDef_24, SchemesCurvesNs564.artinGaloisDef_610]
    rw [Nat.cast_sub hle, mul_assoc, ← Real.exp_add]
    push_cast; ring_nf
  rw [e2, e1]
  refine Eq.trans ?_ h
  ext μ
  simp [SchemesCurvesNs564.artinGaloisDef_566, SchemesCurvesNs564.card_le_lem_4, AnalyticZeroFree.CoreArithmeticNs2422.absDef_114, Finset.mem_Ico, Set.mem_Ico, Set.mem_Ioc,
    Order.succ_eq_add_one, and_assoc, and_left_comm]

theorem exp_lt_lem_44 (E : SchemesCurvesNs564 L) (j : ℕ) : 0 < E.expDef_24 j := by
  unfold SchemesCurvesNs564.expDef_24; exact mul_pos E.g.val_fld_5168 (Real.exp_pos _)

theorem exp_eq_lem_22 (E : SchemesCurvesNs564 L) : E.expDef_24 0 = E.g.β := by
  simp [SchemesCurvesNs564.expDef_24]

theorem exp_eq_lem_134 (E : SchemesCurvesNs564 L) (j : ℕ) :
    E.expDef_24 (j + 1) = E.expDef_24 j * Real.exp E.artinGaloisDef_610 * Real.exp E.g.η := by
  simp only [SchemesCurvesNs564.expDef_24, SchemesCurvesNs564.artinGaloisDef_610, mul_assoc, ← Real.exp_add]
  congr 1; congr 1; push_cast; ring

theorem exp_lt_lem_2 (E : SchemesCurvesNs564 L) {i i' : ℕ} (h : i < i') : E.expDef_24 i < E.expDef_24 i' := by
  unfold SchemesCurvesNs564.expDef_24
  apply mul_lt_mul_of_pos_left _ E.g.val_fld_5168
  apply Real.exp_lt_exp.2
  have hN : (0 : ℝ) < E.N₁ := by have := E.prop_fld_1156; positivity
  have hi : (i : ℝ) < i' := by exact_mod_cast h
  have := mul_lt_mul_of_pos_right hi (mul_pos hN E.g.val_fld_6058)
  nlinarith

theorem abs_le_lem_2056 (E : SchemesCurvesNs564 L) {i i' : ℕ} (h : i ≤ i') : E.expDef_24 i ≤ E.expDef_24 i' := by
  rcases h.lt_or_eq with h | h
  · exact (exp_lt_lem_2 E h).le
  · rw [h]

theorem artin_galois_eq_lem_4544 (E : SchemesCurvesNs564 L) (j k : ℕ) :
    E.expDef_24 (j + k * E.m₁) = (E.P : ℝ) ^ k * E.expDef_24 j := by
  have hP : (0 : ℝ) < E.P := by exact_mod_cast E.p.1.P.prop.pos
  have hm := E.IsConvexMeasureLePred64
  unfold SchemesCurvesNs564.expDef_24
  have e : ((j + k * E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η = j * E.N₁ * E.g.η + k * Real.log E.P := by
    push_cast
    rw [show ((E.P : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) from rfl, ← hm]; ring
  rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_log hP]; ring

theorem exp_le_lem_534 (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hx := Real.exp_pos x
  have e : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right h hx.le
  nlinarith

theorem exp_sum_mem_lem_8 (E : SchemesCurvesNs564 L) (M : ℕ) :
    (Real.exp E.artinGaloisDef_610 * Real.exp E.g.η - 1) * ∑ j ∈ Finset.range M, E.expDef_24 j = E.expDef_24 M - E.g.β := by
  induction M with
  | zero => simp [SchemesCurvesNs564.expDef_24]
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, exp_eq_lem_134 E M]; ring

theorem card_exists_lem_122 {A B : ℕ → ℝ} (hAB : ∀ i i', i < i' → B i' < A i) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (s : Finset ℝ) (M : ℕ) :
    ((Finset.range M).filter (fun j => ∃ v ∈ s, A (φ j) ≤ v ∧ v ≤ B (φ j))).card ≤ s.card := by
  classical
  have hsub : (Finset.range M).filter (fun j => ∃ v ∈ s, A (φ j) ≤ v ∧ v ≤ B (φ j)) ⊆
      s.biUnion (fun v => (Finset.range M).filter (fun j => A (φ j) ≤ v ∧ v ≤ B (φ j))) := by
    intro j hj
    obtain ⟨h_step_hyp_31540, v, core_arithmetic_eq_lem_15176, h1, h2⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_biUnion.2 ⟨v, core_arithmetic_eq_lem_15176, Finset.mem_filter.2 ⟨h_step_hyp_31540, h1, h2⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ v ∈ s, ((Finset.range M).filter (fun j => A (φ j) ≤ v ∧ v ≤ B (φ j))).card
      ≤ ∑ _v ∈ s, 1 := Finset.sum_le_sum fun v _ => by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        obtain ⟨-, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 hb
        by_contra coeff_ne_zero_of_val_lem
        rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
        · have := hAB _ _ (hφ h); linarith
        · have := hAB _ _ (hφ h); linarith
    _ = s.card := by simp

theorem log_exp_lt_lem (E : SchemesCurvesNs564 L) {a₀ : ℝ} (ha : 0 < a₀) {i i' : ℕ} (hii : i < i') :
    Real.log (a₀ / E.expDef_24 i') < Real.log (a₀ / (E.expDef_24 i * Real.exp E.artinGaloisDef_610)) := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := exp_lt_lem_44 E
  have h_exp_hyp_176 : 1 < Real.exp E.artinGaloisDef_610 := by
    have : 0 < E.artinGaloisDef_610 := by
      unfold SchemesCurvesNs564.artinGaloisDef_610
      have := E.prop_fld_1156
      have h2 : (1 : ℝ) < E.N₁ := by exact_mod_cast this
      exact mul_pos (by linarith) E.g.val_fld_6058
    linarith [Real.add_one_le_exp E.artinGaloisDef_610]
  have h1 : E.expDef_24 i * Real.exp E.artinGaloisDef_610 < E.expDef_24 i' := by
    have h2 : E.expDef_24 (i + 1) ≤ E.expDef_24 i' := abs_le_lem_2056 E hii
    have h3 : 1 < Real.exp E.g.η := by linarith [Real.add_one_le_exp E.g.η, E.g.val_fld_6058]
    have h4 : 0 < E.expDef_24 i * Real.exp E.artinGaloisDef_610 := mul_pos (polynomial_rings_le_of_mvpoly_poly_lem_152 i) (Real.exp_pos _)
    rw [exp_eq_lem_134] at h2
    have := mul_lt_mul_of_pos_left h3 h4
    linarith
  apply Real.log_lt_log (div_pos ha (polynomial_rings_le_of_mvpoly_poly_lem_152 i'))
  rw [div_lt_div_iff₀ (polynomial_rings_le_of_mvpoly_poly_lem_152 i') (mul_pos (polynomial_rings_le_of_mvpoly_poly_lem_152 i) (Real.exp_pos _))]
  exact mul_lt_mul_of_pos_left h1 ha

theorem inj_card_zmod_ne_zero_lem (E : SchemesCurvesNs564 L) {a₀ : ℝ} (ha : 0 < a₀) (s s' : Finset ℝ) (d M : ℕ) :
    ((Finset.range M).filter (fun j => ¬((∀ v ∈ s, v < Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ∨
        Real.log (a₀ / E.expDef_24 j) < v) ∧ (∀ v ∈ s', v < Real.log (a₀ / (E.expDef_24 (j + d) *
        Real.exp E.artinGaloisDef_610)) ∨ Real.log (a₀ / E.expDef_24 (j + d)) < v)))).card ≤ s.card + s'.card := by
  classical
  have hAB := fun i i' (h : i < i') => log_exp_lt_lem E ha h
  have c1 := card_exists_lem_122 (A := fun i => Real.log (a₀ / (E.expDef_24 i * Real.exp E.artinGaloisDef_610)))
    (B := fun i => Real.log (a₀ / E.expDef_24 i)) hAB id strictMono_id s M
  have c2 := card_exists_lem_122 (A := fun i => Real.log (a₀ / (E.expDef_24 i * Real.exp E.artinGaloisDef_610)))
    (B := fun i => Real.log (a₀ / E.expDef_24 i)) hAB (fun j => j + d) (fun a b h => Nat.add_lt_add_right h _) s' M
  refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans (add_le_add c1 c2))
  intro j hj
  obtain ⟨h_step_hyp_31540, hn⟩ := Finset.mem_filter.1 hj
  rcases not_and_or.1 hn with h | h
  · simp only [not_forall, not_or, not_lt] at h
    obtain ⟨v, core_arithmetic_eq_lem_15176, h1, h2⟩ := h
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h_step_hyp_31540, v, core_arithmetic_eq_lem_15176, h1, h2⟩)
  · simp only [not_forall, not_or, not_lt] at h
    obtain ⟨v, core_arithmetic_eq_lem_15176, h1, h2⟩ := h
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h_step_hyp_31540, v, core_arithmetic_eq_lem_15176, h1, h2⟩)

end ArtinDedekindLSeries.ConvexMeasureNs1634.ArtinGaloisNs994
