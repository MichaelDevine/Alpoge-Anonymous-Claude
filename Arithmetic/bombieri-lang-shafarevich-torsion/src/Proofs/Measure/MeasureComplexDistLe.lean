import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Measure.MeasureIntegralFinrankEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.aux_sym_8701
open MeasureTheory

theorem AuxNs2837.aux_sym_62 (c₀ : AuxStruct12) {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : AuxNs3443 n V}
    {Z : AuxNs6851 n} (K : AuxNs400 G Z) {c : AuxStruct121 n Z.M} {A : Set (E n)} {χ κ : E n → ℝ} {ε : ℝ} (aux_sym_10448 : detDef_3 c) (sub : A ⊆ c.target)
    (t : AuxNs147 A χ) (hκ : AuxNs1583 κ) (ε0 : 0 < ε) : ∃ (T : E n → K.S →L[ℂ] V) (C D : ℝ), 0 ≤ C ∧ 0 ≤ D ∧
      (∀ u y y', ‖T y u - T y' u‖ ≤ C * ‖u‖ * dist y y') ∧ ∀ u (B : ℝ), 0 ≤ B → (∀ y ∈ A, ‖T y u‖ ≤ B) →
        ∃ s, K.ι s = aux_decl_588 G c (fun y => χ y • 1) (integralNormDef_2 κ ε) (fun y => χ y • 1) (K.ι u) ∧ ‖s‖ ≤ D * B := by
  obtain ⟨-, -, r1, r2⟩ := c₀.D2 n V G Z
  obtain ⟨C₁, p₁, h₁⟩ := (c₀.aux_sym_1637 n V G Z K).2.2.1 c A aux_sym_10448 t.1 sub
  obtain ⟨C₂, h₂⟩ := (c₀.E6 n V G κ hκ).2 ε ε0
  obtain ⟨_, h₃⟩ := c₀.aux_sym_3065.2 n V G κ hκ
  obtain ⟨M, hM⟩ := t.1.exists_bound_of_continuousOn t.2.1.continuous.continuousOn
  have d := fun u => fun y hy => ((r1 _ ((K.range _).1 ⟨u, rfl⟩)).2 c aux_sym_10448 y hy).1
  have aux_sym_6746 : ∀ u, AuxNs147 A fun y => χ y • G.rep (K.ι u) c y := fun u =>
    (c₀.aux_sym_8961.2 n V A c.target _ t.1 c.open_target sub fun y hy => (d u y hy).contDiffWithinAt).2 ℝ V
      (ContinuousLinearMap.lsmul ℝ ℝ) χ t
  have aux_sym_4565 : ∀ u, C₂ * aux_sym_1247 (fun y => χ y • G.rep (K.ι u) c y) ≤ |C₂| * Real.sqrt (M ^ 2 * C₁) * ‖u‖ := fun u => by
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) (AuxNs2837.aux_sym_23 t.1 t.2.2 hM (fun y hy => (d u y (sub hy)).continuousAt.norm.continuousWithinAt)
      (fun _ _ => le_rfl) p₁ (norm_nonneg u) (h₁ u).1) (Real.sqrt_nonneg _) (abs_nonneg _)
  choose T hT using fun y => AuxNs2837.aux_lem_10864 (fun u => integralNormDef_2 κ ε (fun y => χ y • G.rep (K.ι u) c y) y) (fun a u u' => by
    refine Eq.trans (congrArg (integralNormDef_2 κ ε · y) (funext fun z => ?_))
      (congrFun ((h₃ ε ε0 A _ (aux_sym_6746 u)).2.2.2.2.2.2.2 A _ a (aux_sym_6746 u')).1 y)
    simp only [AuxNs3443.rep, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (χ z) a])
    fun u => ((h₂ A _ (aux_sym_6746 u)).2 y).1.trans (aux_sym_4565 u)
  refine ⟨T, _, C₁ * Real.sqrt (M ^ 2 * volume.real A), mul_nonneg (abs_nonneg C₂) (Real.sqrt_nonneg (M ^ 2 * C₁)),
    mul_nonneg p₁ (Real.sqrt_nonneg _), fun u y y' => ?_, fun u B aux_sym_9577 hB => ?_⟩
  · rw [hT, hT]
    exact AuxNs2837.aux_sym_10973 (h₃ ε ε0 A _ (aux_sym_6746 u)).1.2.1 (fun z => ((h₂ A _ (aux_sym_6746 u)).2 z).2.trans (aux_sym_4565 u)) y y'
  · have tg : AuxNs147 A fun y => χ y • integralNormDef_2 κ ε (fun y => χ y • G.rep (K.ι u) c y) y :=
      ⟨t.1, t.2.1.smul (h₃ ε ε0 A _ (aux_sym_6746 u)).1.2.1, fun y hy => by simp only [t.2.2 y hy, zero_smul]⟩
    obtain ⟨s, hs⟩ := (K.range _).2 (r2 c A _ aux_sym_10448 sub tg).1
    refine ⟨s, hs, ((h₁ s).2 _ tg hs).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (AuxNs2837.aux_sym_23 t.1 t.2.2 hM continuousOn_const (fun y hy => (congrArg norm (hT y u)).ge.trans (hB y hy))
      measureReal_nonneg aux_sym_9577 (AuxNs2837.aux_sym_2745 A B)) p₁

theorem aux_lem_18647 : AuxStruct12 → complexNormDef_18 := by
  intro c₀ n V _ _ _ G Z K m c A χ κ J hp hκ aux_sym_5952 k δ δ0
  choose T C D C0 aux_sym_1531 aux_sym_10973 h using fun l => AuxNs2837.aux_sym_62 c₀ K ((c₀.D1 n Z).1 _ (hp.aux_sym_5811 l)).1 (hp.sub l) (hp.test l) hκ
    (Nat.one_div_pos_of_nat (n := k))
  refine AuxNs2837.aux_sym_10171 (fun l => (hp.test l).1) T C0 aux_sym_10973 (p := fun u => ‖J k u‖) (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => aux_sym_1531 l)
    (fun u B aux_sym_9577 hB => ?_) δ0
  choose s hs b using fun l => h l u B aux_sym_9577 (hB l)
  have e : J k u = ∑ l, s l := K.inj (by rw [aux_sym_5952, map_sum]; exact Finset.sum_congr rfl fun l _ => (hs l).symm)
  rw [e, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun l _ => b l

end aux_sym_7646.aux_sym_8701
