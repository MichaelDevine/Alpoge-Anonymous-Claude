module
public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasureGaloisNumberField3
public import Proofs.Measure.MeasureGaloisNumberFieldLe147
public import Proofs.Measure.MeasureGaloisNumberFieldLe160
public import Proofs.Measure.MeasureGaloisNumberField123
public import Proofs.Measure.MeasureGaloisNumberFieldLe184
public import Proofs.Measure.MeasureGaloisNumberFieldEq36
public import Proofs.Measure.MeasureGaloisNumberFieldLe243
public import Proofs.Measure.MeasureGaloisNumberField45
public import Proofs.Galois.GaloisNumberFieldDistEqZero
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_7499 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ → ∀ j : Fin F.M,
      E.S.b (auxDef_1587 F (aux_sym_9758 F j)) (E.auxDef_4623 (auxDef_3906 F (aux_sym_9758 F j))) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (F.aux_sym_9900 j) := by
  intro κ k
  obtain ⟨cF, hF⟩ := aux_sym_10207.AuxNs3964.AuxNs2230.aux_exists_lem_138 (L := L)
  obtain ⟨aux_sym_3954, hW⟩ := aux_sym_10207.AuxNs3964.AuxNs2230.aux_le_lem_2567 (L := L)
  obtain ⟨cN, hN⟩ := aux_sym_10207.AuxNs3964.AuxNs1747.MeasureGaloisNs201.aux_le_lem_3119 (L := L)
  obtain ⟨aux_sym_9789, h_step_42209⟩ := aux_sym_10207.AuxNs3964.AuxNs1842.AuxNs5876.aux_le_lem_9489 (L := L) (k + κ + 7)
  refine ⟨max (max (max cF aux_sym_3954) (max cN aux_sym_9789)) 1, ?_⟩
  intro E hE F hM j
  obtain ⟨h_step_46066, h_step_3710, h_step_47633, aux_sym_6822, hfc⟩ := hF E (hE.mono (by omega)) F
  have h_step_3873 := hW E (hE.mono (by omega)) F j
  have hε := h_step_42209 E (hE.mono (by omega))
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have h_step_38203 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m F.y := ⟨h_step_46066.1, h_step_46066.2.1, E.g, E.aux_sym_7415, E.fld_2971, h_step_46066.2.2.2.1⟩
  have h_step_15406 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m F.aux_sym_5344 := ⟨h_step_47633.1, h_step_47633.2.1, E.g, E.aux_sym_7415, E.fld_2971, h_step_47633.2.2.2.1⟩
  have aux_sym_7758 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m F.s := ⟨aux_sym_6822.1, aux_sym_6822.2.1, E.g, E.aux_sym_7415, E.fld_2971, aux_sym_6822.2.2.2.1⟩
  have hUX : AuxNs2909 F.X := aux_sym_9113 (E' := fun ω k => F.aux_sym_2741 k ω) F.aux_sym_4795
  have h_step_19066 : AuxNs2909 (fun ω k => F.aux_sym_2741 k ω) := aux_sym_10511 (E := F.X) (E' := fun ω k => F.aux_sym_2741 k ω) F.aux_sym_4795
  have h_step_47196 : ∀ i : Fin F.M, AuxNs2909 (F.aux_sym_2741 i) := by
    intro i
    have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : Fin F.M => aux_sym_8728 E.w.D F.q₁) i) :=
      fun y => ⟨fun _ => y, rfl⟩
    exact AuxNs2909.comp h_step_19066 (aux_lem_30302 _ hs)
  have h_step_22776 : AuxNs2909 (aux_sym_352 F.X (F.aux_sym_2741 j)) := by
    have hs : Function.Surjective ((AddMonoidHom.fst (aux_sym_8728 E.w.D F.q) (Fin F.M → aux_sym_8728 E.w.D F.q₁)).prod
        ((Pi.evalAddMonoidHom (fun _ : Fin F.M => aux_sym_8728 E.w.D F.q₁) j).comp (AddMonoidHom.snd _ _))) :=
      fun y => ⟨(y.1, fun _ => y.2), rfl⟩
    exact AuxNs2909.comp F.aux_sym_4795 (aux_lem_30302 _ hs)
  have h_step_55049 : AuxNs2909 (aux_sym_9758 F j) := aux_sym_9113 (E' := fun ω k => F.aux_sym_2741 k ω) (aux_lem_10837 F j)
  have h_step_13504 := aux_sym_10207.AuxNs205.dist_le_lem_268 E.ℛ (a := F.y) (a' := F.y) hc1 h_step_38203 h_step_38203 (fun _ _ _ => le_rfl)
    h_step_46066.2.2.2.2 h_step_3710.2.2.2.2 h_step_46066.2.2.2.2 h_step_22776 h_step_55049 1 (Or.inl rfl) h_step_3873
  have h_step_7819 := aux_sym_10207.AuxNs205.dist_le_lem_268 E.ℛ (a := F.aux_sym_5344) (a' := F.s) hc1 h_step_15406 aux_sym_7758
    (aux_sym_10207.AuxNs3964.AuxNs2230.aux_le_lem_8178 F)
    h_step_47633.2.2.2.2 aux_sym_6822.2.2.2.2 h_step_47633.2.2.2.2 h_step_22776 h_step_55049 1 (Or.inl rfl) h_step_3873
  have aux_sym_10653 := aux_sym_10207.AuxNs3964.AuxNs2230.finset_lem_42 F h_step_46066 h_step_3710 F.X F.aux_sym_4795 j
  have h_step_46600 := aux_sym_10207.AuxNs3964.AuxNs2230.finset_lem_42 F h_step_46066 h_step_3710 (aux_sym_9758 F j) (aux_lem_10837 F j) j
  have h_step_10668 := aux_sym_10207.AuxNs3964.AuxNs2230.finset_lem_42 F h_step_47633 aux_sym_6822 F.X F.aux_sym_4795 j
  have h_step_53594 := aux_sym_10207.AuxNs3964.AuxNs2230.finset_lem_42 F h_step_47633 aux_sym_6822 (aux_sym_9758 F j) (aux_lem_10837 F j) j
  set ε := E.sc.e * E.sc.T ^ 2 with h_step_14735
  have aux_sym_5730 : dist (auxDef_1587 F (aux_sym_9758 F j)) F.Y ≤ ε := by
    show dist (E.ℛ.aux_sym_3555 F.y F.q (aux_sym_9758 F j) ⊞₂ aux_sym_4518 Finset.univ (fun k => E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 k)))
      (E.ℛ.aux_sym_3555 F.y F.q F.X ⊞₂ aux_sym_4518 Finset.univ (fun k => E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 k))) ≤ ε
    rw [h_step_46600, aux_sym_10653]
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_step_13504
  set u' := auxDef_3906 F (aux_sym_9758 F j) with hu'
  set u := F.p ⊞₂ F.aux_sym_3549 j with hu
  have aux_sym_2935 : dist u' u ≤ ε := by
    show dist ((E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q (aux_sym_9758 F j) ⊞₂ aux_sym_4518 Finset.univ (fun k => E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 k))) ⊞₂
        E.ℛ.aux_sym_3555 F.c F.q (aux_sym_9758 F j))
      ((E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X ⊞₂ aux_sym_4518 Finset.univ (fun k => E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 k))) ⊞₂
        E.ℛ.aux_sym_3555 F.c F.q (aux_sym_9758 F j)) ≤ ε
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero, h_step_53594, h_step_10668]
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_step_7819
  have nb : ∀ x y : E.w.W.M.F, aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
    intro x y
    show dist (x ⊞₂ y) 0 ≤ dist x 0 + dist y 0
    calc dist (x ⊞₂ y) 0 = dist (x ⊞₂ y) (0 ⊞₂ 0) := by rw [aux_sym_3680]
      _ ≤ dist x 0 + dist y 0 := dist_lem_19 _ _ _ _
  have h_step_29946 : E.AuxNs149 cN := hE.mono (by omega)
  have aux_sym_6700 : ∀ (a : aux_sym_4209 L), E.AuxNs2627 F.m a F.q₁ →
      aux_sym_2804 (aux_sym_4518 Finset.univ fun i => E.ℛ.aux_sym_3555 a F.q₁ (F.aux_sym_2741 i)) ≤ F.M * E.Z ^ 2 := by
    intro a ha
    refine (aux_sym_10207.AuxNs3964.MeasureGaloisNs34.sum_le_lem_402 _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hN E h_step_29946 F.m F.q₁ a (F.aux_sym_2741 i) ha (h_step_47196 i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set N : ℝ := ((F.M : ℝ) + 2) * E.Z ^ 2 with h_step_50861
  have hZ2 : 0 ≤ E.Z ^ 2 := sq_nonneg _
  have aux_sym_4386 : aux_sym_2804 F.Y ≤ N := by
    refine (nb _ _).trans ?_
    have h1 := hN E h_step_29946 F.m F.q F.y F.X h_step_46066 hUX
    have h2 : aux_sym_2804 F.aux_sym_7479 ≤ F.M * E.Z ^ 2 := aux_sym_6700 F.y h_step_3710
    show aux_sym_2804 (E.ℛ.aux_sym_3555 F.y F.q F.X) + aux_sym_2804 F.aux_sym_7479 ≤ N
    rw [h_step_50861]
    nlinarith
  have aux_sym_6170 : aux_sym_2804 u' ≤ N := by
    refine (nb _ _).trans ?_
    have h1 := hN E h_step_29946 F.m F.q F.aux_sym_5344 (aux_sym_9758 F j) h_step_47633 h_step_55049
    have h2 := aux_sym_6700 F.s aux_sym_6822
    have h3 := hN E h_step_29946 F.m F.q F.c (aux_sym_9758 F j) hfc h_step_55049
    have h4 := nb (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q (aux_sym_9758 F j)) (finsetDef_124 F)
    show aux_sym_2804 (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q (aux_sym_9758 F j) ⊞₂ finsetDef_124 F) + aux_sym_2804 (E.ℛ.aux_sym_3555 F.c F.q (aux_sym_9758 F j)) ≤ N
    have h2' : aux_sym_2804 (finsetDef_124 F) ≤ F.M * E.Z ^ 2 := h2
    rw [h_step_50861]
    nlinarith
  have aux_sym_1930 : E.S.aux_sym_195.aux_sym_10069 (E.auxDef_4623 u') = 0 := aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs74.aux_eq_zero_lem_582 E.S.aux_sym_195 _
  have h_step_8984 : E.S.aux_sym_195.aux_sym_10069 (E.auxDef_4623 u) = 0 := aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs74.aux_eq_zero_lem_582 E.S.aux_sym_195 _
  have hL := E.S.aux_sym_195.dist_le_lem_354 (auxDef_1587 F (aux_sym_9758 F j)) F.Y aux_sym_1930
  have hR := E.S.aux_sym_195.dist_le_lem_147 F.Y aux_sym_1930 h_step_8984
  have h_step_12727 : dist (E.auxDef_4623 u') AuxNs423.o ≤ E.A * N := by
    refine le_trans (le_of_eq (E.S.aux_sym_195.dist_eq_lem_21 _)) ?_
    refine (aux_sym_6440.aux_le_lem_2853 E.S.aux_sym_195.aux_sym_1852 _).trans ?_
    rw [aux_eq_lem_14871]
    exact mul_le_mul_of_nonneg_left aux_sym_6170 (NNReal.coe_nonneg _)
  have hdn : dist (E.auxDef_4623 u') (E.auxDef_4623 u) ≤ E.A * ε := by
    refine (aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs74.dist_le_lem_381 E.S.aux_sym_195 _ _).trans ?_
    rw [aux_sym_10020.aux_sym_9889]
    exact mul_le_mul_of_nonneg_left aux_sym_2935 (NNReal.coe_nonneg _)
  have hε0 : 0 ≤ ε := le_trans dist_nonneg aux_sym_5730
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have h_step_45916 : 0 < E.g.β := by
    obtain ⟨⟨_, hW'⟩, _⟩ := E.aux_sym_7415
    obtain ⟨_, _, h_step_49283, _, _⟩ := hW'
    have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
    linarith [(one_le_pow₀ aux_sym_9572 : (1 : ℝ) ≤ E.sc.T ^ E.aux_sym_2847), h_step_49283]
  have hA : (E.A : ℝ) ≤ E.g.β * E.Z := by
    show ((E.g.β * E.Z).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by positivity)]
  have h_step_37854 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have aux_sym_6804 : 0 ≤ N := by positivity
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.aux_sym_4649
  have aux_sym_4271 : N ≤ 3 * E.Z ^ κ * E.Z ^ 2 := by
    rw [h_step_50861]
    nlinarith
  have h_step_1067 : (12 : ℝ) ≤ E.Z ^ 4 := by
    have : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) this 4]
  have hfin : 4 * E.A * N * ε ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc 4 * E.A * N * ε ≤ 4 * (E.g.β * E.Z) * (3 * E.Z ^ κ * E.Z ^ 2) * (E.Z ^ (k + κ + 7))⁻¹ := by
          gcongr
      _ = 12 * E.g.β * (E.Z ^ k * E.Z ^ 4)⁻¹ := by
          field_simp
          ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
          have h4 : 12 * (E.Z ^ 4)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            exact h_step_1067
          rw [mul_inv]
          calc 12 * E.g.β * ((E.Z ^ k)⁻¹ * (E.Z ^ 4)⁻¹) = E.g.β * (E.Z ^ k)⁻¹ * (12 * (E.Z ^ 4)⁻¹) := by ring
            _ ≤ E.g.β * (E.Z ^ k)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left h4 (mul_nonneg h_step_45916.le (by positivity))
            _ = E.g.β * (E.Z ^ k)⁻¹ := by ring
  have key : E.S.b (auxDef_1587 F (aux_sym_9758 F j)) (E.auxDef_4623 u') - E.S.b F.Y (E.auxDef_4623 u) ≤ 4 * E.A * N * ε := by
    have e1 : E.S.b (auxDef_1587 F (aux_sym_9758 F j)) (E.auxDef_4623 u') - E.S.b F.Y (E.auxDef_4623 u') ≤
        2 * dist (auxDef_1587 F (aux_sym_9758 F j)) F.Y * dist (E.auxDef_4623 u') AuxNs423.o := (abs_le.mp hL).2
    have e2 : E.S.b F.Y (E.auxDef_4623 u') - E.S.b F.Y (E.auxDef_4623 u) ≤
        2 * aux_sym_2804 F.Y * dist (E.auxDef_4623 u') (E.auxDef_4623 u) := (abs_le.mp hR).2
    have t1 : 2 * dist (auxDef_1587 F (aux_sym_9758 F j)) F.Y * dist (E.auxDef_4623 u') AuxNs423.o ≤ 2 * ε * (E.A * N) := by
      gcongr
    have t2 : 2 * aux_sym_2804 F.Y * dist (E.auxDef_4623 u') (E.auxDef_4623 u) ≤ 2 * N * (E.A * ε) := by
      gcongr
    nlinarith
  show E.S.b (auxDef_1587 F (aux_sym_9758 F j)) (E.auxDef_4623 u') - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (E.auxDef_4623 u)
  linarith

end aux_sym_10207.AuxNs3964.AuxNs3204

end
