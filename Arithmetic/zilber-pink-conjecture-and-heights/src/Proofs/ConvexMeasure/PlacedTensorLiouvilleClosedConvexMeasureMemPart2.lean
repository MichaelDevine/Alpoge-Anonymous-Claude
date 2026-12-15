module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart5
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLocal2Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs786
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

section Closed
variable {T : Closed2} {ρ : Type} [Fintype ρ]

theorem convex_measure_mem_lem_400 (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.suppSumDef v ∈ T.C ρ :=
  T.matrix_mem_fld_2 _ U h
theorem convex_measure_le_lem_3976 : T.o ∈ T.C Unit := by
  simpa only [Closed2.matrix_mem_lem_262] using Closed2.convex_measure_le_lem_3976 (T := T) (ι := Unit)
theorem convex_measure_eq_lem_5858 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.tensorPower t (U.suppSumDef v) = (T.tensorPower t U).suppSumDef v :=
  Closed2.convex_measure_eq_of_matrix_lem_154 t _ h
theorem convex_measure_eq_lem_530 {P P' V : T.Sub ρ} (hP : T.ConvexMeasureNs26 P) (hP' : T.ConvexMeasureNs26 P') (hV : V ∈ T.C ρ)
    (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (val_fld_2606 : 0 ≤ ϑ) : T.rel P' (T.coreArithmeticDef_804 ϑ (P ⊔ V)) =
      T.rel (T.tensorPower φ P') (P ⊔ (T.tensorPower φ V ⊔ T.tensorPower (φ + ϑ) (T.o.pow ρ))) := by
  have ho := Closed2.convex_measure_le_lem_3976 (T := T) (ι := ρ)
  have h_step_hyp_10226 := (T.C ρ).sup_mem hP.1 hV
  rw [Closed2.coreArithmeticDef_804, ← Closed2.convex_measure_eq_lem_4098 φ hP'.1 ((T.C ρ).sup_mem h_step_hyp_10226 (T.submodule_lt_lem_10 ϑ _ ho)),
    Closed2.convex_measure_eq_lem_2176 φ h_step_hyp_10226 (T.submodule_lt_lem_10 ϑ _ ho), Closed2.convex_measure_eq_lem_2176 φ hP.1 hV, ← Closed2.core_arithmetic_eq_lem_15122 φ ϑ ho,
    sup_assoc]
  refine T.matrix_linear_le_lem_34 ?_
  rw [← hP.2.2 φ hφ, inf_comm P, inf_sup_assoc_of_le P (sup_le ((Closed2.submodule_abs_le_lem_32 φ hV ho).2 hVo)
    (Closed2.convex_measure_le_lem_3892 (by linarith) ho)), ← inf_assoc,
    inf_eq_left.2 ((Closed2.submodule_abs_le_lem_32 φ hP'.1 ho).2 hP'.2.1)]
def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.tensorPower (ϑ * ((i : ℕ) + 1)) (V i)) ⊔
    T.tensorPower (ϑ * (n + 1)) (T.o.pow ρ)

theorem convex_measure_le_of_sum_lem_28 {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.ConvexMeasureNs26 (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ)
    (h_dvd_hyp_170 : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (val_fld_2606 : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.tensorPower (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.coreArithmeticDef_804 ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho := Closed2.convex_measure_le_lem_3976 (T := T) (ι := ρ)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → T.Sub ρ, F = fun k =>
      low (P 0) V ϑ ⊔ (Finset.range k).sup fun j => T.tensorPower (ϑ * ((j : ℝ) + 1)) (P (j + 1)) := ⟨_, rfl⟩
  have hFs : ∀ k, F (k + 1) = F k ⊔ T.tensorPower (ϑ * ((k : ℝ) + 1)) (P (k + 1)) := fun k => by
    simp only [hF, Finset.range_add_one, Finset.sup_insert]
    ac_rfl
  have hmono : Monotone F := monotone_nat_of_le_succ fun k => by rw [hFs]; exact le_sup_left
  have h0 : F 0 = low (P 0) V ϑ := by simp [hF]
  have hlast : F n ≤ B ⊔ low (P 0) V ϑ := by
    rw [hF]
    exact sup_le le_sup_right (Finset.sup_le fun j hj =>
      le_sup_of_le_left (by exact_mod_cast hB (j + 1) (Finset.mem_range.1 hj)))
  have h_abs_hyp_36 : ∀ i : Fin n, T.rel (P (i + 1)) (T.coreArithmeticDef_804 ϑ (P i ⊔ V i)) ≤ T.rel (F (i + 1)) (F i) := by
    intro i
    have hi : (i : ℕ) < n := i.2
    have hφ : 0 ≤ ϑ * (((i : ℕ) : ℝ) + 1) := mul_nonneg val_fld_2606 (by positivity)
    have core_arithmetic_prop_lem_2620 : (((i : ℕ) : ℝ) + 1) ≤ n := by exact_mod_cast hi
    rw [convex_measure_eq_lem_530 (hP i) (hP (i + 1)) (hV i) ((h_dvd_hyp_170 i).trans (hP _).2.1) hφ val_fld_2606, hFs,
      sup_comm (F _), T.matrix_linear_eq_lem_12718]
    refine T.convex_measure_le_lem_3936 _ ?_
    rw [hF]
    simp only [low]
    refine sup_le (sup_le (sup_le ?_ (Finset.sup_le fun j _ => ?_)) ?_)
      (Finset.sup_le fun j hj => ?_)
    · exact le_sup_of_le_left (mono 0 i (Nat.zero_le _) hi.le)
    · rcases lt_trichotomy (j : ℕ) i with h | h | h
      · refine le_sup_of_le_left ((T.polynomial_rings_le_lem_388 _ (mul_nonneg val_fld_2606 (by positivity)) _ (hV j)).trans
          ((h_dvd_hyp_170 j).trans (mono _ _ (by omega) hi.le)))
      · obtain rfl : j = i := Fin.ext h
        exact le_sup_of_le_right le_sup_left
      · have hji : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        refine le_sup_of_le_right (le_sup_of_le_right
          (((Closed2.submodule_abs_le_lem_32 _ (hV j) ho).2 ((h_dvd_hyp_170 j).trans (hP _).2.1)).trans
            (Closed2.convex_measure_le_lem_3892 ?_ ho)))
        nlinarith
    · exact le_sup_of_le_right (le_sup_of_le_right (Closed2.convex_measure_le_lem_3892 (by nlinarith) ho))
    · have hj' := Finset.mem_range.1 hj
      exact le_sup_of_le_left ((T.polynomial_rings_le_lem_388 _ (mul_nonneg val_fld_2606 (by positivity)) _ (hP _).1).trans
        (mono _ _ (by omega) hi.le))
  refine (Finset.sum_le_sum fun i _ => h_abs_hyp_36 i).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (F (i + 1)) (F i)) n, sum_mem_of_mono_lem_6 _ hmono n, h0,
    ← T.matrix_linear_eq_lem_12718 B]
  exact T.convex_measure_le_lem_2076 hlast _
theorem convex_measure_le_lem_1006 {M : ConvexMeasureNs826.{0} ℚ} (b : ConvexMeasureNs1244 M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.IsPolynomialRingsExistsPred102 U).suppSumDef v ≤ b.IsPolynomialRingsExistsPred102 (U.suppSumDef fun j => (v j : ℚ)) :=
  b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : Full} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ]

theorem convex_measure_exists_lem_212 {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) :
    Z.J s = diff_matrix_det_eq_lem s.v (fun i => Z.F (s.x i)) s.β :=
  ((convex_measure_eq_lem_5310 Z.F s).symm.trans (Z.rep.deg s hs)).symm
include hℓ in
theorem tendsto_eq_lem_630 {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.tensorPower (-a) (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (primePrimeDef_28 s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (submodule_abs_le_of_matrix_lem s.v fun i => D.R.T.tensorPower (-s.β i) (D.R.U (s.x i))) =
      ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ → D.R.T.Sub ρ,
      A = fun a => D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (primePrimeDef_28 s.v (fun i => Z.F (s.x i)) s.β a) := ⟨_, rfl⟩
  have pure : ∀ a, D.R.T.ConvexMeasureNs26 (A a) := fun a => by rw [hA]; exact (D.primePrimeDef_18.pure _).1
  have anti : Antitone A := fun a a' h => by
    rw [hA]; exact D.primePrimeDef_18.IsPolynomialRingsExistsPred102.monotone (convex_measure_lt_lem_342 _ _ _ h)
  have rk : ∀ b, D.R.T.artinGaloisDef_56 (A b) - (if b < 0 then (Fintype.card ρ : ℝ) else 0) =
      IsMatrixCardMatrixLtPred s.v (fun i => Z.F (s.x i)) s.β b := fun b => by
    rw [ConvexMeasureNs786.convex_measure_lt_lem_248, hA, (D.primePrimeDef_18.pure _).2]
  have int : Integrable fun b => D.R.T.artinGaloisDef_56 (A b) - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
    simpa only [rk] using integrable_eq_lem_80 Z.rep.mass hs.2 (fun i => Z.F (s.x i)) s.β
  obtain ⟨n, hn, sup, convex_measure_eq_lem_7024⟩ := Closed2.card_integral_exists_of_integrable_lem pure anti int
  have prop_fld_2238 : n ∈ D.R.T.C ρ := D.R.T.prop_fld_1106 ρ hn
  refine ⟨n, fun a => by simpa only [hA] using sup.2.1 _ ⟨a, rfl⟩, ?_⟩
  have hU : ∀ i, D.R.U (s.x i) ∈ D.R.T.C Unit := fun i => D.R.mem _ (hs.1 i)
  have le : submodule_abs_le_of_matrix_lem s.v (fun i => D.R.T.tensorPower (-s.β i) (D.R.U (s.x i))) ≤ n := by
    refine matrix_linear_le_lem fun i => ?_
    have hx := hs.1 i
    have csup := D.R.convex_measure_eq_lem_6252 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 (Z.matrix_prime_eq_lem hℓ D.R) hx
    have mem : ∀ b, D.R.convex_measure_eq_lem_4730 (s.x i) b ∈ D.R.T.C Unit := fun b => by
      rw [← D.prop_fld_1960 _ b hx]
      exact (D.primePrimeDef_18.pure _).1.1
    have hn' := D.R.T.submodule_lt_lem_10 (s.β i) n prop_fld_2238
    have witt_subspace_le_of_fin_place_ideal_lem_2 : (D.R.U (s.x i)).suppSumDef (fun j => s.v j i) ≤ D.R.T.tensorPower (s.β i) n := by
      refine matrix_iff_lem_18.2 ((csup.2.2 _ (D.R.T.convex_measure_prop_of_matrix_lem_4 _ _ (hU i) _ hn')
        (Set.forall_mem_range.2 fun b => le_inf (csup.2.1 _ ⟨b, rfl⟩) (matrix_iff_lem_18.1 ?_))).trans
          inf_le_right)
      change (D.R.T.tensorPower (-b) (D.R.convex_measure_eq_lem_4730 (s.x i) b)).suppSumDef (fun j => s.v j i) ≤ _
      have col : (D.R.convex_measure_eq_lem_4730 (s.x i) b).suppSumDef (fun j => s.v j i) ≤ A (b + s.β i) := by
        rw [← D.prop_fld_1960 _ b hx, hA]
        refine (convex_measure_le_lem_1006 D.primePrimeDef_18 _ _).trans (D.primePrimeDef_18.IsPolynomialRingsExistsPred102.monotone ?_)
        simpa only [add_sub_cancel_right] using
          convex_measure_le_of_matrix_lem_2 s.v (fun i => Z.F (s.x i)) s.β (b + s.β i) i
      rw [← convex_measure_eq_lem_5858 (-b) _ (mem b)]
      refine ((Closed2.submodule_abs_le_lem_32 _ (convex_measure_mem_lem_400 _ (mem b)) (pure _).1).2 col).trans ?_
      rw [show -b = s.β i + -(b + s.β i) by ring, Closed2.core_arithmetic_eq_lem_15122 _ _ (pure _).1]
      exact (Closed2.submodule_abs_le_lem_32 _ (D.R.T.submodule_lt_lem_10 _ _ (pure _).1) prop_fld_2238).2 (sup.2.1 _ ⟨_, rfl⟩)
    have IsIdealCardAbsExistsPred := (Closed2.submodule_abs_le_lem_32 (-s.β i) (convex_measure_mem_lem_400 _ (hU i)) hn').2 witt_subspace_le_of_fin_place_ideal_lem_2
    rw [← Closed2.core_arithmetic_eq_lem_15122 _ _ prop_fld_2238, neg_add_cancel, Closed2.convex_measure_mem_lem_46 prop_fld_2238] at IsIdealCardAbsExistsPred
    exact (convex_measure_eq_lem_5858 _ _ (hU i)).ge.trans IsIdealCardAbsExistsPred
  have h_mem_hyp_2074 : submodule_abs_le_of_matrix_lem s.v (fun i => D.R.T.tensorPower (-s.β i) (D.R.U (s.x i))) ∈ D.R.T.L ρ :=
    D.R.T.toConvexMeasureNs1682.abs_le_lem_318 (matrix_mem_lem_40 hs.2) fun i => Closed2.tendsto_mem_lem_8 _ (D.R.convex_measure_mem_lem_134 (hs.1 i))
  have hvol : D.R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n = Z.J s := by
    rw [convex_measure_eq_lem_7024, convex_measure_exists_lem_212 hs, diff_matrix_det_eq_lem]
    exact integral_congr_ae (Filter.Eventually.of_forall rk)
  have fin : D.R.T.rel n (submodule_abs_le_of_matrix_lem s.v fun i => D.R.T.tensorPower (-s.β i) (D.R.U (s.x i))) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(D.R.T.fin n hn).1, (D.R.T.fin _ h_mem_hyp_2074).2⟩)
      (D.R.T.convex_measure_le_lem_2974 _ _ _)
  have e := Closed2.convex_measure_eq_lem_4834 hn h_mem_hyp_2074
  rw [Closed2.IsArtinGaloisLtPred2, D.R.T.convex_measure_eq_zero_lem_766 le, ENNReal.toReal_zero, sub_zero, hvol, D.R.value s hs] at e
  rw [← e, ENNReal.ofReal_toReal fin]
end ConvexMeasureNs786
end PlacedTensorLiouville
