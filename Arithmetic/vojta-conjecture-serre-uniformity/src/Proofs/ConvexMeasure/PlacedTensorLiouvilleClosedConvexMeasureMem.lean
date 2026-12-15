module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLocal2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs786
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

section Closed
variable {T : Closed2} {ρ : Type} [Fintype ρ]

theorem convex_measure_mem_lem_400 (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.suppSumDef v ∈ T.C ρ := T.matrix_mem_fld_2 _ U h

theorem convex_measure_le_lem_3976 : T.o ∈ T.C Unit := by
  have h : T.o.pow Unit ∈ T.C Unit := Closed2.convex_measure_le_lem_3976
  rwa [matrix_mem_lem_262] at h

theorem convex_measure_eq_lem_5858 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.tensorPower t (U.suppSumDef v) = (T.tensorPower t U).suppSumDef v := Closed2.convex_measure_eq_of_matrix_lem_154 t _ h

theorem convex_measure_eq_lem_530 {P P' V : T.Sub ρ} (hP : T.ConvexMeasureNs26 P) (hP' : T.ConvexMeasureNs26 P') (hV : V ∈ T.C ρ) (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (val_fld_2606 : 0 ≤ ϑ) : T.rel P' (T.coreArithmeticDef_804 ϑ (P ⊔ V)) =
      T.rel (T.tensorPower φ P') (P ⊔ (T.tensorPower φ V ⊔ T.tensorPower (φ + ϑ) (T.o.pow ρ))) := by
  have ho : T.o.pow ρ ∈ T.C ρ := Closed2.convex_measure_le_lem_3976
  have h_eq_hyp_4950 := T.submodule_lt_lem_10 ϑ _ ho
  have h_step_hyp_10226 : P ⊔ V ∈ T.C ρ := (T.C ρ).sup_mem hP.1 hV
  have hX : T.tensorPower φ V ⊔ T.tensorPower (φ + ϑ) (T.o.pow ρ) ≤ T.tensorPower φ (T.o.pow ρ) :=
    sup_le ((Closed2.submodule_abs_le_lem_32 φ hV ho).2 hVo) (Closed2.convex_measure_le_lem_3892 (by linarith) ho)
  have e : (P ⊔ (T.tensorPower φ V ⊔ T.tensorPower (φ + ϑ) (T.o.pow ρ))) ⊓ T.tensorPower φ (T.o.pow ρ) = T.tensorPower φ (T.coreArithmeticDef_804 ϑ (P ⊔ V)) := by
    rw [sup_comm P, sup_inf_assoc_of_le _ hX, hP.2.2 φ hφ, Closed2.coreArithmeticDef_804, Closed2.convex_measure_eq_lem_2176 φ h_step_hyp_10226 h_eq_hyp_4950,
      Closed2.convex_measure_eq_lem_2176 φ hP.1 hV, Closed2.core_arithmetic_eq_lem_15122 φ ϑ ho]
    ac_rfl
  have hle : T.tensorPower φ P' ≤ T.tensorPower φ (T.o.pow ρ) := (Closed2.submodule_abs_le_lem_32 φ hP'.1 ho).2 hP'.2.1
  have h_le_hyp_860 : T.coreArithmeticDef_804 ϑ (P ⊔ V) ∈ T.C ρ := (T.C ρ).sup_mem h_step_hyp_10226 h_eq_hyp_4950
  rw [← Closed2.convex_measure_eq_lem_4098 φ hP'.1 h_le_hyp_860, ← e]
  refine T.toCoreArithmeticNs3730.matrix_linear_le_lem_34 ?_
  rw [inf_comm _ (T.tensorPower φ (T.o.pow ρ)), ← inf_assoc, inf_eq_left.2 hle]

def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.tensorPower (ϑ * ((i : ℕ) + 1)) (V i)) ⊔ T.tensorPower (ϑ * (n + 1)) (T.o.pow ρ)

theorem convex_measure_le_of_sum_lem_28 {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.ConvexMeasureNs26 (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ) (h_dvd_hyp_170 : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (val_fld_2606 : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.tensorPower (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.coreArithmeticDef_804 ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho : T.o.pow ρ ∈ T.C ρ := Closed2.convex_measure_le_lem_3976
  have hVo : ∀ i, V i ≤ T.o.pow ρ := fun i => (h_dvd_hyp_170 i).trans (hP _).2.1
  set N := low (P 0) V ϑ with hN
  let A : ℕ → T.Sub ρ := fun k => N ⊔ (Finset.range (k + 1)).sup fun i => T.tensorPower (ϑ * i) (P i)
  have hA : Monotone A := fun k k' h =>
    sup_le_sup_left (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))) N
  have up : ∀ i : Fin n, A i ≤ P i ⊔ (T.tensorPower (ϑ * ((i : ℕ) + 1)) (V i) ⊔
      T.tensorPower (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ)) := fun i => by
    have log_eventually_lem_8 : ∀ m : ℕ, (i : ℕ) < m → T.tensorPower (ϑ * (m + 1)) (T.o.pow ρ) ≤ T.tensorPower (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ) :=
      fun m hm => Closed2.convex_measure_le_lem_3892 (by
        have : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
        nlinarith) ho
    refine sup_le (sup_le (sup_le (le_sup_of_le_left (mono 0 i i.1.zero_le i.2.le)) (Finset.sup_le fun k _ => ?_))
      (le_sup_of_le_right (le_sup_of_le_right (log_eventually_lem_8 n i.2)))) (Finset.sup_le fun k hk => le_sup_of_le_left ?_)
    · rcases lt_trichotomy k i with h | rfl | h
      · exact le_sup_of_le_left ((T.polynomial_rings_le_lem_388 _ (by positivity) _ (hV k)).trans ((h_dvd_hyp_170 k).trans (mono _ _ h i.2.le)))
      · exact le_sup_of_le_right le_sup_left
      · exact le_sup_of_le_right (le_sup_of_le_right (((Closed2.submodule_abs_le_lem_32 _ (hV k) ho).2 (hVo k)).trans (log_eventually_lem_8 k h)))
    · exact (T.polynomial_rings_le_lem_388 _ (by positivity) _ (hP k).1).trans
        (mono k i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i.2.le)
  have term : ∀ i : Fin n, T.rel (P (i + 1)) (T.coreArithmeticDef_804 ϑ (P i ⊔ V i)) ≤ T.rel (A (i + 1)) (A i) := fun i => by
    rw [convex_measure_eq_lem_530 (hP i) (hP (i + 1)) (hV i) (hVo i) (φ := ϑ * ((i : ℕ) + 1)) (by positivity) val_fld_2606]
    refine (T.toCoreArithmeticNs3730.convex_measure_le_lem_3936 _ (up i)).trans (T.toCoreArithmeticNs3730.convex_measure_le_lem_2076 (le_sup_of_le_right ?_) _)
    have h := Finset.le_sup (f := fun k : ℕ => T.tensorPower (ϑ * k) (P k)) (Finset.self_mem_range_succ (i + 1))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  calc _ ≤ ∑ i : Fin n, T.rel (A (i + 1)) (A i) := Finset.sum_le_sum fun i _ => term i
    _ = T.rel (A n) (A 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (A (i + 1)) (A i)), sum_mem_of_mono_lem_6 T.toCoreArithmeticNs3730 hA]
    _ ≤ T.rel (N ⊔ B) N := (T.toCoreArithmeticNs3730.convex_measure_le_lem_3936 _ le_sup_left).trans <| T.toCoreArithmeticNs3730.convex_measure_le_lem_2076
      (sup_le_sup_left (Finset.sup_le fun k hk => hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) N) N
    _ = _ := T.toCoreArithmeticNs3730.core_arithmetic_eq_lem_5254 B N

theorem convex_measure_le_lem_1006 {M : ConvexMeasureNs826.{0} ℚ} (b : ConvexMeasureNs1244 M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.IsPolynomialRingsExistsPred102 U).suppSumDef v ≤ b.IsPolynomialRingsExistsPred102 (U.suppSumDef fun j => (v j : ℚ)) := b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : Full} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem convex_measure_exists_lem_212 {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) : Z.J s = diff_matrix_det_eq_lem s.v (fun i => Z.F (s.x i)) s.β :=
  (Z.rep.deg s hs).symm.trans (convex_measure_eq_lem_5310 Z.F s)

include hℓ in
theorem tendsto_eq_lem_630 {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.tensorPower (-a) (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (primePrimeDef_28 s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (submodule_abs_le_of_matrix_lem s.v fun i => D.R.T.tensorPower (-s.β i) (D.R.U (s.x i))) = ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  have core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 s.v := hs.2
  have hrk : (fun a => D.R.T.artinGaloisDef_56 (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (primePrimeDef_28 s.v (fun i => Z.F (s.x i)) s.β a)) -
      if a < 0 then (Fintype.card ρ : ℝ) else 0) = IsMatrixCardMatrixLtPred s.v (fun i => Z.F (s.x i)) s.β :=
    funext fun a => by rw [convex_measure_lt_lem_248, (D.primePrimeDef_18.pure _).2]
  obtain ⟨B, h_step_hyp_30772, hB, hvol⟩ := Closed2.card_integral_exists_of_integrable_lem
    (A := fun a => D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (primePrimeDef_28 s.v (fun i => Z.F (s.x i)) s.β a)) (fun a => (D.primePrimeDef_18.pure _).1)
    (fun _ _ h => D.primePrimeDef_18.IsPolynomialRingsExistsPred102.monotone (convex_measure_lt_lem_342 s.v (fun i => Z.F (s.x i)) s.β h))
    (by rw [hrk]; exact integrable_eq_lem_80 Z.rep.mass core_arithmetic_eq_lem_15176 _ _)
  have mvpoly_poly_ideal_exists_lem_42 := fun a => hB.2.1 _ ⟨a, rfl⟩
  have h_step_hyp_53834 : ∀ i, D.R.U (s.x i) ∈ D.R.T.L Unit := fun i => D.R.convex_measure_mem_lem_134 (hs.1 i)
  have hn := D.R.T.toConvexMeasureNs1682.abs_le_lem_318 (matrix_mem_lem_40 core_arithmetic_eq_lem_15176) fun i => Closed2.tendsto_mem_lem_8 (-s.β i) (h_step_hyp_53834 i)
  have hle : (submodule_abs_le_of_matrix_lem s.v fun i => D.R.T.tensorPower (-s.β i) (D.R.U (s.x i))) ≤ B := matrix_linear_le_lem fun i => by
    have hU := D.R.T.prop_fld_1106 _ (h_step_hyp_53834 i)
    have hsup := D.R.convex_measure_eq_lem_6252 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 (Z.matrix_prime_eq_lem hℓ D.R) (hs.1 i)
    have hB' := D.R.T.submodule_lt_lem_10 (s.β i) _ hB.1
    have h₁ : D.R.U (s.x i) ≤ D.R.U (s.x i) ⊓ (D.R.T.tensorPower (s.β i) B).tensorLiouvilleDef_10 (Matrix.of fun j _ => s.v j i) := by
      refine hsup.2.2 _ (D.R.T.convex_measure_prop_of_matrix_lem_4 _ _ hU _ hB') ?_
      rintro _ ⟨a, rfl⟩
      refine le_inf (hsup.2.1 _ ⟨a, rfl⟩) (matrix_iff_lem_18.1 ?_)
      have hb := (D.primePrimeDef_18.pure ((Z.F (s.x i)).step a)).1.1
      have hS := (D.primePrimeDef_18.pure (primePrimeDef_28 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))).1.1
      have h₂ : (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.F (s.x i)).step a)).suppSumDef (fun j => s.v j i) ≤
          D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (primePrimeDef_28 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i)) := by
        refine (convex_measure_le_lem_1006 D.primePrimeDef_18 _ _).trans (D.primePrimeDef_18.IsPolynomialRingsExistsPred102.monotone ?_)
        simpa only [add_sub_cancel_right] using convex_measure_le_of_matrix_lem_2 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i) i
      calc suppSumDef (fun j => s.v j i) (D.R.T.tensorPower (-a) (D.R.convex_measure_eq_lem_4730 (s.x i) a))
          = D.R.T.tensorPower (-a) ((D.primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.F (s.x i)).step a)).suppSumDef fun j => s.v j i) := by
            rw [convex_measure_eq_lem_5858 _ _ hb, D.prop_fld_1960 _ _ (hs.1 i)]
        _ ≤ D.R.T.tensorPower (-a) (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (primePrimeDef_28 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))) :=
            (Closed2.submodule_abs_le_lem_32 _ (convex_measure_mem_lem_400 _ hb) hS).2 h₂
        _ = D.R.T.tensorPower (s.β i) (D.R.T.tensorPower (-(a + s.β i)) _) := by
            rw [← Closed2.core_arithmetic_eq_lem_15122 _ _ hS]
            congr 1
            ring
        _ ≤ _ := (Closed2.submodule_abs_le_lem_32 _ (D.R.T.submodule_lt_lem_10 _ _ hS) hB.1).2 (mvpoly_poly_ideal_exists_lem_42 _)
    have h₃ : (D.R.U (s.x i)).suppSumDef (fun j => s.v j i) ≤ D.R.T.tensorPower (s.β i) B := matrix_iff_lem_18.2 (h₁.trans inf_le_right)
    rw [← convex_measure_eq_lem_5858 _ _ hU]
    refine ((Closed2.submodule_abs_le_lem_32 _ (convex_measure_mem_lem_400 _ hU) hB').2 h₃).trans_eq ?_
    rw [← Closed2.core_arithmetic_eq_lem_15122 _ _ hB.1, neg_add_cancel, Closed2.convex_measure_mem_lem_46 hB.1]
  refine ⟨B, mvpoly_poly_ideal_exists_lem_42, ?_⟩
  have hidx := Closed2.convex_measure_eq_lem_4834 h_step_hyp_30772 hn
  rw [Closed2.IsArtinGaloisLtPred2, D.R.T.convex_measure_eq_zero_lem_766 hle, ENNReal.toReal_zero, sub_zero, D.R.value s hs, hvol, hrk, ← diff_matrix_det_eq_lem,
    ← convex_measure_exists_lem_212 hs] at hidx
  have hfin := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨(D.R.T.fin B h_step_hyp_30772).1, (D.R.T.fin _ hn).2⟩) (D.R.T.toCoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _)
  rw [← hidx, ENNReal.ofReal_toReal hfin]

end ConvexMeasureNs786
end PlacedTensorLiouville
