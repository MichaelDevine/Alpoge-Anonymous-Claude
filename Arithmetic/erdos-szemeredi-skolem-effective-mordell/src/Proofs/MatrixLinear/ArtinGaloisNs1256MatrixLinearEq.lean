module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinearMvpolyPart2
public import Proofs.ArtinGalois.ArtinGaloisNs1256MvpolyPolySubmodule

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm MatrixLinearNs158

attribute [local instance] ArtinGaloisNs80.mvpolyPolyDef_1236 ArtinGaloisNs80.mvpolyPolyDef_1294

theorem matrix_linear_eq_lem_2118 : IsMatrixLinearEqPred890 := by
  intro h_step_hyp_13306 hCS G G' matrix_eq_zero_lem_168 hS h_le_hyp_9524 h_step_hyp_34482 E g ι _ w hw
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hA : PolynomialRingsNs10.CoreArithmeticNs1630 G := hS.1.1
  have hR : PolynomialRingsNs10.WittSubspaceNs60 G := hS.1.2.1
  have hQ : PolynomialRingsNs10.Quot G := hS.1.2.2.2.2.1
  obtain ⟨M⟩ := h_le_hyp_9524 E g ι w hw
  have h1 : G g ≤ G^[1] g := le_rfl
  have h_step_hyp_54196 : 1000 ≤ G^[2] g := hG.core_arithmetic_le_lem_2840 g
  have h2 : 2 * G g + 1 ≤ G^[3] g := by
    have := hG.log_le_lem_14 (hG.log_le_lem_14 h1 h1) (le_trans (by norm_num) h_step_hyp_54196 : 1 ≤ G^[2] g)
    rw [two_mul]; exact this
  have h_dvd_hyp_98 : 8 * G g ^ 2 ≤ G^[3] g := by
    have hsq : G g ^ 2 ≤ G^[2] g := by rw [sq]; exact hG.tensor_liouville_le_lem_8 h1 h1
    exact hG.tensor_liouville_le_lem_8 (le_trans (by norm_num) h_step_hyp_54196 : 8 ≤ G^[2] g) hsq
  have hdim : M.dim ≤ G^[6] g := M.size.1.trans (hG.up h1 (by norm_num))
  have IsPolyCoeffNatDegLePred6 : M.minimal.natDegree ≤ G^[6] g := M.size.2.2.2.2.2.1.1.trans (hG.up h1 (by norm_num))
  have hsize : G (2 * G g + 1) ≤ G^[6] g := hG.up (hG.abelian_heights_le_lem_2 h2) (by norm_num)
  have hdisc : ∀ k, Bounded2 (G^[k] (G^[6] g)) M.matrix_linear_eq_lem_10600 := fun k =>
    mvpoly_poly_le_lem_296 ((hG.up h_dvd_hyp_98 (by norm_num)).trans (hG.core_arithmetic_le_lem_262 k _)) M.nat_deg_le_lem_74
  have h_step_hyp_14018 : map (algebraMap ℤ ℚ) M.matrix_linear_eq_lem_10600 ≠ 0 := fun h =>
    M.polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero]))
  have core_arithmetic_exists_lem_630 : ∀ k (O O' : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)), M.IsMvpolyPolySubmoduleExistsPred12 (G^[k] (G^[6] g)) O →
      M.order ≤ O → (O' : Set (gen w)) = convexMeasureDef_76 (IsAbsMvpolyPolyExistsPred O (map (algebraMap ℤ ℚ) M.matrix_linear_eq_lem_10600)) →
      M.IsMvpolyPolySubmoduleExistsPred12 (G^[k + 1] (G^[6] g)) O' := fun k O O' hP h_le_hyp_7466 h_eq_hyp_4800 => by
    rw [Function.iterate_succ_apply']; exact M.artin_galois_prop_of_mvpoly_poly_lem_160 G h_step_hyp_34482 (hdisc k) hP h_le_hyp_7466 h_eq_hyp_4800
  have hchain : ∃ j ≤ M.mvpolyPolyDef_8.dim * (map (algebraMap ℤ ℚ) M.matrix_linear_eq_lem_10600).totalDegree,
      ∃ O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w), M.IsMvpolyPolySubmoduleExistsPred12 (G^[j] (G^[6] g)) O ∧ M.order ≤ O ∧
        (Subalgebra.toSubmodule O).FG ∧ ∀ x : gen w, IsIntegral (MvPolynomial (Fin M.dim) ℚ) x → x ∈ O :=
    matrix_linear_prop_of_mvpoly_poly_lem_20 h_step_hyp_13306 hCS G M.IsMvpolyPolySubmoduleExistsPred12 (G^[6] g) M.mvpolyPolyDef_8.dim M.mvpolyPolyDef_8.basis
      (map (algebraMap ℤ ℚ) M.matrix_linear_eq_lem_10600) M.order M.mvpoly_poly_inj_eq_lem M.mvpoly_poly_lin_indep_eq_lem_4 M.mvpoly_poly_submodule_eq_lem_8 h_step_hyp_14018
      (fun _ hx => M.linear_recurrence_mem_of_mvpoly_poly_lem_2 hx) M.mvpoly_poly_submodule_exists_lem_32 (M.artin_galois_prop_of_nat_deg_lem_16 G hR hdim IsPolyCoeffNatDegLePred6 hsize) core_arithmetic_exists_lem_630
  obtain ⟨j, hj, O, ⟨z, hz, sumDef_588⟩, -, hfg, core_arithmetic_eq_lem_7230⟩ := hchain
  have h_le_hyp_950 : j + 8 ≤ G^[99] g := by
    have h_tot_deg_le_hyp_62 : (map (algebraMap ℤ ℚ) M.matrix_linear_eq_lem_10600).totalDegree ≤ 8 * G g ^ 2 := M.supp_tot_deg_le_lem
    have hpd : M.mvpolyPolyDef_8.dim ≤ G g := by rw [M.mvpoly_poly_nat_deg_eq_lem]; exact M.size.2.2.2.2.2.1.1
    have hj' : j ≤ G g * (8 * G g ^ 2) := hj.trans (Nat.mul_le_mul hpd h_tot_deg_le_hyp_62)
    have mvpoly_poly_tot_deg_le_lem_206 : G g * (8 * G g ^ 2) ≤ G^[4] g := hG.tensor_liouville_le_lem_8 (hG.up h1 (by norm_num)) h_dvd_hyp_98
    have h_eq_hyp_8048 : 8 ≤ G^[4] g := hG.up (le_trans (by norm_num) h_step_hyp_54196 : 8 ≤ G^[2] g) (by norm_num)
    exact (hG.log_le_lem_14 (hj'.trans mvpoly_poly_tot_deg_le_lem_206) h_eq_hyp_8048).trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  have h_card_le_hyp_212 : G^[j + 8] g ≤ G' g := by
    have := matrix_eq_zero_lem_168.2 g
    rw [Function.iterate_one] at this
    exact (hG.core_arithmetic_le_lem_2330 h_le_hyp_950 le_rfl).trans this
  have h_le_hyp_3750 : G^[j] (G^[6] g) = G^[j + 6] g := (Function.iterate_add_apply G j 6 g).symm
  have h_step_hyp_40434 : G (G (G^[j] (G^[6] g))) = G^[j + 8] g := by
    rw [h_le_hyp_3750, ← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G]
  have h_step_hyp_57768 : G^[j] (G^[6] g) ≤ G' g := by
    rw [h_le_hyp_3750]; exact (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl).trans h_card_le_hyp_212
  have h_lt_hyp_344 : 0 < G^[j] (G^[6] g) :=
    lt_of_lt_of_le (Nat.zero_lt_of_lt (hG.core_arithmetic_le_lem_36 g)) ((hG.up h1 (by norm_num)).trans (hG.core_arithmetic_le_lem_262 j _))
  have h_step_hyp_3412 : g ≤ G^[j] (G^[6] g) := (hG.core_arithmetic_le_lem_262 6 g).trans (hG.core_arithmetic_le_lem_262 j _)
  let schemesCurvesDef_654 : Fin (G' g) → E.K := fun i => (z ⟨i % G^[j] (G^[6] g), Nat.mod_lt _ h_lt_hyp_344⟩ : E.K)
  have hmem : ∀ k, z k ∈ O := fun k => by
    have : z k ∈ Subalgebra.toSubmodule O := hz ▸ Submodule.subset_span ⟨k, rfl⟩
    exact this
  have log_height_finrank_log_le_lem_8 : ∀ k, AlgOfSize (G' g) E.y (z k : E.K) := fun k => by
    have h_step_hyp_10708 : M.artinGaloisDef_956.ConvexMeasureNs1988 (G^[j] (G^[6] g)) w := ⟨sumDef_588.1, hw.2.1.trans h_step_hyp_3412, fun l => artin_galois_prop_lem_278
      ((hG.core_arithmetic_le_lem_6198 3 h2).trans ((hG.up le_rfl (by norm_num)).trans (hG.core_arithmetic_le_lem_262 j _)))
      (M.polynomial_rings_prop_lem_346 G hA hG l)⟩
    have hq := hQ M.artinGaloisDef_956 _ ι w (z k : E.K) h_step_hyp_10708 (sumDef_588.2.2 k) (z k).2
    have hr := (hR E (G (G^[j] (G^[6] g))) ι).1 w (z k : E.K)
      (fun l => artin_galois_prop_lem_278 (h_step_hyp_3412.trans (hG.core_arithmetic_le_lem_36 _).le) (hw.2.2 l)) hq
    rw [h_step_hyp_40434] at hr
    exact artin_galois_prop_lem_278 h_card_le_hyp_212 hr
  refine ⟨schemesCurvesDef_654, ⟨hw.1.trans (h_step_hyp_3412.trans h_step_hyp_57768), (Fintype.card_fin _).le, fun i => log_height_finrank_log_le_lem_8 _⟩, fun i => ⟨(z _).2, ?_⟩, ?_⟩
  · exact M.artin_galois_prop_lem_2126 (M.artin_galois_prop_of_mvpoly_poly_lem (IsIntegral.of_mem_of_fg O hfg _ (hmem _)))
  · intro x hxw hx
    let xl : gen w := ⟨x, hxw⟩
    have h_eq_hyp_5250 : xl ∈ Subalgebra.toSubmodule O := core_arithmetic_eq_lem_7230 xl (M.mvpoly_poly_prop_lem_228 (M.artin_galois_prop_lem_954 hx))
    rw [hz] at h_eq_hyp_5250
    have h_mem_hyp_3476 : x ∈ (Submodule.span (matrixLinearDef_1596 M.artinGaloisDef_538) (Set.range fun k => (z k : E.K)) : Set E.K) := by
      rw [M.mvpoly_poly_submodule_eq_lem_2 z]; exact ⟨xl, h_eq_hyp_5250, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h_mem_hyp_3476
    rw [← hc]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hk : (k : ℕ) < G' g := lt_of_lt_of_le k.2 h_step_hyp_57768
    have hzf : schemesCurvesDef_654 ⟨k, hk⟩ = (z k : E.K) := by simp only [schemesCurvesDef_654, Nat.mod_eq_of_lt k.2]
    have supp_deg_mem_lem : c k • (z k : E.K) = (Subalgebra.inclusion M.artin_galois_le_lem_1692 (c k)) • schemesCurvesDef_654 ⟨k, hk⟩ := by
      rw [hzf]; rfl
    rw [supp_deg_mem_lem]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end Arithmetic2.ArtinGaloisNs1256
