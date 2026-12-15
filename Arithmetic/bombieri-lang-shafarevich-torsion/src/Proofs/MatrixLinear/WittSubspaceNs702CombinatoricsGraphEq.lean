import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticNs1026
import Proofs.CoreArithmetic.CoreArithmeticNs12CoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs12MatrixLinearEventually
import Proofs.MatrixLinear.WittSubspaceNs702SubmoduleSuppAbs

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace MatrixLinearNs1038
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem combinatorics_graph_eq_lem_3244 (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : MatrixLinearNs370.convexMeasureDef_312) {a : IsSubmoduleIffPred42 p m}
    (ha : IsPrimeIffPred22 a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 a i) = S.G (artinGaloisDef_1432 U) (m + 1) i (MatrixLinearNs370.convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 ι a)) := by
  rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 a i), S.matrix_linear_eq_lem_13140 ok.pf ha hi, (S.convex_measure_le_lem_3974 ok.pf hi).eqv g _ (matrix_linear_eq_lem_4522 ha)]

theorem matrix_linear_eventually_lem_180 (hU : IsOpen U) (hI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {o : ℕ} (ι : ℕ ↪ ℕ) {a : IsSubmoduleIffPred42 p o}
    (ha : a 0 = 1) (N' : ConvexMeasureCellNs8 W.M) (hu : N'.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)))
    (hd : N'.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.WittSubspaceNs26 p D c (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.matrix_linear_prop_lem_788 hU hI ok o ι
  have hN : N' = (X.matrixLinearDef_216 0).map hφ := ConvexMeasureCellNs8.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.matrix_linear_eq_lem_11110]; rfl)
    (by rw [hd, ← e _ (.inr (submodule_eq_lem_464 _ _)), ← X.matrix_linear_mem_lem_578]; rfl)
  obtain ⟨c, hc⟩ := X.matrix_linear_ne_zero_lem_622 ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (ConvexMeasureCellNs8.WittSubspaceNs26.convex_measure_iff_lem_4 hφ).2 (hD ())

end MatrixLinearNs1038

open MatrixLinearNs1038 in
theorem matrix_linear_le_lem_1242 : MatrixLinearNs1038 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c IsArtinGaloisEqPred2082 N' _ h_step_hyp_26672 _ h_le_hyp_6818 h_step_hyp_33090
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({IsCoreArithmeticIffPred60 p o ι 1, IsCoreArithmeticIffPred60 p m ι 1} : Finset _)
  have h_step_hyp_48468 : MatrixLinearNs370.MatrixLinearNs1134 fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ω) := by
    have := (matrix_linear_eq_lem_8334 (ι := ι) (l := 1) (m := m)).comp
      (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [MatrixLinearNs370.zmod_eq_lem_752 hle]
    exact this
  obtain ⟨g, hg, h_step_hyp_15664⟩ := MatrixLinearNs370.conj (Z := polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o))
    (Z' := fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ω)) (I := I)
    (prime_eq_zero_lem_4 (by simp [I]))
    (fun _ _ h => congrArg (MatrixLinearNs370.zmodZmodDef p (o + 1)) (prime_eq_zero_lem_4 (by simp [I]) h))
    (MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 matrix_linear_eq_lem_8334 h_step_hyp_48468)
  have hd : Disjoint {IsCoreArithmeticIffPred60 p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have h_step_hyp_60748 : MatrixLinearNs370.convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0) :=
    CoreArithmeticNs12.CoreArithmeticNs2404.core_arithmetic_eq_of_disjoint_lem_10 hg hd (prime_eq_zero_lem_4 (Finset.mem_singleton_self _))
  set a : IsSubmoduleIffPred42 p o := convexMeasureDef_40 0 + (p : ZMod (p ^ (o + 1))) ^ c • convexMeasureDef_40 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c *
      polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ω)) = g • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 a) := by
    rw [show coreArithmeticDef_62 a = mvpolyPolyDef_42 a (o + 1) from (matrix_linear_eq_lem_1652 a).symm, combinatorics_graph_eq_lem_3244 S ok ι g (zmod_eq_lem_702 ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun h_step_hyp_60748 ω
    have e1 := congrFun h_step_hyp_15664 ω
    have complexAnalyticDef_58 := congrFun h_step_hyp_26672 ω
    simp only [MatrixLinearNs370.convex_measure_eq_lem_1760, Function.comp_apply] at e0 e1 complexAnalyticDef_58 ⊢
    simp only [a, polynomial_rings_iff_lem_218, MatrixLinearNs370.zmod_eq_lem_1160, MatrixLinearNs370.norm_eq_lem_112] at e0 e1 ⊢
    have hp : MatrixLinearNs370.zmodZmodDef p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) = (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [MatrixLinearNs370.zmod_eq_lem_752 hle, map_pow, map_natCast]
    rw [MatrixLinearNs370.zmod_le_lem_42 hle, MatrixLinearNs370.zmod_le_lem_74 hle, complexAnalyticDef_58, e0, e1, hp]
  have up := (CoreArithmeticNs12.core_arithmetic_eq_lem_24030 p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have deriv_norm_integral_le_lem_2 := (matrix_linear_eq_lem_934 p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.prop_fld_1460 g) = N' := ConvexMeasureCellNs8.ext (by show g • N'.up = N'.up; rw [h_le_hyp_6818]; exact up)
    (by show g • N'.deriv_norm_integral_le_lem_2 = N'.deriv_norm_integral_le_lem_2; rw [h_step_hyp_33090]; exact deriv_norm_integral_le_lem_2)
  obtain ⟨c', hc'⟩ := matrix_linear_eventually_lem_180 S hU hI ok ι ha N' h_le_hyp_6818 h_step_hyp_33090
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (ConvexMeasureCellNs8.WittSubspaceNs26.convex_measure_iff_lem_4 (W.prop_fld_1460 g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
