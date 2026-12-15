import Proofs.WittSubspace.WittSubspaceNs702WittSubspaceNs862

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

section Blocks
open PlacedTensorLiouville.MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Dg : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
include ok

private theorem combinatorics_graph_eq_lem_3244 {m : ℕ} (ι : ℕ ↪ ℕ) (g : MatrixLinearNs370.convexMeasureDef_312) {a : IsSubmoduleIffPred42 p m} (ha : IsPrimeIffPred22 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 a i) = S.G (artinGaloisDef_1432 U) (m + 1) i (convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 ι a)) := by
  rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 a i), S.matrix_linear_eq_lem_13140 ok.pf ha hi, (S.convex_measure_le_lem_3974 ok.pf hi).eqv g _ (matrix_linear_eq_lem_4522 ha)]

private theorem combinatorics_graph_eq_zero_lem_198 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : CoreArithmeticNs3798 p m} {N' : CoreArithmeticNs3798 p m'}
    (hN : MatrixLinearNs1468 N) (hN' : MatrixLinearNs1468 N') : tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.matrix_linear_exists_lem_852 ok hN
  let ⟨_, _, val_fld_6358⟩ := S.matrix_linear_exists_lem_852 ok hN'
  MatrixLinearNs370.convex_measure_eq_zero_of_disjoint_lem_2 (disjoint_eq_lem_44 h _ _ _ _) (S.matrix_linear_exists_lem_852 ok hN).1 on val_fld_6358

variable [NeZero p]

private theorem combinatorics_graph_eq_of_zmod_lem_20 {m n : ℕ} (hm : m < n) {L : towerBound → ZMod (p ^ n)} (hL : MatrixLinearNs1134 fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (artinGaloisDef_1432 U) (m + 1) (i + 1) (MatrixLinearNs370.zmodZmodDef p (m + 1) ∘ L) =
      S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.combinatorics_graph_eq_lem_618 ok.pf hL, ← S.convex_measure_eq_zero_lem_166 (Nat.succ_le_succ hi) hm]

private def zmodDef_298 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → towerBound → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : MatrixLinearNs1134 fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : MatrixLinearNs370.convexMeasureDef_312)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, convex_measure_eq_lem_1760 g (MatrixLinearNs370.artinGaloisDef_50 (p ^ (j β + 1)) (ι β (Bool.toNat b))) = MatrixLinearNs370.zmodZmodDef p (j β + 1) ∘ E (β, b))
    (Ω : σ → ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (X : ∀ β, MatrixLinearNs850 (j β) (Ω β) (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)))
    (φ : ∀ β, (Ω β).toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ∀ β, ConvexMeasureNs826.ConvexMeasureNs748 (φ β))
    (e : ∀ β N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 (φ β) (hφ β Unit) ((X β).ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam (ι β) N) :
    CoreArithmeticNs168 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) n) (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) j E :=
  have val : ∀ β N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.prop_fld_1460 g)) Unit) ((X β).ζ N) =
      g • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), matrixLinearDef_900 := fun β => (hφ β).comp (W.prop_fld_1460 g)
    matrix_linear_eq_zero_lem_1342 := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', convex_measure_eq_lem_3466]
      exact combinatorics_graph_eq_zero_lem_198 S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    zmod_le_fld_2 := fun β y i hi => by
      rw [val β _ (.inl (submodule_eq_lem_286 _ _)), combinatorics_graph_eq_lem_3244 S ok _ g (core_arithmetic_eq_of_zmod_lem_22 _) (Nat.succ_le_succ hi),
        ← combinatorics_graph_eq_of_zmod_lem_20 S ok (hj β) (core_arithmetic_eq_of_zmod_lem_226 hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [polynomial_rings_iff_lem_218, zmod_eq_lem_1160, norm_eq_lem_112, matrix_linear_eq_lem_716, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        MatrixLinearNs370.zmod_le_lem_42 (hj β), MatrixLinearNs370.zmod_le_lem_74 (hj β), Z, X]
    abelianHeightsDef_790 := fun β i hi => by
      rw [val β _ (.inl (submodule_eq_lem_286 _ _)), combinatorics_graph_eq_lem_3244 S ok _ g core_arithmetic_eq_lem_12442 (Nat.succ_le_succ hi),
        ← combinatorics_graph_eq_of_zmod_lem_20 S ok (hj β) (zmod_exists_lem_64 hE β) hi, polynomial_rings_iff_lem_218, matrix_linear_eq_lem_716, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem witt_subspace_eq_lem_660 (z : WittSubspaceNs46 p) : IsFrame (matrixZmodDef_6 z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixZmodDef_6] at this

private theorem combinatorics_graph_prop_lem_688 {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : WittSubspaceNs46 p) :
    IsFrame (matrixDef_474 β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [matrixDef_474] at this

private def IsCoreArithmeticExistsPred22 {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem combinatorics_graph_eq_lem_6152 {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : WittSubspaceNs46 p) :
    matrixZmodDef_6 z * (IsCoreArithmeticExistsPred22 β).map (Int.cast : ℤ → WittSubspaceNs46 p) = matrixDef_474 β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, matrixZmodDef_6, matrixDef_474, IsCoreArithmeticExistsPred22, h]

private theorem sum_zmod_eq_lem_40 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ) (Z : σ × Bool → towerBound → ZMod q)
    (b : Bool) (ω : towerBound) : ∑ α, ((IsCoreArithmeticExistsPred22 β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [IsCoreArithmeticExistsPred22]

end Action

theorem combinatorics_graph_eq_lem_1328 : IsWittSubspaceExistsPred254 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree scheme_eq_lem_200 ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := disjoint_exists_lem_48 hj hE
  choose Ω X φ hφ e using fun β => S.matrix_linear_prop_lem_788 hU hI ok (j β) (ι β)
  refine ⟨zmodDef_298 S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨val_fld_48, h_step_hyp_30254⟩ := full (j β)
  obtain ⟨c, hc⟩ := scheme_eq_lem_200 (j β) val_fld_48 (ι β) (Ω β) (X β) (φ β) (hφ β) h_step_hyp_30254 (e β) z
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => MatrixLinearNs370.zmodZmodDef p (j β + 1) (E α ω) := core_arithmetic_eq_of_zmod_lem_28 hE fun _ => hj β
  have h_step_hyp_18170 : MatrixLinearNs1134 fun ω b => MatrixLinearNs370.zmodZmodDef p (j β + 1) (E (β, b) ω) :=
    IsConvexMeasureExistsPred82.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have h_step_hyp_18460 : ∀ b ω, zmodZmodDef_158 (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p (j β))) (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p (j β))) 0 b (g.1.symm ω) =
      MatrixLinearNs370.zmodZmodDef p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [zmodZmodDef_158, polynomial_rings_iff_lem_218, MatrixLinearNs370.matrix_linear_eq_lem_716] using this
  have hV0 : MatrixLinearNs1134 fun ω b => zmodZmodDef_158 (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p (j β))) (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p (j β))) 0 b ω := by
    convert h_step_hyp_18170.convex_measure_eq_lem_1760 g⁻¹ using 1
    funext ω b
    simp [← h_step_hyp_18460, Equiv.Perm.inv_def]
  have rhs : ξ E (matrixDef_474 β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • val_fld_48 (zmodZmodDef_158 (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p (j β))) (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p (j β))) 0) (matrixZmodDef_6 z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (matrixDef_474 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (j β + 1) (E α ω)) (matrixDef_474 β z) (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ val_fld_48 hξ h_step_hyp_30254 E (matrixDef_474 β z) hE (combinatorics_graph_prop_lem_688 β z) trivial).symm
      _ = val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (j β + 1) (E α ω)) (matrixZmodDef_6 z * (IsCoreArithmeticExistsPred22 β).map (Int.cast : ℤ → WittSubspaceNs46 p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [combinatorics_graph_eq_lem_6152]
      _ = val_fld_48 (fun b ω => ∑ α, ((IsCoreArithmeticExistsPred22 β b α : ℤ) : ZMod (p ^ (j β + 1))) * MatrixLinearNs370.zmodZmodDef p (j β + 1) (E α ω))
          (matrixZmodDef_6 z) (Pi.single ((), Fin.last (j β)) 1) :=
          (h_step_hyp_30254.2.pull _ _ _ _ IsConvexMeasureExistsPred82 (by convert h_step_hyp_18170 using 1; funext ω b; exact sum_zmod_eq_lem_40 β (fun α ω => MatrixLinearNs370.zmodZmodDef p (j β + 1) (E α ω)) b ω) (witt_subspace_eq_lem_660 z)).symm
      _ = val_fld_48 (fun b => convex_measure_eq_lem_1760 g (zmodZmodDef_158 (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p (j β))) (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p (j β))) 0 b))
          (matrixZmodDef_6 z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (sum_zmod_eq_lem_40 β (fun α ω => MatrixLinearNs370.zmodZmodDef p (j β + 1) (E α ω)) b ω).trans (h_step_hyp_18460 b ω).symm
      _ = _ := (h_step_hyp_30254.2.zmod_eq_lem_226 _ _ _ g hV0 (witt_subspace_eq_lem_660 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have sum_ne_zero_of_abs_lem := (convex_measure_iff_lem_46 (W.prop_fld_1460 g)).2 (hD x hx)
  rw [convex_measure_eq_lem_1438 (W.prop_fld_1460 g), witt_subspace_eq_of_witt_lem_50 _ _ (W.prop_fld_1460 g)] at sum_ne_zero_of_abs_lem
  beta_reduce
  rw [rhs]
  exact sum_ne_zero_of_abs_lem

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
