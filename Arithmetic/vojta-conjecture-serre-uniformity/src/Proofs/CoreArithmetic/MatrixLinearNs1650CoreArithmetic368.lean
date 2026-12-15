module
public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinear788
public import Proofs.CoreArithmetic.MatrixLinearNs1650AbsEq1126
public import Proofs.CoreArithmetic.MatrixLinearNs1650CombinatoricsGraphEventually
import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmeticEq

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 D) {U : Set ℝ}
  (hU : IsOpen U) (hI : U ⊆ matrix_linear_eq_lem_80 p) {lam : ℝ≥0} (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
namespace WittSubspaceNs1120
include hU hI ok

theorem core_arithmetic_prop_lem_368 (m : ℕ) (ι : ℕ ↪ ℕ) : MatrixLinearNs2222 m (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι) where
  toMatrixLinearNs722 := S.matrix_linear_prop_lem_918 ok
  flat := S.abs_eq_lem_1126 ok
  normal := S.core_arithmetic_eq_of_abs_lem_40 ok
  base g := (S.ArtinGaloisStruct12 hU hI ok g).1
  zmod_fld_6 g := (S.ArtinGaloisStruct12 hU hI ok g).2

theorem matrix_linear_prop_lem_788 (m : ℕ) (ι : ℕ ↪ ℕ) : ∃ (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)))
    (φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ),
      ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N :=
  MatrixLinearNs1650.matrix_linear_prop_lem_788 (S.core_arithmetic_prop_lem_368 hU hI ok m ι) (S.zmod_eq_lem_242 ok) fun l _ hj => S.convex_measure_exists_lem_304 ok l hj

omit hU hI in
private theorem combinatorics_graph_eq_lem_3244 {m : ℕ} (ι : ℕ ↪ ℕ) (g : convexMeasureDef_312) {a : IsSubmoduleIffPred42 p m} (ha : IsPrimeIffPred22 a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 a i) = S.G (artinGaloisDef_1432 U) (m + 1) i (convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 ι a)) := by
  rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 a i), S.matrix_linear_eq_lem_13140 ok.pf ha hi, (S.convex_measure_le_lem_3974 ok.pf hi).eqv g _ (matrix_linear_eq_lem_4522 ha)]

omit hU hI in
private theorem combinatorics_graph_eq_zero_lem_198 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : CoreArithmeticNs3798 p m} {N' : CoreArithmeticNs3798 p m'}
    (hN : MatrixLinearNs1468 N) (hN' : MatrixLinearNs1468 N') : tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι' N') = 0 :=
  let ⟨n, _, on⟩ := S.matrix_linear_exists_lem_852 ok hN
  let ⟨_, _, val_fld_6358⟩ := S.matrix_linear_exists_lem_852 ok hN'
  convex_measure_eq_zero_of_disjoint_lem_2 (disjoint_eq_lem_44 h _ _ _ _) n on val_fld_6358

variable [NeZero p]

omit hU hI in
private theorem combinatorics_graph_eq_of_zmod_lem_20 {m n : ℕ} (hm : m < n) {L : towerBound → ZMod (p ^ n)} (hL : MatrixLinearNs1134 fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (artinGaloisDef_1432 U) (m + 1) (i + 1) (zmodZmodDef p (m + 1) ∘ L) =
      S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.combinatorics_graph_eq_lem_618 ok.pf hL, ← S.convex_measure_eq_zero_lem_166 (Nat.succ_le_succ hi) hm]

theorem disjointDef {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → towerBound → ZMod (p ^ n))
    (hj : ∀ β, j β < n) (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    Nonempty (CoreArithmeticNs168 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) n) (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) j E) := by
  obtain ⟨ι, g, sep, hg⟩ := disjoint_exists_lem_48 hj hE
  choose Ω X φ hφ e using fun β => S.matrix_linear_prop_lem_788 hU hI ok (j β) (ι β)
  have matrixLinearDef_900 : ∀ β, ConvexMeasureNs826.ConvexMeasureNs748 ((W.act.hom g).comp (φ β)) := fun β => (hφ β).comp (W.prop_fld_1460 g)
  have val : ∀ β N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 _ (matrixLinearDef_900 β Unit) ((X β).ζ N) = g • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  refine ⟨⟨Ω, X, _, matrixLinearDef_900, fun β β' N N' ne hN hN' => ?_, fun β y i hi => ?_, fun β i hi => ?_⟩⟩
  · rw [val β N hN, val β' N' hN', convex_measure_eq_lem_3466]
    exact S.combinatorics_graph_eq_zero_lem_198 ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
  · rw [val β _ (.inl (submodule_eq_lem_286 _ _)), S.combinatorics_graph_eq_lem_3244 ok _ g (core_arithmetic_eq_of_zmod_lem_22 _) (Nat.succ_le_succ hi),
      ← S.combinatorics_graph_eq_of_zmod_lem_20 ok (hj β) (core_arithmetic_eq_of_zmod_lem_226 hE β y) hi]
    congr 1
    funext ω
    have Z := congrFun (hg β false) ω
    have X := congrFun (hg β true) ω
    simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
    simp only [polynomial_rings_iff_lem_218, zmod_eq_lem_1160, norm_eq_lem_112, matrix_linear_eq_lem_716, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      zmod_le_lem_42 (hj β), zmod_le_lem_74 (hj β), Z, X]
  · rw [val β _ (.inl (submodule_eq_lem_286 _ _)), S.combinatorics_graph_eq_lem_3244 ok _ g core_arithmetic_eq_lem_12442 (Nat.succ_le_succ hi),
      ← S.combinatorics_graph_eq_of_zmod_lem_20 ok (hj β) (zmod_exists_lem_64 hE β) hi, polynomial_rings_iff_lem_218, matrix_linear_eq_lem_716, ← hg β true, Bool.toNat_true]

theorem exact (n : ℕ) : PolynomialRingsNs34 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) n) (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) where
  pos := ok.pos
  zeta := ⟨_, _, S.convex_measure_prop_lem_1608 ok.pf ok.le⟩
  normal _ a hE := S.convex_measure_prop_lem_1496 ok.pf hE a
  blocks := S.disjointDef hU hI ok

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
