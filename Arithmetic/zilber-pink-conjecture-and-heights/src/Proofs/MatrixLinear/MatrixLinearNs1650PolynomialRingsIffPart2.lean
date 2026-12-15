module
public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearLe
import Proofs.CombinatoricsGraph.MatrixLinearNs38CoreArithmeticMem
import Proofs.MatrixLinear.MatrixLinearNs38MatrixLinearDvdPart2

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} (ι : ℕ ↪ ℕ)

abbrev polynomial_rings_iff_lem_218 (a : IsSubmoduleIffPred42 p m) : towerBound → ZMod (p ^ (m + 1)) := sum_eq_lem_32 _ ι a
def zmodDef_204 (N : CoreArithmeticNs3798 p m) : towerBound → N → ZMod (p ^ (m + 1)) := fun ω a => polynomial_rings_iff_lem_218 ι a.1 ω

private def wittPolyWittDef (ω : towerBound) : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := polynomial_rings_iff_lem_218 ι a ω
  map_add' a b := congrFun (zmod_eq_lem_1160 ι a b) ω
  map_smul' c a := congrFun (norm_eq_lem_112 ι c a) ω

private def mvpolyPolySumDef_66 {d : ℕ} (x : Fin d → ZMod (p ^ (m + 1))) :
    IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
  ∑ l : Fin d, x l • Finsupp.lapply (l : ℕ)

private def IsPrimeZmodLePred6 (N : CoreArithmeticNs3798 p m) (d : ℕ) :
    (Fin d → ZMod (p ^ (m + 1))) →+ N → ZMod (p ^ (m + 1)) :=
  .mk' (fun x a => mvpolyPolySumDef_66 x a.1) fun x y => funext fun a => by
    simp [mvpolyPolySumDef_66, add_mul, Finset.sum_add_distrib]

variable {ι} [Fact p.Prime] {N N' : CoreArithmeticNs3798 p m} {g : MatrixLinearNs806 p m} {d : ℕ} {j : Fin d → ℕ}

private theorem prime_zmod_le_lem_6 : 2 ≤ p ^ (m + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)

private theorem zmod_iff_lem_6 {ω ω' : towerBound} :
    zmodDef_204 ι N ω = zmodDef_204 ι N ω' ↔ N ≤ (wittPolyWittDef ι ω).eqLocus (wittPolyWittDef ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩,
    fun h => funext fun a => LinearMap.mem_eqLocus.1 (h a.2)⟩

private theorem matrix_linear_eq_of_zmod_lem_98 (ψ : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1))) {a : IsSubmoduleIffPred42 p m}
    (ha : a ∈ low p m d) : mvpolyPolySumDef_66 (fun l : Fin d => ψ (convexMeasureDef_40 l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [mvpolyPolySumDef_66, LinearMap.sum_apply, Finset.sum_eq_single (⟨i, hi⟩ : Fin d)]
    · simp [convexMeasureDef_40]
    · intro l _ hl
      simp [show i ≠ l from fun e => hl (Fin.ext e.symm)]
    · simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

private theorem matrix_linear_iff_of_zmod_lem_6 {x : Fin d → ZMod (p ^ (m + 1))} :
    x ∈ (IsPrimeZmodLePred6 N d).ker ↔ ∀ a ∈ N, mvpolyPolySumDef_66 x a = 0 := by
  simp [AddMonoidHom.mem_ker, IsPrimeZmodLePred6, funext_iff]

private theorem matrix_linear_eq_lem_5704 (h : N ≤ low p m d) :
    zmodDef_204 ι N = IsPrimeZmodLePred6 N d ∘ fun ω (l : Fin d) => artinGaloisDef_50 (p ^ (m + 1)) (ι l) ω := by
  funext ω a
  refine (matrix_linear_eq_of_zmod_lem_98 (wittPolyWittDef ι ω) (h a.2)).symm.trans ?_
  exact congrArg (fun x => mvpolyPolySumDef_66 x a.1) (funext fun l => congrFun (matrix_linear_eq_lem_716 ι l) ω)

private theorem matrix_linear_eq_lem_6152 (h : N ≤ low p m d) (h' : N' ≤ low p m d) :
    (IsPrimeZmodLePred6 (N ⊓ N') d).ker = (IsPrimeZmodLePred6 N d).ker ⊔ (IsPrimeZmodLePred6 N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => matrix_linear_iff_of_zmod_lem_6.2 fun a ha =>
    matrix_linear_iff_of_zmod_lem_6.1 hx a ha.1) fun x hx => matrix_linear_iff_of_zmod_lem_6.2 fun a ha => matrix_linear_iff_of_zmod_lem_6.1 hx a ha.2)
  obtain ⟨ψ, hN, hN'⟩ := MatrixLinearNs38.sum_exists_lem_64 (mvpolyPolySumDef_66 x) (matrix_linear_iff_of_zmod_lem_6.1 hx)
  have hy : _ ∈ (IsPrimeZmodLePred6 N' d).ker :=
    matrix_linear_iff_of_zmod_lem_6.2 fun a ha => (matrix_linear_eq_of_zmod_lem_98 ψ (h' ha)).trans (hN' a ha)
  have hxy : x - (fun l : Fin d => ψ (convexMeasureDef_40 l)) ∈ (IsPrimeZmodLePred6 N d).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    funext a
    exact (hN a a.2).symm.trans (matrix_linear_eq_of_zmod_lem_98 ψ (h a.2)).symm
  simpa using AddSubgroup.add_mem_sup hxy hy

private theorem zmod_iff_lem_74 {i : ℕ} (hi : i ≤ m + 1) (x y : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x = (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * y ↔
      zmodZmodDef p i x = zmodZmodDef p i y := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
  rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, zmodZmodDef, zmodZmodDef, ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_eq_natCast_iff]
  have h := Nat.ModEq.mul_left_cancel_iff' (a := x.val) (b := y.val) (m := p ^ i)
    (pow_ne_zero (m + 1 - i) (Fact.out : p.Prime).ne_zero)
  rwa [← pow_add, Nat.sub_add_cancel hi] at h

private theorem matrix_linear_iff_lem_1052 (hj : ∀ l, j l ≤ m + 1) {ω ω' : towerBound} :
    zmodDef_204 ι (prod_eq_lem_8 g j) ω = zmodDef_204 ι (prod_eq_lem_8 g j) ω' ↔
      ∀ l, zmodZmodDef p (j l) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l) ω) =
        zmodZmodDef p (j l) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l) ω') := by
  rw [zmod_iff_lem_6, prod_eq_lem_8, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [mvpolyPolyDef_42, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, map_smul, map_smul]
  exact zmod_iff_lem_74 (hj l) _ _

theorem matrix_linear_eq_lem_7352 (g : MatrixLinearNs806 p m) (a : IsSubmoduleIffPred42 p m) : convex_measure_eq_lem_1760 (rho _ ι g) (polynomial_rings_iff_lem_218 ι a) = polynomial_rings_iff_lem_218 ι (g.1 a) :=
  zmod_le_lem_22 ι prime_zmod_le_lem_6 g a

theorem matrix_linear_eq_of_zmod_lem_106 (g : MatrixLinearNs806 p m) (d : ℕ) :
    MatrixLinearNs1134 fun ω (l : Fin d) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l) ω := by
  convert (convex_measure_eq_lem_5760 (q := p ^ (m + 1)) prime_zmod_le_lem_6 (Fin.valEmbedding.trans ι : Fin d ↪ ℕ)).convex_measure_eq_lem_1760
    (rho _ ι g) using 1
  funext ω l
  rw [polynomial_rings_iff_lem_218, MatrixLinearNs370.matrix_linear_exists_lem, ← zmod_le_lem_22 ι prime_zmod_le_lem_6]
  exact congrFun (matrix_linear_eq_lem_716 ι l) _

theorem matrix_linear_eq_lem_4522 {a : IsSubmoduleIffPred42 p m} (h : IsPrimeIffPred22 a) : MatrixLinearNs1134 (polynomial_rings_iff_lem_218 ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (convex_measure_iff_lem_316.1 (matrix_linear_eq_of_zmod_lem_106 g 1)).1 0

theorem matrix_linear_le_lem_1704 (h : N ≤ low p m d) :
    DependsOn (zmodDef_204 ι N) (IsZmodLePred12 (p ^ (m + 1)) ι d : Set CombinatoricsGraphNs16) := by
  intro ω ω' agree
  rw [matrix_linear_eq_lem_5704 h]
  refine congrArg (IsPrimeZmodLePred6 N d) (funext fun l => ?_)
  simp only [artinGaloisDef_50, agree _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2))]

theorem matrix_linear_le_lem_756 (h : N ≤ N') : IsConvexMeasureEqPred184 (zmodDef_204 ι N) (zmodDef_204 ι N') :=
  fun _ _ e => zmod_iff_lem_6.2 (h.trans (zmod_iff_lem_6.1 e))

theorem matrix_linear_eq_lem_5580 (hj : ∀ l, j l ≤ m + 1) :
    IsConvexMeasureEqPred184 (zmodDef_204 ι (prod_eq_lem_8 g j)) (fun ω (l : Fin d) => zmodZmodDef p (j l) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l) ω)) ∧
    IsConvexMeasureEqPred184 (fun ω (l : Fin d) => zmodZmodDef p (j l) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l) ω)) (zmodDef_204 ι (prod_eq_lem_8 g j)) :=
  ⟨fun _ _ e => (matrix_linear_iff_lem_1052 hj).2 (congrFun e),
    fun _ _ e => funext ((matrix_linear_iff_lem_1052 hj).1 e)⟩

private theorem coeff_eq_zero_lem_342 (h : N.FG) : ∃ d, N ≤ low p m d := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨s.sup (·.support.sup id) + 1, Submodule.span_le.2 fun a ha l hl => ?_⟩
  exact Nat.lt_add_one_of_le
    ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := (·.support.sup id)) ha))

theorem matrix_linear_eq_lem_10320 (h : N.FG) (h' : N'.FG) :
    ConvexMeasureNs2060 (zmodDef_204 ι N) (zmodDef_204 ι N') (zmodDef_204 ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := coeff_eq_zero_lem_342 (h.sup h')
  obtain ⟨hN, hN'⟩ := sup_le_iff.1 hd
  rw [matrix_linear_eq_lem_5704 hN, matrix_linear_eq_lem_5704 hN', matrix_linear_eq_lem_5704 (inf_le_left.trans hN)]
  exact MatrixLinearNs38.core_arithmetic_prop_lem_1170 (convex_measure_eq_lem_5760 prime_zmod_le_lem_6 (Fin.valEmbedding.trans ι)) _ _ _
    (matrix_linear_eq_lem_6152 hN hN')

end PlacedTensorLiouville.MatrixLinearNs1650
