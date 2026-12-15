import Proofs.WittSubspace.WittSubspaceNs702MatrixEqZeroPart2
import Mathlib.RingTheory.WittVector.TeichmullerSeries

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace WittSubspaceNs996

variable {p : ℕ} [Fact p.Prime]

theorem witt_coeff_abs_eq_lem_2 (j : ℕ) (s : AlgClosureLoc6 p) :
    (frobeniusEquiv (AlgClosureLoc6 p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def,
        frobeniusEquiv_symm_apply_frobenius]

theorem witt_prop_lem_42 (k j : ℕ) (x : WittSubspaceNs46 p) :
    ((WittVector.frobenius : WittSubspaceNs46 p →+* WittSubspaceNs46 p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   ← pow_succ]

theorem coeff_eq_of_witt_lem_4 {m D j : ℕ} (hj : j ≤ m) {x z : WittSubspaceNs46 p}
    (hx : (WittVector.frobenius : WittSubspaceNs46 p →+* WittSubspaceNs46 p)^[D + m] x = z) :
    wittSubspaceDef_1002 D ((frobeniusEquiv (AlgClosureLoc6 p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [wittSubspaceDef_1002, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    witt_prop_lem_42, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, witt_coeff_abs_eq_lem_2]

theorem prime_zmod_eq_lem_10 {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : WittSubspaceNs46 p) =
    (p : WittSubspaceNs46 p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt
      (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem witt_subspace_eq_lem_660 [NeZero p] (y : WittSubspaceNs46 p) : IsFrame (matrixZmodDef_6 y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [matrixZmodDef_6] at h0

variable [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ξ : MatrixZmodStruct10 W n}
  {V : Bool → towerBound → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → ConvexMeasureCellNs8 W.M}

theorem witt_teichmuller_eventually_of_zmod_lem (hU : IsWittTeichmullerZmodEqPred ξ V L) (a : Unit × Fin n → ℝ≥0)
    (l : List (ZMod (p ^ n) × AlgClosureLoc6 p)) (y : WittSubspaceNs46 p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, MatrixLinearExpansionNs (convexMeasureDef_274 (l.map fun q => wittZmodDef L D q.1 (wittSubspaceDef_1002 D q.2)).prod • ξ V
        (matrixZmodDef_6 y) a)
      (ξ V (matrixZmodDef_6 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : WittSubspaceNs46 p)).sum)) a)
          (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q =>
        WittVector.teichmuller p q.2 * (q.1.val : WittSubspaceNs46 p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D h_le_hyp_11480 h_le_hyp_440
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : WittSubspaceNs46 p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (h_le_hyp_11480.smul _).trans h_le_hyp_440

end WittSubspaceNs996

open WittSubspaceNs996 in
theorem witt_subspace_eq_lem_940 : WittSubspaceNs996 := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → AlgClosureLoc6 p := fun j => (frobeniusEquiv (AlgClosureLoc6 p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := witt_teichmuller_eventually_of_zmod_lem hU a (List.ofFn fun j : Fin (m + 1) =>
      ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : WittSubspaceNs46 p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittSubspaceNs46 p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [prime_zmod_eq_lem_10 j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : WittSubspaceNs46 p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have convex_measure_prop_lem_1094 : ξ V (matrixZmodDef_6 (y + z)) a =
      ξ V (matrixZmodDef_6 (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittSubspaceNs46 p) ^ i)) a := by
    refine hT.congr V _ _ a hV (witt_subspace_eq_lem_660 _) fun _ b => ?_
    cases b
    · simp [matrixZmodDef_6]
    · simpa [matrixZmodDef_6, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [convex_measure_prop_lem_1094, ← sum_eq]
  convert hD using 3
  rw [coeffZmodWittDef, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, coeff_eq_of_witt_lem_4 (Nat.lt_succ_iff.1 j.2) hx,
      Nat.add_sub_cancel]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

variable {p o : ℕ}

private theorem witt_subspace_eq_of_zmod_lem_22 [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0 b ω) := by
  have h := (matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p o) 2).comp
    (MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [zmodZmodDef_158, MatrixLinearNs370.matrix_linear_exists_lem, Equiv.arrowCongr, finTwoEquiv]

private theorem sum_eq_of_zmod_lem_14 (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k.toNat : IsSubmoduleIffPred42 p o)) false
      (polynomial_rings_iff_lem_218 ι (∑ k : Bool, (if k then z else 1) • convexMeasureDef_40 k.toNat : IsSubmoduleIffPred42 p o)) =
      zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, polynomial_rings_iff_lem_218, MatrixLinearNs370.zmod_eq_lem_1160, MatrixLinearNs370.norm_eq_lem_112]
  cases b <;> simp [zmodZmodDef_158, add_comm]

private theorem sum_eq_of_zmod_lem_24 (z : ZMod (p ^ (o + 1))) :
    mvpolyPolyDef_42 (convexMeasureDef_40 0 + z • convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o) (o + 1) =
             coreArithmeticDef_62 (∑ k : Bool, (if k then z else 1) • convexMeasureDef_40 k.toNat : IsSubmoduleIffPred42 p o) := by
  simp [mvpolyPolyDef_42, coreArithmeticDef_62, add_comm]

theorem core_arithmetic_eq_lem_16632 : IsWittSubspaceEqPred78 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨witt_subspace_eq_of_zmod_lem_22 ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, deriv_norm_integral_le_lem_2⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.CombinatoricsGraphNs350 z).map hφ := by
    refine ConvexMeasureCellNs8.ext ?_ ?_
    · rw [up]
      change _ = artin_galois_eq_lem_1890 hφ (X.CombinatoricsGraphNs350 z).up
      rw [MatrixLinearNs850.zmod_eq_lem_862, artin_galois_eq_lem_1890, val _ (.inl (submodule_eq_lem_286 _ _)), sum_eq_of_zmod_lem_24]
      rfl
    · rw [deriv_norm_integral_le_lem_2]
      change _ = artin_galois_eq_lem_1890 hφ (X.CombinatoricsGraphNs350 z).deriv_norm_integral_le_lem_2
      rw [MatrixLinearNs850.witt_eq_of_zmod_lem, artin_galois_eq_lem_1890, val _ (.inr (submodule_eq_lem_464 _ _))]
      rfl
  rw [← hNX, ← sum_eq_of_zmod_lem_14 ι z]
  exact hN

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

private theorem core_arithmetic_eq_of_prime_lem_14 {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0 b ω) := by
  have h := MatrixLinearNs370.MatrixLinearNs1134.comp (matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p o) 2)
    (MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [zmodZmodDef_158, Equiv.arrowCongr, MatrixLinearNs370.matrix_linear_exists_lem] <;> rfl

theorem core_arithmetic_eq_lem_17938 : IsWittSubspaceEqPred106 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have mvpoly_poly_ideal_exists_lem_42 : ((X.CombinatoricsGraphNs350 0).map hφ).up = S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) := by
    show artin_galois_eq_lem_1890 hφ (X.CombinatoricsGraphNs350 0).up = _
    rw [X.zmod_eq_lem_862, zero_smul, add_zero]
    refine (hX _ (.inl (submodule_eq_lem_286 _ _))).trans ?_
    rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 _ _), S.matrix_linear_eq_lem_13140 ok.pf matrix_linear_eq_lem_12532 le_rfl]
  rw [mvpoly_poly_ideal_exists_lem_42]
  have hE : MatrixLinearNs1134 fun ω (_ : Unit) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) ω :=
    MatrixLinearNs370.MatrixLinearNs1134.comp (matrix_linear_eq_lem_4522 matrix_linear_eq_lem_12532) (MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.funUnique Unit _).symm)
  have h_step_hyp_20834 : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) =>
      if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0 β ω) =
      fun _ => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) := by
    funext α ω
    simp [zmodZmodDef_158]
  have hframe : IsFrame (1 : Matrix Unit Unit (WittSubspaceNs46 p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have analyticMatrixDef := hξ.2.pull (A := Unit) (σ := Unit)
    (zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1)
        (core_arithmetic_eq_of_prime_lem_14 ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun h_step_hyp_20834 α) ω]; exact hE) hframe
  have artin_galois_le_lem_3434 : (1 : Matrix Unit Unit (WittSubspaceNs46 p)) *
      (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → WittSubspaceNs46 p) = matrixZmodDef_6 0 := by
    ext _ b
    cases b <;> simp [matrixZmodDef_6]
  have hbase : ξ (fun _ : Unit => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (1 : Matrix Unit Unit (WittSubspaceNs46 p))
      (Pi.single ((), Fin.last o) 1) =
      S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.combinatorics_graph_eq_lem_618 ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → towerBound → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (WittSubspaceNs46 p)) (Pi.single ((), Fin.last o) 1)) h_step_hyp_20834.symm).trans
        (analyticMatrixDef.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (WittSubspaceNs46 p) =>
    ξ (zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0) w
        (Pi.single ((), Fin.last o) 1)) artin_galois_le_lem_3434

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

section Blocks
open PlacedTensorLiouville.MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Dg : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
include ok

private theorem combinatorics_graph_eq_lem_3244 {m : ℕ} (ι : ℕ ↪ ℕ) (g : MatrixLinearNs370.convexMeasureDef_312) {a : IsSubmoduleIffPred42 p m}
    (ha : IsPrimeIffPred22 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 a i) =
        S.G (artinGaloisDef_1432 U) (m + 1) i (convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 ι a)) := by
  rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 a i), S.matrix_linear_eq_lem_13140 ok.pf ha hi, (S.convex_measure_le_lem_3974 ok.pf hi).eqv g _ (matrix_linear_eq_lem_4522 ha)]

private theorem combinatorics_graph_eq_zero_lem_198 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : CoreArithmeticNs3798 p m}
    {N' : CoreArithmeticNs3798 p m'}
    (hN : MatrixLinearNs1468 N) (hN' : MatrixLinearNs1468 N') : tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.matrix_linear_exists_lem_852 ok hN
  let ⟨_, _, val_fld_6358⟩ := S.matrix_linear_exists_lem_852 ok hN'
  MatrixLinearNs370.convex_measure_eq_zero_of_disjoint_lem_2 (disjoint_eq_lem_44 h _ _ _ _) (S.matrix_linear_exists_lem_852 ok hN).1 on val_fld_6358

variable [NeZero p]

private theorem combinatorics_graph_eq_of_zmod_lem_20 {m n : ℕ} (hm : m < n) {L : towerBound → ZMod (p ^ n)}
    (hL : MatrixLinearNs1134 fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (artinGaloisDef_1432 U) (m + 1) (i + 1) (MatrixLinearNs370.zmodZmodDef p (m + 1) ∘ L) =
      S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.combinatorics_graph_eq_lem_618 ok.pf hL, ← S.convex_measure_eq_zero_lem_166 (Nat.succ_le_succ hi) hm]

private def zmodDef_298 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
    {E : σ × Bool → towerBound → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : MatrixLinearNs1134 fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : MatrixLinearNs370.convexMeasureDef_312)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, convex_measure_eq_lem_1760 g (MatrixLinearNs370.artinGaloisDef_50 (p ^ (j β + 1)) (ι β (Bool.toNat b))) =
        MatrixLinearNs370.zmodZmodDef p (j β + 1) ∘ E (β, b))
    (Ω : σ → ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (X : ∀ β, MatrixLinearNs850 (j β) (Ω β) (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)))
    (φ : ∀ β, (Ω β).toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ∀ β, ConvexMeasureNs826.ConvexMeasureNs748 (φ β))
    (e : ∀ β N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 (φ β) (hφ β Unit) ((X β).ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam (ι β) N) :
    CoreArithmeticNs168 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) n) (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) j E :=
  have val : ∀ β N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.prop_fld_1460 g)) Unit)
      ((X β).ζ N) =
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
      simp only [polynomial_rings_iff_lem_218, zmod_eq_lem_1160, norm_eq_lem_112, matrix_linear_eq_lem_716, Function.comp_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul,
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

private theorem sum_zmod_eq_lem_40 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ)
    (Z : σ × Bool → towerBound → ZMod q)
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
  have h_step_hyp_18460 : ∀ b ω, zmodZmodDef_158 (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p (j β))) (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p (j β))) 0 b
      (g.1.symm ω) =
      MatrixLinearNs370.zmodZmodDef p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [zmodZmodDef_158, polynomial_rings_iff_lem_218, MatrixLinearNs370.matrix_linear_eq_lem_716] using this
  have hV0 : MatrixLinearNs1134 fun ω b => zmodZmodDef_158 (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p (j β)))
      (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p (j β))) 0 b ω := by
    convert h_step_hyp_18170.convex_measure_eq_lem_1760 g⁻¹ using 1
    funext ω b
    simp [← h_step_hyp_18460, Equiv.Perm.inv_def]
  have rhs : ξ E (matrixDef_474 β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • val_fld_48 (zmodZmodDef_158 (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p (j β))) (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p (j β))) 0) (matrixZmodDef_6 z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (matrixDef_474 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (j β + 1) (E α ω)) (matrixDef_474 β z)
            (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ val_fld_48 hξ h_step_hyp_30254 E (matrixDef_474 β z) hE (combinatorics_graph_prop_lem_688 β z) trivial).symm
      _ = val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (j β + 1) (E α ω))
          (matrixZmodDef_6 z * (IsCoreArithmeticExistsPred22 β).map (Int.cast : ℤ → WittSubspaceNs46 p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [combinatorics_graph_eq_lem_6152]
      _ = val_fld_48 (fun b ω => ∑ α, ((IsCoreArithmeticExistsPred22 β b α : ℤ) : ZMod (p ^ (j β + 1))) * MatrixLinearNs370.zmodZmodDef p (j β + 1)
          (E α ω))
          (matrixZmodDef_6 z) (Pi.single ((), Fin.last (j β)) 1) :=
          (h_step_hyp_30254.2.pull _ _ _ _ IsConvexMeasureExistsPred82
              (by convert h_step_hyp_18170 using 1; funext ω b; exact sum_zmod_eq_lem_40 β
                    (fun α ω => MatrixLinearNs370.zmodZmodDef p (j β + 1) (E α ω)) b ω) (witt_subspace_eq_lem_660 z)).symm
      _ = val_fld_48 (fun b => convex_measure_eq_lem_1760 g (zmodZmodDef_158 (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p (j β)))
          (polynomial_rings_iff_lem_218 (ι β) (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p (j β))) 0 b))
          (matrixZmodDef_6 z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (sum_zmod_eq_lem_40 β (fun α ω => MatrixLinearNs370.zmodZmodDef p (j β + 1) (E α ω)) b ω).trans
              (h_step_hyp_18460 b ω).symm
      _ = _ := (h_step_hyp_30254.2.zmod_eq_lem_226 _ _ _ g hV0 (witt_subspace_eq_lem_660 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have sum_ne_zero_of_abs_lem := (convex_measure_iff_lem_46 (W.prop_fld_1460 g)).2 (hD x hx)
  rw [convex_measure_eq_lem_1438 (W.prop_fld_1460 g), witt_subspace_eq_of_witt_lem_50 _ _ (W.prop_fld_1460 g)] at sum_ne_zero_of_abs_lem
  beta_reduce
  rw [rhs]
  exact sum_ne_zero_of_abs_lem

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end
