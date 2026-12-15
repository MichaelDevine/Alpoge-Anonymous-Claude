module
public import Proofs.CoreArithmetic.MatrixLinearNs1650Zmod2Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2346WittSubspaceExistsPart2
import Proofs.MatrixLinear.CoreArithmeticNs2346WittPolyWitt

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}
namespace WittSubspaceNs1120
variable (S : WittSubspaceNs1120 D) (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ)

def deriv_norm_eq_zero_of_supp_lem (g : MatrixLinearNs806 p m) {d : ℕ} (j : Fin d → ℕ) : W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun l : Fin d => S.G γ (m + 1) (j l) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l))

open Classical in
def IsMatrixLinearExistsPred640 (N : CoreArithmeticNs3798 p m) : W.M.F :=
  if h : ∃ q : MatrixLinearNs806 p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ N = prod_eq_lem_8 q.1 q.2.2 then
    S.deriv_norm_eq_zero_of_supp_lem γ ι h.choose.1 h.choose.2.2 else 0

variable {γ} {ι} [W.IsDense] (hγ : CombinatoricsGraphNs812 p γ) {g : MatrixLinearNs806 p m} {d : ℕ} {j : Fin d → ℕ} {N N' : CoreArithmeticNs3798 p m}
include hγ

private theorem matrix_linear_lt_lem_230 (hj : ∀ l, j l ≤ m + 1) {d' : ℕ} (h : d ≤ d') :
    S.deriv_norm_eq_zero_of_supp_lem γ ι g j = S.deriv_norm_eq_zero_of_supp_lem γ ι g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  unfold deriv_norm_eq_zero_of_supp_lem
  rw [CoreArithmeticNs2346.core_arithmetic_eq_lem_4688 S (Z := fun l : Fin d' => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l)) (matrix_linear_eq_of_zmod_lem_106 g d') hγ
    (fun l => by split_ifs; exacts [hj _, Nat.zero_le _]) (Fin.castLEEmb h)
    fun l hl => dite_eq_right fun hlt => hl ⟨⟨l, hlt⟩, Fin.ext rfl⟩]
  congr 1 with k
  simp [Fin.castLEEmb]

theorem matrix_linear_le_lem_440 (hj : ∀ l, j l ≤ m + 1) {a : IsSubmoduleIffPred42 p m} (ha : IsPrimeIffPred22 a) {i : ℕ} (hi : i ≤ m + 1)
    (h : mvpolyPolyDef_42 a i ≤ prod_eq_lem_8 g j) : i * primeIntegralPrimeDef p γ γ ≤ tensorLiouvilleDef_126 (S.G γ (m + 1) i (polynomial_rings_iff_lem_218 ι a)) (S.deriv_norm_eq_zero_of_supp_lem γ ι g j) := by
  obtain ⟨core_arithmetic_prop_lem_2620, hout⟩ := (zmod_iff_lem_12 hj hi).1 h
  obtain ⟨e, he⟩ := (submodule_supp_iff_lem (p := p)).1 (submodule_eq_lem_286 (g.1.symm a) (m + 1))
  have hb : g.1.symm a ∈ low p m (max d e) := Finsupp.supported_mono
    (Set.Iio_subset_Iio (le_max_right _ _))
    (he ((matrix_linear_eq_lem_1652 (g.1.symm a)).ge (Submodule.mem_span_singleton_self _)))
  have hA := matrix_linear_eq_lem_4522 (ι := ι) ha
  rw [CoreArithmeticNs2346.matrix_linear_prop_of_sum_lem_8 hb] at hA ⊢
  rw [S.matrix_linear_lt_lem_230 hγ hj (le_max_left d _)]
  refine CoreArithmeticNs2346.sum_le_of_zmod_lem_28 S (matrix_linear_eq_of_zmod_lem_106 g _) hγ
    (fun l => by split_ifs; exacts [hj _, Nat.zero_le _]) hi (fun l => ?_) hA
  by_cases hl : (l : ℕ) < d
  · simpa [hl] using core_arithmetic_prop_lem_2620 ⟨l, hl⟩
  · simpa [hl] using hout l (not_lt.1 hl)

theorem matrix_linear_le_lem_298 (hj : ∀ l, j l ≤ m + 1) :
    norm_integral_eq_of_measurable_lem (S.deriv_norm_eq_zero_of_supp_lem γ ι g j) ^ 2 = primeIntegralPrimeDef p γ γ * logDef_34 (prod_eq_lem_8 g j) ⊥ := by
  rw [← convex_measure_eq_zero_lem_266, deriv_norm_eq_zero_of_supp_lem, CoreArithmeticNs2346.sum_eq_lem_2248 S (matrix_linear_eq_of_zmod_lem_106 g d) hγ hγ hj hj, abs_sum_eq_lem_22 hj]
  simp

private theorem matrix_linear_le_lem_1002 {g' : MatrixLinearNs806 p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (le : prod_eq_lem_8 g j ≤ prod_eq_lem_8 g' j') :
    primeIntegralPrimeDef p γ γ * logDef_34 (prod_eq_lem_8 g j) ⊥ ≤ tensorLiouvilleDef_126 (S.deriv_norm_eq_zero_of_supp_lem γ ι g j) (S.deriv_norm_eq_zero_of_supp_lem γ ι g' j') := by
  rw [abs_sum_eq_lem_22 hj, Finset.mul_sum, convex_measure_eq_lem_500, deriv_norm_eq_zero_of_supp_lem]
  refine (Finset.sum_le_sum fun l _ => ?_).trans (abs_sum_le_lem_160 _ _ _)
  rw [convex_measure_eq_lem_500, mul_comm]
  exact S.matrix_linear_le_lem_440 hγ hj' (zmod_iff_lem_54 g l) (hj l) ((le_iSup _ l).trans le)

private theorem matrix_linear_eq_lem_10498 {g' : MatrixLinearNs806 p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (e : prod_eq_lem_8 g j = prod_eq_lem_8 g' j') : S.deriv_norm_eq_zero_of_supp_lem γ ι g j = S.deriv_norm_eq_zero_of_supp_lem γ ι g' j' := by
  have h := S.matrix_linear_le_lem_1002 (ι := ι) hγ hj hj' e.le
  have n := S.matrix_linear_le_lem_298 (ι := ι) (g := g) hγ hj
  have n' := S.matrix_linear_le_lem_298 (ι := ι) (g := g') hγ hj'
  rw [← e] at n'
  unfold tensorLiouvilleDef_126 at h
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem matrix_linear_exists_lem_846 (hj : ∀ l, j l ≤ m + 1) : S.IsMatrixLinearExistsPred640 γ ι (prod_eq_lem_8 g j) = S.deriv_norm_eq_zero_of_supp_lem γ ι g j := by
  have ex : ∃ q : MatrixLinearNs806 p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ prod_eq_lem_8 g j = prod_eq_lem_8 q.1 q.2.2 :=
    ⟨(g, ⟨d, j⟩), hj, rfl⟩
  unfold IsMatrixLinearExistsPred640
  rw [dite_eq_left ex]
  exact S.matrix_linear_eq_lem_10498 hγ ex.choose_spec.1 hj ex.choose_spec.2.symm

theorem matrix_linear_eq_zero_lem_1636 : S.IsMatrixLinearExistsPred640 γ ι (⊥ : CoreArithmeticNs3798 p m) = 0 := by
  have e : (⊥ : CoreArithmeticNs3798 p m) = prod_eq_lem_8 (1 : MatrixLinearNs806 p m) (Fin.elim0 : Fin 0 → ℕ) := by simp [prod_eq_lem_8]
  rw [e, S.matrix_linear_exists_lem_846 hγ fun l => l.elim0, deriv_norm_eq_zero_of_supp_lem]
  simp [core_arithmetic_prop_lem_1546]

theorem matrix_linear_eq_lem_13140 {a : IsSubmoduleIffPred42 p m} (ha : IsPrimeIffPred22 a) {i : ℕ} (hi : i ≤ m + 1) :
    S.IsMatrixLinearExistsPred640 γ ι (mvpolyPolyDef_42 a i) = S.G γ (m + 1) i (polynomial_rings_iff_lem_218 ι a) := by
  obtain ⟨g, rfl⟩ := ha
  have e : mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g 0) i = prod_eq_lem_8 g fun _ : Fin 1 => i := by simp [prod_eq_lem_8]
  rw [e, S.matrix_linear_exists_lem_846 hγ fun _ => hi, deriv_norm_eq_zero_of_supp_lem]
  simp [core_arithmetic_prop_lem_1546, convex_measure_eq_lem_2852]

theorem matrix_linear_eq_lem_4984 (h : N.FG) : ConvexMeasureConeNs14 (S.IsMatrixLinearExistsPred640 γ ι N) ∧ ConvexMeasureConeNs2 (zmodDef_204 ι N) (S.IsMatrixLinearExistsPred640 γ ι N) ∧
    norm_integral_eq_of_measurable_lem (S.IsMatrixLinearExistsPred640 γ ι N) ^ 2 = primeIntegralPrimeDef p γ γ * logDef_34 N ⊥ := by
  obtain ⟨g, d, j, hj, rfl⟩ := CoreArithmeticNs2346.matrix_linear_exists_lem_666 h
  rw [S.matrix_linear_exists_lem_846 hγ hj]
  refine ⟨(CoreArithmeticNs2346.core_arithmetic_eq_lem_2962 S (matrix_linear_eq_of_zmod_lem_106 g d) hγ hj).1, ?_, S.matrix_linear_le_lem_298 hγ hj⟩
  refine ConvexMeasureConeNs2.mono (fun r hr => ?_) (matrix_linear_eq_lem_5580 hj).2
  rw [deriv_norm_eq_zero_of_supp_lem, abs_eq_lem_178]
  congr 1
  funext l
  exact S.zmod_le_lem_40 hγ (hj l) (matrix_linear_eq_lem_4522 (zmod_iff_lem_54 g l)) r (funext fun ω => congrFun (congrFun hr ω) l)

theorem matrix_linear_eq_lem_13440 (h : N.FG) (g : MatrixLinearNs806 p m) : rho _ ι g • S.IsMatrixLinearExistsPred640 γ ι N = S.IsMatrixLinearExistsPred640 γ ι (matrix_linear_eq_lem_120 g N) := by
  obtain ⟨g', d, j, hj, rfl⟩ := CoreArithmeticNs2346.matrix_linear_exists_lem_666 h
  rw [submodule_eq_lem_136, S.matrix_linear_exists_lem_846 hγ hj, S.matrix_linear_exists_lem_846 hγ hj, deriv_norm_eq_zero_of_supp_lem, deriv_norm_eq_zero_of_supp_lem, abs_eq_lem_178]
  congr 1 with l
  rw [(S.convex_measure_le_lem_3974 hγ (hj l)).eqv _ _ (matrix_linear_eq_lem_4522 (zmod_iff_lem_54 g' l)), matrix_linear_eq_lem_7352]
  rfl

theorem matrix_linear_le_lem_904 (h : N'.FG) (le : N ≤ N') :
    primeIntegralPrimeDef p γ γ * logDef_34 N ⊥ ≤ tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) (S.IsMatrixLinearExistsPred640 γ ι N') := by
  obtain ⟨g', d', j', hj', rfl⟩ := CoreArithmeticNs2346.matrix_linear_exists_lem_666 h
  obtain ⟨g, d, j, hj, rfl⟩ := CoreArithmeticNs2346.matrix_linear_exists_lem_666 (matrix_linear_eq_lem_13260 h le)
  rw [S.matrix_linear_exists_lem_846 hγ hj, S.matrix_linear_exists_lem_846 hγ hj']
  exact S.matrix_linear_le_lem_1002 hγ hj hj' le

theorem matrix_linear_eq_lem_13806 {γ' : ℝ → ℝ≥0} (hγ' : CombinatoricsGraphNs812 p γ') (le : N ≤ low p m d) :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) (S.IsMatrixLinearExistsPred640 γ' ι (low p m d)) = primeIntegralPrimeDef p γ γ' * logDef_34 N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := core_arithmetic_prop_lem_3372 le
  rw [CoreArithmeticNs2346.supp_eq_lem_50 hg hg', S.matrix_linear_exists_lem_846 hγ hj, S.matrix_linear_exists_lem_846 hγ' fun _ => le_rfl, deriv_norm_eq_zero_of_supp_lem, deriv_norm_eq_zero_of_supp_lem,
    CoreArithmeticNs2346.sum_eq_lem_2248 S (matrix_linear_eq_of_zmod_lem_106 g d) hγ hγ' hj fun _ => le_rfl, abs_sum_eq_lem_22 hj]
  simp [hj]

theorem matrix_linear_le_lem_1632 (h : N.FG) {u : W.M.F} (hu : ConvexMeasureNs956 u) : 0 ≤ tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) u := by
  obtain ⟨g, d, j, hj, rfl⟩ := CoreArithmeticNs2346.matrix_linear_exists_lem_666 h
  rw [S.matrix_linear_exists_lem_846 hγ hj, deriv_norm_eq_zero_of_supp_lem, convex_measure_eq_lem_500]
  refine (Finset.sum_nonneg fun l _ => ?_).trans (abs_sum_le_lem_160 _ _ _)
  rw [convex_measure_eq_lem_500]
  exact convex_measure_le_lem_1746 (S.convex_measure_le_lem_3974 hγ (hj l)) (S.convex_measure_prop_lem_922 hγ hγ le_rfl le_rfl (hj l))
    (matrix_linear_eq_lem_4522 (zmod_iff_lem_54 g l)) hu

theorem matrix_linear_eq_lem_2488 (h : N ≤ low p m d) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d))) (S.IsMatrixLinearExistsPred640 γ ι N) = primeIntegralPrimeDef_2 p γ * logDef_34 N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := core_arithmetic_prop_lem_3372 h
  obtain ⟨f, f'⟩ := CoreArithmeticNs2346.matrix_linear_eq_lem_13490 (ι := ι) hg hg'
  rw [convex_measure_eq_lem_5488 f f', S.matrix_linear_exists_lem_846 hγ hj, deriv_norm_eq_zero_of_supp_lem,
    CoreArithmeticNs2346.sum_eq_lem_1240 S (matrix_linear_eq_of_zmod_lem_106 g d) hγ hj, abs_sum_eq_lem_22 hj]

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
