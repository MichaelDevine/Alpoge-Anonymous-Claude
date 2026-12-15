import Proofs.MatrixLinear.ArtinGaloisNs3056CoreArithmetic224
import Proofs.ArtinGalois.CoreArithmeticNs3762CoreArithmeticNs226
import Proofs.MatrixLinear.LTMatrixLinear828
import Proofs.MatrixLinear.MatrixLinearNs2232MatrixLinearEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056
open Matrix PureShimura.LT PureShimura.LT.A PureShimura.Lie PureShimura.L Complex Submodule
open Module (finrank)
open Top (CoreArithmeticNs2402 CoreArithmeticNs228)
variable {D : PolynomialRingsNs280} {E : CoreArithmeticNs2402} (p : CoreArithmeticNs228 D E) {V : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)} {t x y : IsPolynomialRingsEqPred490 D.n ℂ} {i j : Fin p.m} {σ : LinearRecurrenceNs94}

theorem sumDef (d : i ≠ j) (a : x ∈ core_arithmetic_le_lem (p.U i)) (b : y ∈ core_arithmetic_le_lem (p.U j)) : B D.L x y = 0 := linear_recurrence_eq_zero_lem_28 (V := ⊥) (fun u c w e => by
  rw [← matrix_eq_lem_2240, matrix_linear_iff_lem_1120.1 (p.sum.2 j i d.symm e) u c]; exact funext fun _ => Rat.cast_zero) a b
theorem combinatorics_graph_exists_lem_6 (h : ∀ j, core_arithmetic_le_lem (p.U j) ≤ V) (x) : x ∈ V :=
  submodule_le_lem_38.2 (fun _ m => iSup_le (a := coreArithmeticDef_224 V) (fun j _ c => h j (matrix_linear_iff_lem_1016.2 c)) (p.sum.1.ge m)) (Top.U.submodule_eq_lem_112 x)
theorem abs_mem_lem_150 (j) (x) : ∀ y ∈ W (p.P j), B D.L x y ∈ W (p.P j) := submodule_iff_lem_90.1 (combinatorics_graph_exists_lem_6 p (fun i u a => submodule_iff_lem_90.2 fun y b => by
  obtain rfl | d := eq_or_ne i j
  exacts [polyIdealPrimeDef _ a b, mvpoly_poly_coeff_le_lem_62 (sumDef p d a (submodule_le_lem_98 _ b))]) x)
theorem combinatoricsGraphDef_120 (j σ i) : S σ ((p.P j).e i) ∈ core_arithmetic_le_lem (p.U j) := (p.P j).gen.1.2 σ i
theorem matrix_linear_eq_zero_lem_170 (h : ∀ j σ i, B D.L x (S σ ((p.P j).e i)) = 0) : x = 0 := matrix_linear_eq_zero_lem_210 D.mem (ext_iff_mulVec.2 fun y =>
  (LinearMap.mem_ker.1 (combinatorics_graph_exists_lem_6 p (V := LinearMap.ker (B D.L x)) (fun j => A.gen _ (fun u a v b => by
    rw [LinearMap.mem_ker] at a b ⊢
    exact (IsDerivExistsPred14 x u v).trans (by rw [a, b]; simp)) (h j)) y)).trans (zero_mulVec _).symm)
theorem all (h : ∀ j σ, ∀ x ∈ W (p.P j), S σ x ∈ V) (x) : x ∈ V := combinatorics_graph_exists_lem_6 p (fun j => by
  have k : ∀ u, IsNormAbsLtPred (W (p.P j)) ≤ (IsNormAbsLtPred (W (p.P j))).comap (B D.L u) := fun u => matrix_linear_subset_lem_54 fun σ y c => by
    rw [mem_comap, matrix_linear_exists_lem_1152]; exact submodule_mem_lem_326 σ (abs_mem_lem_150 p j _ y c)
  exact (A.gen (p.P j) (W := IsNormAbsLtPred (W (p.P j))) (fun u _ y b => show B D.L u y ∈ _ from k u b) fun σ i => submodule_mem_lem_326 σ (submodule_mem_lem_332 i)).trans
    (matrix_linear_subset_lem_54 (h j))) x
def T : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ) := ⨅ (j) (σ) (i), (ℂ ∙ S σ ((p.P j).e i)).comap ((B D.L).flip (S σ ((p.P j).e i)))
theorem coeff_iff_lem_50 : t ∈ T p ↔ ∀ j σ i, ∃ a : ℂ, a • S σ ((p.P j).e i) = B D.L t (S σ ((p.P j).e i)) := by
  simp [T, mem_iInf, mem_span_singleton]
theorem matrix_linear_eq_lem_7200 : MatrixLinearNs1204 (T p) := fun ρ t h => (coeff_iff_lem_50 p).2 fun j σ i =>
  let ⟨a, e⟩ := (coeff_iff_lem_50 p).1 h j (σ.trans ρ.symm) i
  ⟨ρ a, by rw [← artin_galois_eq_lem_2548 ρ (S σ _), ← matrix_eq_lem_1498, ← artin_galois_eq_lem_8172, artin_galois_eq_lem_6302 ρ.symm, e]⟩
theorem matrix_linear_mem_lem_2556 : mvpoly_poly_eq_lem_10 D.y₀ ∈ T p := (coeff_iff_lem_50 p).2 fun _ σ i => ⟨_, (matrix_linear_eq_lem_5466 _ σ i).symm⟩
theorem matrix_linear_mem_lem_1788 (j k) : polynomial_rings_prop_lem_12 (p.P j) k ∈ T p := (coeff_iff_lem_50 p).2 fun i σ l => by
  have m : polynomial_rings_prop_lem_12 (p.P j) k ∈ W (p.P j) := artin_galois_mem_lem_134 (submodule_mem_lem_332 k) (submodule_le_lem_174 k)
  obtain rfl | d := eq_or_ne j i
  · by_cases q : A.CoreArithmeticNs226 E σ (.refl ℂ)
    · exact (matrix_linear_eq_lem_6740 p.cm q).elim (fun h => ⟨_, ((h _ _ (matrix_linear_exists_lem_1226 _ l)).2 k).symm⟩) fun h => ⟨_, ((h _ _ (matrix_linear_exists_lem_1226 _ l)).2 k).symm⟩
    · exact ⟨0, (zero_smul _ _).trans ((det_eq_lem_342 _).polynomialRingsDef_124 (p.core_arithmetic_eq_lem_18274 j).1 (fun z => q z.symm) m (submodule_mem_lem_332 l)).symm⟩
  · exact ⟨0, (zero_smul _ _).trans (sumDef p d (submodule_le_lem_98 _ m) (combinatoricsGraphDef_120 p i σ l)).symm⟩
variable {p}
theorem matrix_linear_eq_zero_lem_168 (a : t ∈ T p) (b : x ∈ T p) : B D.L t x = 0 := matrix_linear_eq_zero_lem_170 p fun j σ i => by
  obtain ⟨⟨c, e⟩, c', e'⟩ := And.intro ((coeff_iff_lem_50 p).1 a j σ i) ((coeff_iff_lem_50 p).1 b j σ i)
  have := IsDerivExistsPred14 (L := D.L) t x (S σ ((p.P j).e i))
  rw [← e, ← e', map_smul, map_smul, ← e, ← e', smul_comm] at this
  exact (add_eq_right.1 this.symm)
theorem matrix_linear_mem_lem_1962 (h : ∀ t ∈ T p, B D.L t x = 0) : x ∈ T p := (coeff_iff_lem_50 p).2 fun j σ i => by
  obtain ⟨q, R⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem D.mem (abs_mem_lem_150 p j)
  obtain ⟨c, e⟩ := R.line _ _ (B D.L (S σ.symm x) ((p.P j).e i)) (by simp) (matrix_linear_exists_lem_1226 _ i) ((det_eq_lem_342 _).e0 i)
    ⟨abs_mem_lem_150 p j _ _ (submodule_mem_lem_332 i), fun k => by
      rw [IsDerivExistsPred14, (matrix_linear_exists_lem_1226 _ i).2, map_smul, matrix_linear_exists_lem_1152, h _ (matrix_linear_eq_lem_7200 p _ _ (matrix_linear_mem_lem_1788 p j k)), map_zero, map_zero, LinearMap.zero_apply, zero_add]⟩
  exact ⟨σ c, by rw [matrix_linear_exists_lem_1152, ← e, artin_galois_eq_lem_8172]⟩
theorem sum_ne_zero_lem_52 (a : t ∈ T p) (j) : ∃ c : Fin (p.r j) → ℂ, ∀ v x, MatrixLinearNs2518 (p.P j) v x → B D.L t x = (∑ k, v k * c k) • x := by
  choose c e using (coeff_iff_lem_50 p).1 a j
  exact ⟨_, fun v x h => h.tor (fun i => (e (.refl ℂ) i).symm) fun i => ⟨c (val_lt_lem_128.trans (.refl ℂ)) i, by
    rw [show (p.P j).f i = _ from (det_eq_lem_342 _).PolynomialRingsNs90 i (.refl ℂ), map_smul, ← e, smul_comm]⟩⟩
theorem matrix_linear_eq_zero_lem_334 {a b : ℂ} (h : B D.L t x = a • x) (h' : B D.L t y = b • y) (d : a + b ≠ 0) : x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ y = 0 := by
  have := matrix_eq_lem_1636 (L := D.L) t x y
  rw [← artin_galois_eq_lem_5694, ← artin_galois_eq_lem_5694, h, h', smul_dotProduct, mulVec_smul, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
  exact (smul_eq_zero.1 this).resolve_left d

def coreArithmeticDef_14 (x : IsPolynomialRingsEqPred490 D.n ℂ) : Fin 2 → IsPolynomialRingsEqPred490 D.n ℂ := ![x, S val_lt_lem_128 x]
def sum_eq_lem_26 (x : IsPolynomialRingsEqPred490 D.n ℂ) (_ : Fin 1) : IsPolynomialRingsEqPred490 D.n ℂ := B D.L x (S val_lt_lem_128 x)
abbrev PolynomialRingsNs1210 (x : IsPolynomialRingsEqPred490 D.n ℂ) := IsNormAbsLtPred (Set.range (coreArithmeticDef_14 x))
abbrev PolynomialRingsNs1846 (x : IsPolynomialRingsEqPred490 D.n ℂ) := IsNormAbsLtPred (Set.range (sum_eq_lem_26 x))
theorem absSumAbsDef {a b} (c : a ∈ span ℂ (Set.range (coreArithmeticDef_14 x))) (e : b ∈ span ℂ (Set.range (coreArithmeticDef_14 x))) : B D.L a b ∈ span ℂ (Set.range (sum_eq_lem_26 x)) := by
  have t : B D.L x (S val_lt_lem_128 x) ∈ span ℂ (Set.range (sum_eq_lem_26 x)) := subset_span ⟨0, rfl⟩
  obtain ⟨⟨r, rfl⟩, s, rfl⟩ := And.intro ((mem_span_range_iff_exists_fun ℂ).1 c) ((mem_span_range_iff_exists_fun ℂ).1 e)
  simp only [Fin.sum_univ_two, show coreArithmeticDef_14 x 0 = x from rfl, show coreArithmeticDef_14 x 1 = S val_lt_lem_128 x from rfl, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, deriv_mem_lem_10, det_sum_eq_of_matrix_lem (S val_lt_lem_128 x) x, smul_zero, zero_add, add_zero]
  exact add_mem (smul_mem _ _ (smul_mem _ _ (neg_mem t))) (smul_mem _ _ (smul_mem _ _ t))
theorem mvpolyPolyDef_186 (s : MatrixLinearNs1204 V) (a : x ∈ V) (b : B D.L x (S val_lt_lem_128 x) ∈ V) : PolynomialRingsNs1210 x ⊔ PolynomialRingsNs1846 x ≤ V :=
  sup_le (fun _ => matrix_linear_mem_of_submodule_lem_90 .id fun σ => Fin.forall_fin_two.2 ⟨s σ _ a, s σ _ (s val_lt_lem_128 _ a)⟩) fun _ => matrix_linear_mem_of_submodule_lem_90 .id fun σ _ => s σ _ b
theorem matrix_linear_eq_lem_13554 : MatrixLinearNs1204 (PolynomialRingsNs1210 x ⊔ PolynomialRingsNs1846 x) := fun σ w a => by
  obtain ⟨u, b, c, d, rfl⟩ := mem_sup.1 a
  rw [map_add]
  exact add_mem_sup (submodule_mem_lem_348 σ u b) (submodule_mem_lem_348 σ c d)
section
variable {v : Fin (p.r j) → ℤ} (h : MatrixLinearNs2518 (p.P j) v x)
include h
theorem convexMeasureDef_860 : ∀ i, ∃ u, (u = v ∨ u = -v) ∧ MatrixLinearNs2518 (p.P j) u (coreArithmeticDef_14 x i) := Fin.forall_fin_two.2 ⟨⟨_, .inl rfl, h⟩, _, .inr rfl, h.val_lt_lem_128⟩
theorem artinGaloisDef_1108 (i) : coreArithmeticDef_14 x i ∈ W (p.P j) := (convexMeasureDef_860 h i).choose_spec.2.1
theorem matrix_linear_eq_lem_46 (i) : sum_eq_lem_26 x i ∈ W (p.P j) := artin_galois_mem_lem_134 h.1 h.val_lt_lem_128.1
theorem submoduleMvpolyPolyDef (a : t ∈ T p) (σ i) : ∃ c : ℂ, B D.L t (S σ (coreArithmeticDef_14 x i)) = c • S σ (coreArithmeticDef_14 x i) :=
  let ⟨_, e⟩ := sum_ne_zero_lem_52 (matrix_linear_eq_lem_7200 p σ.symm t a) j
  ⟨_, by rw [matrix_linear_exists_lem_1152, e _ _ (convexMeasureDef_860 h i).choose_spec.2, artin_galois_eq_lem_8172]⟩
theorem matrix_exists_lem_38 : PolynomialRingsNs1846 x ≤ T p := fun _ => matrix_linear_mem_of_submodule_lem_90 .id fun σ _ => matrix_linear_eq_lem_7200 p σ _ (matrix_linear_mem_lem_1962 fun t a => by
  obtain ⟨c, e⟩ := sum_ne_zero_lem_52 a j
  rw [sum_eq_lem_26, IsDerivExistsPred14, e _ _ h, e _ _ h.val_lt_lem_128]; simp)
theorem matrix_linear_mem_lem_432 (t) (a : t ∈ T p) : ∀ w ∈ PolynomialRingsNs1210 x ⊔ PolynomialRingsNs1846 x, B D.L t w ∈ PolynomialRingsNs1210 x ⊔ PolynomialRingsNs1846 x := fun w b => by
  obtain ⟨u, c, w, e, rfl⟩ := mem_sup.1 b
  rw [map_add, matrix_linear_eq_zero_lem_168 a (matrix_exists_lem_38 h e), add_zero]
  refine mem_sup_left (matrix_linear_mem_of_submodule_lem_90 (B D.L t) (fun σ i => ?_) c)
  obtain ⟨c, e⟩ := submoduleMvpolyPolyDef h a σ i
  rw [e]
  exact smul_mem _ c (submodule_mem_lem_326 σ ⟨i, rfl⟩)
variable (v0 : v ≠ 0)
include v0
theorem sum_eq_lem_1946 : PolynomialRingsNs1210 x ⊓ T p = ⊥ := eq_bot_iff.2 fun w a => polynomial_rings_dvd_of_mvpoly_poly_lem D.mem (matrix_linear_eq_lem_7200 p val_lt_lem_128) (fun w b => mvpoly_poly_coeff_le_lem_62 (matrix_linear_eq_zero_lem_168 (matrix_linear_mem_lem_2556 p) b)) w a.2 fun t b => by
  obtain ⟨l, convexMeasureDef_642⟩ := matrix_linear_exists_lem_1254 (p.P j) v0
  rw [← toBilin'_apply']
  refine matrix_linear_mem_of_submodule_lem_90 ((toBilin' (matrix_linear_mem_lem_2370 D.L ℂ)).flip t) (N := ⊥) (fun σ i => ?_) a.1
  obtain ⟨u, c, e⟩ := convexMeasureDef_860 h i
  show toBilin' (matrix_linear_mem_lem_2370 D.L ℂ) (S σ (coreArithmeticDef_14 x i)) t = 0
  rw [toBilin'_apply']
  refine matrix_linear_eq_zero_lem_334 (t := S σ (polynomial_rings_prop_lem_12 (p.P j) l)) (by rw [← matrix_eq_lem_1498, e.2, artin_galois_eq_lem_8172]) ((matrix_linear_eq_zero_lem_168 (matrix_linear_eq_lem_7200 p σ _ (matrix_linear_mem_lem_1788 p j l)) b).trans (zero_smul ℂ t).symm) ?_
  rcases c with rfl | rfl <;> simpa [neg_vecMul] using convexMeasureDef_642
variable (x0 : x ≠ 0)
include x0
theorem matrix_linear_mem_lem_962 (σ) (a : A.CoreArithmeticNs226 E σ (.refl ℂ)) (i) : S σ (coreArithmeticDef_14 x i) ∈ span ℂ (Set.range (coreArithmeticDef_14 x)) := by
  obtain ⟨q, R⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem D.mem (abs_mem_lem_150 p j)
  have matrixDef_798 : ∀ u y, u = v ∨ u = -v → MatrixLinearNs2518 (p.P j) u y → y ∈ span ℂ (Set.range (coreArithmeticDef_14 x)) := by
    rintro _ y (rfl | rfl) a
    · obtain ⟨c, rfl⟩ := R.line _ _ _ v0 h x0 a
      exact smul_mem _ c (subset_span ⟨0, rfl⟩)
    · obtain ⟨c, rfl⟩ := R.line _ _ _ (neg_ne_zero.2 v0) h.val_lt_lem_128 (artin_galois_exists_lem_728 x0) a
      exact smul_mem _ c (subset_span ⟨1, rfl⟩)
  obtain ⟨u, b, c⟩ := convexMeasureDef_860 h i
  exact (matrix_linear_eq_lem_6740 p.cm a).elim (fun e => matrixDef_798 _ _ b (e _ _ c)) fun e => matrixDef_798 _ _ (b.symm.imp neg_eq_iff_eq_neg.2 (congrArg _)) (e _ _ c)
theorem complexAnalyticDef_22 : ∀ t ∈ PolynomialRingsNs1210 x ⊔ PolynomialRingsNs1846 x, ∀ w ∈ PolynomialRingsNs1210 x ⊔ PolynomialRingsNs1846 x, B D.L t w ∈ PolynomialRingsNs1210 x ⊔ PolynomialRingsNs1846 x := fun t a w b => by
  obtain ⟨u, c, t, e, rfl⟩ := mem_sup.1 a
  rw [map_add, LinearMap.add_apply]
  refine add_mem ?_ (matrix_linear_mem_lem_432 h t (matrix_exists_lem_38 h e) w b)
  obtain ⟨u', c', w, e', rfl⟩ := mem_sup.1 b
  rw [map_add, det_sum_eq_of_matrix_lem u w]
  refine add_mem (mem_sup_right (matrix_linear_mem_of_submodule_lem_90 (B D.L u) (fun ρ k => matrix_linear_mem_of_submodule_lem_90 ((B D.L).flip (S ρ (coreArithmeticDef_14 x k))) (fun σ i => ?_) c) c'))
    (neg_mem (matrix_linear_mem_lem_432 h w (matrix_exists_lem_38 h e') u (mem_sup_left c)))
  rw [LinearMap.flip_apply, matrix_linear_exists_lem_1152, artin_galois_eq_lem_6302]
  by_cases c : A.CoreArithmeticNs226 E (σ.trans ρ.symm) (.refl ℂ)
  · exact submodule_mem_lem_426 ρ (absSumAbsDef (matrix_linear_mem_lem_962 h v0 x0 _ c i) (subset_span ⟨k, rfl⟩))
  · exact mvpoly_poly_coeff_le_lem_62 ((congrArg (S ρ) ((det_eq_lem_342 _).polynomialRingsDef_124 (p.core_arithmetic_eq_lem_18274 j).1 c (artinGaloisDef_1108 h i) (artinGaloisDef_1108 h k))).trans (map_zero _))
theorem linear_recurrence_eq_lem_476 : B D.L x (S val_lt_lem_128 x) ≠ 0 := fun z => by
  obtain ⟨l, convexMeasureDef_642⟩ := matrix_linear_exists_lem_1254 (p.P j) v0
  refine x0 (polynomial_rings_dvd_of_mvpoly_poly_lem D.mem (W := span ℂ (Set.range (coreArithmeticDef_14 x))) (fun w => matrix_linear_mem_of_submodule_lem_60 (S val_lt_lem_128) (matrix_linear_mem_lem_962 h v0 x0 val_lt_lem_128 fun _ _ => id))
    (fun w => matrix_linear_mem_of_submodule_lem_60 (B D.L (mvpoly_poly_eq_lem_10 D.y₀)) fun i => ?_) x (subset_span ⟨0, rfl⟩) fun w a => ?_)
  · obtain ⟨c, e : B D.L _ (coreArithmeticDef_14 x i) = c • coreArithmeticDef_14 x i⟩ := submoduleMvpolyPolyDef h (matrix_linear_mem_lem_2556 p) (.refl ℂ) i
    rw [e]
    exact smul_mem _ c (subset_span ⟨i, rfl⟩)
  rw [← toBilin'_apply']
  refine matrix_linear_mem_of_submodule_lem_60 (toBilin' (matrix_linear_mem_lem_2370 D.L ℂ) x) (N := ⊥) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) a <;> rw [mem_bot, toBilin'_apply']
  · exact matrix_linear_eq_zero_lem_334 (h.2 l) (h.2 l) (add_self_eq_zero.not.2 convexMeasureDef_642)
  · have := matrix_eq_lem_1636 (L := D.L) x (polynomial_rings_prop_lem_12 (p.P j) l) (S val_lt_lem_128 x)
    rw [← artin_galois_eq_lem_5694, ← artin_galois_eq_lem_5694, det_sum_eq_of_matrix_lem, h.2, z, mulVec_zero, dotProduct_zero, neg_dotProduct, neg_inj, smul_dotProduct] at this
    exact (smul_eq_zero.1 this).resolve_left convexMeasureDef_642
theorem lin_indep_submodule_eq_of_finrank_lem_6 : finrank ℂ ↥(PolynomialRingsNs1210 x ⊔ PolynomialRingsNs1846 x) = 3 * finrank ℂ ↥((PolynomialRingsNs1210 x ⊔ PolynomialRingsNs1846 x) ⊓ T p) := by
  obtain ⟨q, R⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem D.mem (abs_mem_lem_150 p j)
  obtain ⟨d, matrixLinearDef_510⟩ := R.dim D.mem (p.core_arithmetic_eq_lem_18274 j).1 p.cm
  obtain ⟨l, convexMeasureDef_642⟩ := matrix_linear_exists_lem_1254 (p.P j) v0
  have d2 := matrixLinearDef_510 2 (coreArithmeticDef_14 x) (LinearIndependent.pair_iff.2 fun a b e => by
    have := congrArg (B D.L (polynomial_rings_prop_lem_12 (p.P j) l)) e
    rw [map_add, map_smul, map_smul, h.2, h.val_lt_lem_128.2, map_zero, smul_comm a, smul_comm b, eq_neg_of_add_eq_zero_right e, smul_neg,
      ← neg_smul, ← add_smul, smul_smul, smul_eq_zero_iff_left x0, mul_eq_zero] at this
    obtain rfl := this.resolve_left (by simpa [neg_vecMul] using convexMeasureDef_642)
    exact ⟨rfl, Or.resolve_right (by simpa using e) (artin_galois_exists_lem_728 (σ := val_lt_lem_128) x0)⟩) (artinGaloisDef_1108 h) (matrix_linear_mem_lem_962 h v0 x0)
  have d1 := matrixLinearDef_510 1 (sum_eq_lem_26 x) (linearIndependent_unique_iff.2 (linear_recurrence_eq_lem_476 h v0 x0)) (matrix_linear_eq_lem_46 h) fun σ a _ => by
    rw [sum_eq_lem_26, matrix_eq_lem_1498]; exact absSumAbsDef (matrix_linear_mem_lem_962 h v0 x0 σ a 0) (matrix_linear_mem_lem_962 h v0 x0 σ a 1)
  have := finrank_sup_add_finrank_inf_eq (PolynomialRingsNs1210 x) (PolynomialRingsNs1846 x)
  rw [eq_bot_iff.2 ((inf_le_inf_left _ (matrix_exists_lem_38 h)).trans (sum_eq_lem_1946 h v0).le), finrank_bot, d1, d2] at this
  rw [sup_comm, sup_inf_assoc_of_le _ (matrix_exists_lem_38 h), sum_eq_lem_1946 h v0, sup_bot_eq, sup_comm, d1]
  omega
theorem ArtinGaloisNs1780 {q} (R : MatrixLinearNs932 (p.P j) q) (z : v ⬝ᵥ (p.P j).μ σ = 0) (a : y ∈ PolynomialRingsNs1210 x ⊔ PolynomialRingsNs1846 x) : B D.L (S σ.symm (mvpoly_poly_eq_lem_10 D.y₀)) (q *ᵥ y) = 0 := by
  have o : ∀ {ι : Type} {g : ι → _} {y}, (∀ i, g i ∈ W (p.P j)) → (∀ ρ, A.CoreArithmeticNs226 E ρ (.refl ℂ) → ∀ i,
      B D.L (S σ.symm (mvpoly_poly_eq_lem_10 D.y₀)) (S ρ (g i)) = 0) → y ∈ IsNormAbsLtPred (Set.range g) → B D.L (S σ.symm (mvpoly_poly_eq_lem_10 D.y₀)) (q *ᵥ y) = 0 := fun a b =>
    matrix_linear_mem_of_submodule_lem_90 (B D.L (S σ.symm (mvpoly_poly_eq_lem_10 D.y₀)) ∘ₗ q.mulVecLin) (N := ⊥) fun ρ i => by
      rw [mem_bot, LinearMap.comp_apply, mulVecLin_apply]
      by_cases e : A.CoreArithmeticNs226 E ρ (.refl ℂ)
      · rw [R.id _ ((det_eq_lem_342 _).artin_galois_mem_lem_938 p.cm e (a i)), b ρ e]
      · rw [R.IsTensorLiouvilleLtPred D.mem (p.core_arithmetic_eq_lem_18274 j).1 e (a i), map_zero]
  obtain ⟨u, c, w, e, rfl⟩ := mem_sup.1 a
  rw [mulVec_add, map_add, o (matrix_linear_eq_lem_46 h) (fun ρ _ i => matrix_linear_eq_zero_lem_168 (matrix_linear_eq_lem_7200 p _ _ (matrix_linear_mem_lem_2556 p)) (matrix_exists_lem_38 h (submodule_mem_lem_326 ρ ⟨i, rfl⟩))) e, add_zero]
  refine o (artinGaloisDef_1108 h) (fun ρ e i => matrix_linear_mem_of_submodule_lem_60 (B D.L _) (N := ⊥) (fun i => ?_) (matrix_linear_mem_lem_962 h v0 x0 ρ e i)) c
  obtain ⟨u, b, c⟩ := convexMeasureDef_860 h i
  rw [mem_bot, ← artin_galois_eq_lem_2466 σ (coreArithmeticDef_14 x i), ← matrix_eq_lem_1498, c.matrix_linear_eq_lem_5466 p.cm, show u ⬝ᵥ (p.P j).μ σ = 0 by rcases b with rfl | rfl <;> simp [z], Int.cast_zero,
    mul_zero, zero_smul, map_zero]
omit v0 in
theorem matrix_linear_exists_lem_198 (al : p.CoreArithmeticNs186) (IsMvpolyPolyCoeffNeZeroPred : ComplexAnalyticNs2 (p.A j) v) : ∃ τ, v ⬝ᵥ (p.P j).μ τ = 0 := by
  obtain ⟨_, ⟨τ, rfl⟩, c, e⟩ := witt_subspace_eq_lem_30 (𝓜 := Set.range (p.P j).μ) (p.P j).matrix_linear_le_lem_378.1 (p.core_arithmetic_eq_lem_18274 j).2.1 (p.core_arithmetic_eq_lem_18274 j).2.2.1 ⟨_, val_lt_lem_128, rfl⟩
    (Set.forall_mem_range.2 fun τ l => al j τ _ ⟨_, .s 0 l .z, by simp⟩) IsMvpolyPolyCoeffNeZeroPred
  obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := norm_le_of_matrix_abs_lem_2 D.mem (artin_galois_exists_lem_728 x0) (h.matrix_linear_eq_lem_5466 p.cm τ)
  have := Int.cast_injective (mul_left_cancel₀ I_ne_zero log_sum_prod_exists_lem)
  have := abs_le.1 m1
  exact ⟨τ, by omega⟩
end
theorem matrix_linear_eq_zero_lem_1646 {q u} (R : MatrixLinearNs932 (p.P j) q) (z : B D.L (S σ.symm (mvpoly_poly_eq_lem_10 D.y₀)) (q *ᵥ A.coeff_deg_sum_mem_lem u) = 0) (a : u ∈ p.U j)
    (matrixLinearDef_216 : IsNilpotent (ad D.L ℚ u)) : u = 0 := by
  have matrix_linear_mem_lem_1776 : ∀ w ∈ W (p.P j), B D.L (A.coeff_deg_sum_mem_lem u - q *ᵥ A.coeff_deg_sum_mem_lem u) w = 0 := fun w b => by
    rw [det_sum_eq_of_matrix_lem, map_sub, ← R.polynomialRingsDef_124, R.id _ (by rw [det_sum_eq_of_matrix_lem]; exact neg_mem (abs_mem_lem_150 p j _ w b)), sub_self, neg_zero]
  have pl : A.CoreArithmeticNs226 E ((σ.trans val_lt_lem_128).trans σ.symm) (.refl ℂ) := fun c d e => σ.symm_apply_eq.2
    (((p.cm.2.2 σ c d).2.symm.trans (congrArg σ e) :))
  obtain ⟨w, hw⟩ := log_le_lem (x := S σ (q *ᵥ A.coeff_deg_sum_mem_lem u)) (by
    have := R.matrix_linear_eq_zero_of_det_lem D.mem (x := S ((σ.trans val_lt_lem_128).trans σ.symm) (A.coeff_deg_sum_mem_lem u - q *ᵥ A.coeff_deg_sum_mem_lem u)) fun w b => by
      rw [← artin_galois_eq_lem_2548 ((σ.trans val_lt_lem_128).trans σ.symm) w, ← matrix_eq_lem_1498, matrix_linear_mem_lem_1776 _ ((det_eq_lem_342 _).artin_galois_mem_lem_938 p.cm (σ := ((σ.trans val_lt_lem_128).trans σ.symm).symm)
        (fun c d e => (RingEquiv.symm_apply_eq _).2 (pl c d e).symm) b), map_zero]
    rw [map_sub, matrix_linear_eq_lem_1762, mulVec_sub, R.id _ ((det_eq_lem_342 _).artin_galois_mem_lem_938 p.cm pl (R.mem _)), sub_eq_zero, ← artin_galois_eq_lem_6302, ← artin_galois_eq_lem_6302] at this
    exact ((congrArg (S σ) this).trans (artin_galois_eq_lem_2548 _ _)).symm)
  have artin_galois_le_lem_2152 : ad D.L ℂ (q *ᵥ A.coeff_deg_sum_mem_lem u) = q * ad D.L ℂ (A.coeff_deg_sum_mem_lem u) := ext_iff_mulVec.2 fun w => by
    rw [← mulVec_mulVec, ← artin_galois_eq_lem_5694, ← artin_galois_eq_lem_5694, det_sum_eq_of_matrix_lem, ← R.polynomialRingsDef_124, det_sum_eq_of_matrix_lem (A.coeff_deg_sum_mem_lem u), mulVec_neg]
  have n0 : IsNilpotent (ad D.L ℂ (A.coeff_deg_sum_mem_lem u)) := (congrArg IsNilpotent (matrix_linear_eq_lem_13454 u)).mpr (matrixLinearDef_216.map (algebraMap ℚ ℂ).mapMatrix)
  have n1 : IsNilpotent (ad D.L ℂ (q *ᵥ A.coeff_deg_sum_mem_lem u)) := by
    rw [artin_galois_le_lem_2152]
    exact Commute.isNilpotent_mul_left (ext_iff_mulVec.2 fun w => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact R.polynomialRingsDef_124 _ w) n0
  have abelianHeightsDef_260 : ad D.L ℝ D.y₀ *ᵥ w = 0 := inj_ne_zero_lem_10 (by rw [inj_eq_lem_266, hw, matrix_linear_exists_lem_1152, z, map_zero]; exact funext fun _ => rfl)
  have complexAnalyticDef_38 : w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ w = 0 := ofReal_eq_zero.1 (by
    rw [matrix_inj_exists_lem_10, hw, artin_galois_eq_lem_1046, matrix_linear_eq_lem_12614, (isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_left n1)).eq_zero, map_zero])
  obtain rfl := MatrixLinearNs806.MatrixLinearNs2232.matrix_linear_eq_zero_lem_1284 (mem_connectedComponentIn D.mem) abelianHeightsDef_260 complexAnalyticDef_38.ge
  rw [show q *ᵥ A.coeff_deg_sum_mem_lem u = 0 from by_contra fun z => artin_galois_exists_lem_728 z (hw.symm.trans (funext fun _ => rfl)), sub_zero] at matrix_linear_mem_lem_1776
  refine convex_measure_eq_lem_6694 ((matrix_linear_eq_zero_lem_170 p fun i ρ c => ?_).trans matrix_iff_lem_34.symm)
  obtain rfl | e := eq_or_ne j i
  · rw [matrix_linear_exists_lem_1152, matrix_linear_eq_lem_1762, matrix_linear_mem_lem_1776 _ (submodule_mem_lem_332 c), map_zero]
  · exact sumDef p e (matrix_linear_iff_lem_1016.2 a) (combinatoricsGraphDef_120 p i ρ c)
theorem finrankSubmoduleDef_8 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (al : p.CoreArithmeticNs186) {v} (v0 : v ≠ 0) (IsMvpolyPolyCoeffNeZeroPred : ComplexAnalyticNs2 (p.A j) v) (h : MatrixLinearNs2518 (p.P j) v x) (x0 : x ≠ 0)
    (m0 : v ⬝ᵥ (p.P j).μ σ ≠ 0) : ∃ U, IsFinrankEqZeroPred D.y₀ (coreArithmeticDef_224 (T p)) U ∧ S σ x ∈ core_arithmetic_le_lem U := by
  have e1 := abs_eq_zero_lem_320 a2 (matrix_linear_eq_lem_13554 (x := x))
  have matrixLinearDef_1608 : S σ x ∈ core_arithmetic_le_lem (coreArithmeticDef_224 (PolynomialRingsNs1210 x ⊔ PolynomialRingsNs1846 x)) := e1.ge (mem_sup_left (submodule_mem_lem_326 σ ⟨0, rfl⟩))
  have polynomial_rings_eq_lem_2682 : ∀ u ∈ coreArithmeticDef_224 (PolynomialRingsNs1210 x ⊔ PolynomialRingsNs1846 x), ad D.L ℝ D.y₀ *ᵥ matrix_linear_prop_of_prime_lem_26 u ∈ matrixLinearDef_666 (coreArithmeticDef_224 (PolynomialRingsNs1210 x ⊔ PolynomialRingsNs1846 x)) := fun u a => by
    rw [← artin_galois_iff_lem_40, e1, inj_eq_lem_266]; exact matrix_linear_mem_lem_432 h _ (matrix_linear_mem_lem_2556 p) _ a
  refine ⟨_, ⟨⟨⟨mem_connectedComponentIn D.mem, matrix_linear_mem_of_submodule_lem_182 (complexAnalyticDef_22 h v0 x0), polynomial_rings_eq_lem_2682⟩, fun U s le u a => ?_⟩, matrix_linear_mem_of_submodule_lem_182 (matrix_linear_mem_lem_432 h), ?_, fun u a matrixLinearDef_216 => ?_⟩, matrixLinearDef_1608⟩
  · have := matrix_linear_iff_lem_604 (B D.L (mvpoly_poly_eq_lem_10 D.y₀)) (V := core_arithmetic_le_lem U) (fun u a =>
      (congrArg (· ∈ core_arithmetic_le_lem U) (inj_eq_lem_266 D.y₀ (matrix_linear_prop_of_prime_lem_26 u))).mp (artin_galois_iff_lem_40.2 (le ⟨polynomial_rings_eq_lem_2682 u a, _, rfl⟩))) matrixLinearDef_1608
    rw [h.matrix_linear_eq_lem_5466 p.cm, smul_mem_iff _ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 m0))] at this
    have xU := submodule_matrix_mem_lem_18 σ.symm _ this
    rw [artin_galois_eq_lem_2466] at xU
    exact matrix_linear_iff_lem_1016.1 (mvpolyPolyDef_186 submodule_matrix_mem_lem_18 xU (linear_recurrence_eq_zero_lem_28 (fun u a w b => by rw [← matrix_eq_lem_2240]; exact matrix_linear_iff_lem_1016.2 (s u a w b)) xU (submodule_matrix_mem_lem_18 val_lt_lem_128 x xU)) a)
  · rw [← finrank_eq_lem_196, ← finrank_eq_lem_196, submodule_iff_lem_50, e1, abs_eq_zero_lem_320 a2 (matrix_linear_eq_lem_7200 p), lin_indep_submodule_eq_of_finrank_lem_6 h v0 x0]
  · obtain ⟨q, R⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem D.mem (abs_mem_lem_150 p j)
    obtain ⟨τ, z⟩ := matrix_linear_exists_lem_198 h x0 al IsMvpolyPolyCoeffNeZeroPred
    exact matrix_linear_eq_zero_lem_1646 R (ArtinGaloisNs1780 h v0 x0 R z a) (matrix_linear_iff_lem_1016.1 (mvpolyPolyDef_186 submodule_matrix_mem_lem_18 (submodule_le_lem_98 _ h.1) (submodule_le_lem_98 _ (matrix_linear_eq_lem_46 h 0)) a)) matrixLinearDef_216
theorem matrix_linear_le_lem_2354 {n : ℕ} {Q : MatrixLinearNs1520 n → Prop} : matrixLinearDef_666 (⨆ U, ⨆ _ : Q U, U) ≤ ⨆ U, ⨆ _ : Q U, matrixLinearDef_666 U := by
  have : (⨆ U, ⨆ _ : Q U, U) ≤ ((⨆ U, ⨆ _ : Q U, matrixLinearDef_666 U).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft (Fin n)) :=
    iSup₂_le fun U b u c => show matrix_linear_prop_of_prime_lem_26 u ∈ (⨆ U, ⨆ _ : Q U, matrixLinearDef_666 U) from mem_iSup_of_mem U (mem_iSup_of_mem b (submodule_iff_lem_144 c))
  exact submodule_iff_lem_198.2 this
theorem matrix_linear_le_lem_2364 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (a) : a ∈ coreArithmeticDef_224 (T p) ↔ ∀ b ∈ coreArithmeticDef_224 (T p), ad D.L ℚ a *ᵥ b = 0 := by
  refine ⟨fun c b d => convex_measure_eq_lem_6694 ?_, fun h => matrix_linear_iff_lem_830.2 (matrix_linear_mem_lem_1962 fun t c => ?_)⟩
  · rw [matrix_eq_lem_2240, matrix_iff_lem_34, matrix_linear_eq_zero_lem_168 (matrix_linear_iff_lem_830.1 c) (matrix_linear_iff_lem_830.1 d)]
  · rw [← abs_eq_zero_lem_320 a2 (matrix_linear_eq_lem_7200 p)] at c
    rw [det_sum_eq_of_matrix_lem, neg_eq_zero, ← mem_bot ℂ]
    exact matrix_linear_iff_lem_604 (B D.L (A.coeff_deg_sum_mem_lem a)) (fun b d => mvpoly_poly_coeff_le_lem_62 (by rw [← matrix_eq_lem_2240, h b d, matrix_iff_lem_34])) c
theorem core_arithmetic_exists_lem_710 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (al : p.CoreArithmeticNs186) {U₀} (h₀ : ∀ U, IsFinrankEqZeroPred D.y₀ (coreArithmeticDef_224 (T p)) U → U ≤ U₀) (m : x ∈ W (p.P j)) :
    x ∈ ((core_arithmetic_le_lem U₀).comap (B D.L (mvpoly_poly_eq_lem_10 D.y₀))).comap (S σ) := by
  obtain ⟨q, R⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem D.mem (abs_mem_lem_150 p j)
  refine R.span.trans (span_le.2 fun x a => ?_) m
  rw [SetLike.mem_coe, mem_comap, mem_comap]
  obtain ⟨i, rfl⟩ | ⟨x0, v, v0, IsMvpolyPolyCoeffNeZeroPred, h⟩ := a
  · exact mvpoly_poly_coeff_le_lem_62 (matrix_linear_eq_zero_lem_168 (matrix_linear_mem_lem_2556 p) (matrix_linear_eq_lem_7200 p σ _ (matrix_linear_mem_lem_1788 p j i)))
  rw [h.matrix_linear_eq_lem_5466 p.cm]
  by_cases z : v ⬝ᵥ (p.P j).μ σ = 0
  · exact mvpoly_poly_coeff_le_lem_62 (by rw [z, Int.cast_zero, mul_zero, zero_smul])
  obtain ⟨U, a, b⟩ := finrankSubmoduleDef_8 a2 al v0 IsMvpolyPolyCoeffNeZeroPred h x0 z
  exact smul_mem _ _ (matrix_linear_iff_lem_604 .id (fun u c => matrix_linear_iff_lem_1016.2 (h₀ U a c)) b)
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) : IsFinrankExistsPred134 := fun D ⟨E, p, al⟩ => by
  refine ⟨coreArithmeticDef_224 (T p), ⟨mem_connectedComponentIn D.mem, fun a c b d => ?_, ?_⟩, matrix_linear_le_lem_2364 a2, le_trans ?_ matrix_linear_le_lem_2354⟩
  · rw [(matrix_linear_le_lem_2364 a2 a).1 c b d]; exact zero_mem _
  · rw [← artin_galois_iff_lem_40, abs_eq_zero_lem_320 a2 (matrix_linear_eq_lem_7200 p)]; exact matrix_linear_mem_lem_2556 p
  rintro _ ⟨w, rfl⟩
  rw [← artin_galois_iff_lem_40, mulVecLin_apply, inj_eq_lem_266, ← mem_comap]
  exact all p (fun j σ x m => mem_comap.1 (core_arithmetic_exists_lem_710 a2 al (fun U a => le_iSup₂_of_le U a le_rfl) m)) _
end PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056
