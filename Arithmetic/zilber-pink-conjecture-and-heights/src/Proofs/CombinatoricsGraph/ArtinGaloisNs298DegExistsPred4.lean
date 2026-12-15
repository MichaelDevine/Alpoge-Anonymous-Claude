import Proofs.MatrixLinear.ArtinGaloisNs1838CoreArithmeticNs226
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem
import Proofs.MatrixLinear.CDegAbsEq
import Proofs.MatrixLinear.MatrixLinearNs1842ArtinGaloisEq
set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace ArtinGaloisNs298
open MatrixLinearNs2372 OptimalSubvarieties NumberField
open CoreArithmeticNs1418 (ContainsSpecialLinear E core_arithmetic_le_lem_4468)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 MatrixLinearNs1586 IsMvpolyPolyCoeffNeZeroPred)
def IsDegExistsPred4 : Prop := ∀ g M c 𝒯, OptimalSubvarieties.CoreArithmeticNs3170 g M c 𝒯 → ∀ (r : ℕ) (𝔲 : OptimalSubvarieties.Sub r) R, ContainsSpecialLinear R → g ≤ R → r ≤ R → M ≤ R →
  (∀ S ∈ 𝔲, S.IsSymm) → MatrixLinearNs1724 𝔲 R → ∃ D : TensorLiouvilleNs16 g r M 𝔲, D.n ≤ E 4 R ∧ ∀ i, (D.α i).degree ≤ E 4 R
def IsNcardExistsPred50 : Prop := IsWittSubspaceEqPred1076 6 fun g r M 𝔲 D R => ∀ p ∈ absDef_574 g r, ∃ T ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p, MatrixLinearNs1586 M 𝔲 T ∧
  ∀ (k : AlgClosureLoc10) [NumberField k], MatrixLinearNs1842.hasDerivDef_8 M ∈ k → (∀ i, IsMvpolyPolyCoeffNeZeroPred (D.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) i)) ∧ (MatrixLinearNs1842.CoreArithmeticNs3204 k (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T))).ncard ≤ E 9 R
def IsSubmoduleAbsLePred2 : Prop := ∀ (g r : ℕ) (𝔲 : OptimalSubvarieties.Sub r) R, MatrixLinearNs1724 𝔲 R → ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) → MatrixLinearNs466 𝔩 N →
  MatrixLinearNs466 (subsetEqualIndicator g 𝔲 ⊔ 𝔩) (N + R)
theorem CombinatoricsGraphNs938.matrix_linear_mem_of_mvpoly_poly_lem_134 {k g r M R : ℕ} (l : ConvexMeasureSitesNs k g M) (h : CombinatoricsGraphNs938 g r M R) : ContainsSpecialLinear R ∧ g ≤ R ∧ r ≤ R ∧ M ≤ R :=
  ⟨(l.absProdDef_2.E 95).mono h.1, by have := h.2; omega, by have := h.2; omega, (core_arithmetic_le_lem_4468 95 M).trans h.1⟩
end ArtinGaloisNs298

namespace OptimalSubvarieties.ArtinGaloisNs1838
open Matrix Complex MatrixLinearNs2372
open CoreArithmeticNs1418 (E ContainsSpecialLinear Le)
variable {g r : ℕ}
theorem submodule_matrix_eq_lem_22 {𝔩 : Lie (g + r)} {N : ℕ} (h : MatrixLinearNs1724 𝔩.toSubmodule N) : MatrixLinearNs466 𝔩 N :=
  ⟨1, fun _ => one_mulVec _, h.trans (Submodule.span_mono fun A ⟨a, B, b, e⟩ => ⟨a, B, b, by
    rw [_root_.inv_one, show combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint (g + r)).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
      Matrix.one_mul, Matrix.mul_one]; exact e⟩)⟩
theorem submodule_eq_lem_232 (m1 : IsMatrixLinearIffPred110) {𝔲 : Sub r} {X : ℕ} (h : MatrixLinearNs1724 𝔲 X) : MatrixLinearNs1724 (subsetEqualIndicator g 𝔲).toSubmodule X := fun A hA => by
  obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  refine push (s := {A ∈ (subsetEqualIndicator g 𝔲).toSubmodule | MatrixLinearNs1146 X A}) h
    (matrixLinearDef_1478 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _)
    (fun B b m => ⟨((m1 g r).2.2.1 𝔲 _).2 ⟨_, m, rfl⟩, matrix_abs_le_lem_22.2 fun i j => ?_⟩) S hS
  change ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = linearRecurrenceDef 0 0 0 (abs_mem_lem_412 ℚ B) i j
  obtain ⟨x | x | x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i <;> obtain ⟨y | y | y, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j <;>
    first | (refine ⟨0, by simp, ?_⟩; simp [linearRecurrenceDef, core_arithmetic_eq_lem_17920]; done) | exact ⟨B x y, b x y, by simp [linearRecurrenceDef, core_arithmetic_eq_lem_17920]⟩
theorem combinatorics_graph_mem_of_submodule_matrix_lem {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {U : Submodule ℚ (Matrix m n ℚ)}
    {N : ℕ} (h : MatrixLinearNs1724 U N) (H : AddSubgroup (Matrix m n ℤ)) (hH : ∀ z, abs_mem_lem_412 ℚ z ∈ U →
      (∀ i j, |z i j| ≤ (2 * (Fintype.card (m × n) * coreArithmeticDef_352 (m × n) N) : ℕ)) → z ∈ H) (a) (ha : abs_mem_lem_412 ℚ a ∈ U) : a ∈ H := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i j, |a i j| ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun p : m × n => (a p.1 p.2).natAbs).bddAbove
    exact ⟨B, fun i j => by rw [← Int.natCast_natAbs]; exact_mod_cast hB ⟨(i, j), rfl⟩⟩
  induction B generalizing a with
  | zero => exact hH a ha fun i j => (hB i j).trans (Nat.cast_le.2 (Nat.zero_le _))
  | succ B ih =>
    by_cases c : B + 1 ≤ 2 * (Fintype.card (m × n) * coreArithmeticDef_352 (m × n) N)
    · exact hH a ha fun i j => (hB i j).trans (Nat.cast_le.2 c)
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := convex_measure_prop_lem h ((submoduleMatrixSubmoduleDef ℝ U).smul_mem 2⁻¹ (submodule_matrix_mem_lem_38 ha))
    generalize Fintype.card (m × n) * coreArithmeticDef_352 (m × n) N = K at c matrix_linear_ne_zero_lem_38
    have k : ∀ i j, |z i j| ≤ B ∧ |(a - z) i j| ≤ B := fun i j => by
      have h1 := abs_le.1 (matrix_linear_ne_zero_lem_38 i j)
      rw [show ((2⁻¹ : ℝ) • submoduleMatrixMatrixDef_2 (abs_mem_lem_412 ℚ a)) i j = 2⁻¹ * (a i j : ℝ) by simp [submoduleMatrixMatrixDef_2]] at h1
      have h2 : a i j - 2 * z i j ≤ 2 * K := by exact_mod_cast (by linarith [h1.2] : (a i j : ℝ) - 2 * z i j ≤ 2 * K)
      have h3 : 2 * z i j - a i j ≤ 2 * K := by exact_mod_cast (by linarith [h1.1] : 2 * (z i j : ℝ) - a i j ≤ 2 * K)
      have h4 := abs_le.1 (hB i j)
      rw [Matrix.sub_apply, abs_le, abs_le]
      omega
    rw [← add_sub_cancel z a]
    exact add_mem (ih z matrix_linear_mem_lem_1776 fun i j => (k i j).1)
      (ih _ (Set.mem_of_eq_of_mem ((matrixDef_370 ℚ).map_sub a z) (U.sub_mem ha matrix_linear_mem_lem_1776)) fun i j => (k i j).2)
def core_arithmetic_eq_lem_218 (o : complexAnalyticDef_96 r) : MatrixLinearNs1734 r ℚ →ₗ[ℚ] ℚ where
  toFun S := suppCoeffDef o ⬝ᵥ S *ᵥ suppCoeffDef o
  map_add' a b := by simp [add_mulVec]
  map_smul' c a := by simp [smul_mulVec]
theorem combinatorics_graph_eq_lem_3712 (o : complexAnalyticDef_96 r) : SmoothHypersurfaces 1 (core_arithmetic_eq_lem_218 o) := matrix_abs_le_lem_22.2 fun i j => by
  have e : core_arithmetic_eq_lem_218 o (single i j 1) = suppCoeffDef o i * suppCoeffDef o j := by
    change suppCoeffDef o ⬝ᵥ single i j 1 *ᵥ suppCoeffDef o = _
    rw [single_mulVec, one_mul]; exact dotProduct_single _ _ _
  have v : ∀ j, suppCoeffDef o j = 0 ∨ suppCoeffDef o j = 1 := fun j => by
    rcases o with _ | p
    · exact .inl rfl
    · simp only [suppCoeffDef, Option.elim_some]; split_ifs <;> simp
  rw [of_apply, e]
  rcases v i with a | a <;> rcases v j with b | b <;> rw [a, b]
  exacts [⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
theorem card_le_lem_154 (r : ℕ) : Fintype.card (MatrixLinearNs1842.CombinatoricsGraphNs978 r) ≤ r * r := (Fintype.card_subtype_le _).trans (by simp)
theorem card_sum_iff_lem_2 (r : ℕ) : Fintype.card (complexAnalyticDef_96 r) ≤ r * r + 1 := by
  rw [Fintype.card_option]; exact Nat.add_le_add_right (card_le_lem_154 r) 1
theorem submodule_matrix_card_le_lem {𝔲 : Sub r} {R : ℕ} (hB : ContainsSpecialLinear R) (hr : r ≤ R) (h : MatrixLinearNs1724 𝔲 R) : ∃ (K : ℕ) (t : Set (complexAnalyticDef_96 r → ℤ)),
    K ≤ E 2 R ∧ (∀ a ∈ t, ∀ o, (a o).natAbs ≤ K) ∧
      ∀ a, a ∈ AddSubgroup.closure t ↔ ∀ v ∈ C.SchemesCurvesNs400 𝔲, ∑ o, (a o : ℚ) * v o = 0 := by
  let lv : (complexAnalyticDef_96 r → ℚ) → Matrix Unit (complexAnalyticDef_96 r) ℚ →ₗ[ℚ] ℚ := fun v => ∑ o, v o • entryLinearMap ℚ ℚ () o
  have e : ∀ v x, lv v x = ∑ o, x () o * v o := fun v x => by
    simp only [lv, LinearMap.sum_apply, LinearMap.smul_apply, entryLinearMap_apply, smul_eq_mul, mul_comm]
  let U : Submodule ℚ (Matrix Unit (complexAnalyticDef_96 r) ℚ) := ⨅ v ∈ C.SchemesCurvesNs400 𝔲, LinearMap.ker (lv v)
  have hU : ∀ x, x ∈ U ↔ ∀ v ∈ C.SchemesCurvesNs400 𝔲, ∑ o, x () o * v o = 0 := fun x => by
    simp only [U, Submodule.mem_iInf, LinearMap.mem_ker, e]
  have q : ComplexAnalyticNs60 U (Fintype.card (Fin r × Fin r) * (1 * R) + 1) := ⟨lv '' {v ∈ C.SchemesCurvesNs400 𝔲 | ∀ o, ∃ z : ℤ,
      |z| ≤ (Fintype.card (Fin r × Fin r) * (1 * R) + 1 : ℕ) ∧ (z : ℚ) = v o}, by
      rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
      refine matrix_abs_le_lem_22.2 fun i o => (core_arithmetic_eq_lem_15176.2 o).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
      rw [of_apply, e]; simp [single], fun x => (hU x).trans ⟨by
      rintro hx _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
      exact (e v x).trans (hx v core_arithmetic_eq_lem_15176.1), by
      rintro hx _ (rfl | ⟨S, hS, rfl⟩)
      · exact (e _ x).symm.trans (hx _ ⟨1, ⟨.inl rfl, fun o => ⟨1, by rw [abs_one]; omega, Int.cast_one⟩⟩, rfl⟩)
      · have f : ∀ S, (∑ o, x () o • core_arithmetic_eq_lem_218 o) S = ∑ o, x () o * C.matrix_linear_prop_of_prime_lem_26 S o := fun S => by
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]; rfl
        have := push (s := {0}) h (∑ o, x () o • core_arithmetic_eq_lem_218 o) (fun B b m => (f _).trans ((e _ x).symm.trans (hx _
          ⟨_, ⟨.inr ⟨_, m, rfl⟩, fun o => ((combinatorics_graph_eq_lem_3712 o).val ⟨B, b, rfl⟩).imp fun z hz =>
            ⟨hz.1.trans (Nat.cast_le.2 (Nat.le_succ _)), hz.2⟩⟩, rfl⟩))) S hS
        rwa [Submodule.span_zero_singleton, Submodule.mem_bot, f] at this⟩⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (Fintype.card (Unit × complexAnalyticDef_96 r) * coreArithmeticDef_352 (Unit × complexAnalyticDef_96 r) (coreArithmeticDef_352 (Unit × complexAnalyticDef_96 r)
    (Fintype.card (Fin r × Fin r) * (1 * R) + 1))) := ⟨_, rfl⟩
  refine ⟨K, {a | (∀ v ∈ C.SchemesCurvesNs400 𝔲, ∑ o, (a o : ℚ) * v o = 0) ∧ ∀ o, (a o).natAbs ≤ K}, ?_, fun a h => h.2,
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have h1 : Fintype.card (Unit × complexAnalyticDef_96 r) ≤ E 1 R := by
      rw [Fintype.card_prod, Fintype.card_unit, one_mul]
      exact (card_sum_iff_lem_2 r).trans (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hB (((Le.coreArithmeticDef_56 hr).mul (Le.coreArithmeticDef_56 hr)).add Le.abelian_heights_le_lem_14))
    have h2 := (submodule_matrix_card_lt_lem hB (Nat.zero_le R) hr le_rfl).2.2.2.1
    rw [hK]
    exact CoreArithmeticNs1418.matrix_linear_eq_lem_192 hB (Le.mono (Le.mul Le.abelian_heights_le_lem_14 (Le.mul (Le.coreArithmeticDef_56 h1) (((card_eq_lem_484 _ _ h1).mono (j := 10)).val
      ((card_eq_lem_484 _ _ h1).val (((Le.coreArithmeticDef_56 h2).mul (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R)))).add Le.abelian_heights_le_lem_14))))))
  · exact (hU _).1 ((AddSubgroup.closure_le (U.toAddSubgroup.comap ((matrixDef_370 ℚ).toAddMonoidHom.comp
      (Pi.constAddMonoidHom Unit (complexAnalyticDef_96 r → ℤ))))).2 (fun a h => (hU _).2 h.1) ha)
  · exact AddSubgroup.mem_closure.2 fun H hH => combinatorics_graph_mem_of_submodule_matrix_lem (matrix_linear_eq_lem_2854 q)
      (H.comap (Pi.evalAddMonoidHom (fun _ : Unit => complexAnalyticDef_96 r → ℤ) ())) (fun z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 => hH (a := z ()) ⟨(hU _).1 matrix_linear_mem_lem_1776, fun o => by
        have := matrix_linear_ne_zero_lem_38 () o
        rw [← hK, ← Int.natCast_natAbs] at this
        exact Nat.cast_le.1 this⟩) (of fun _ => a) ((hU _).2 ha)
theorem combinatorics_graph_le_of_inj_lem {𝔲 : Sub r} {R : ℕ} (hB : ContainsSpecialLinear R) (hr : r ≤ R) (h : MatrixLinearNs1724 𝔲 R) {s : Finset (MatrixLinearNs1842.CombinatoricsGraphNs978 r)}
    (hs : Function.Injective fun (S : 𝔲) (m : s) => MatrixLinearNs1842.injDef_100 S.1 m.1) (e : 𝔲) (m : s) (h1 : MatrixLinearNs1842.injDef_100 e.1 m.1 = 1)
    (h0 : ∀ m' : s, m' ≠ m → MatrixLinearNs1842.injDef_100 e.1 m'.1 = 0) (m' : MatrixLinearNs1842.CombinatoricsGraphNs978 r) : (MatrixLinearNs1842.injDef_100 e.1 m').den ≤ E 2 R := by
  let W : Sub r := ⨅ a : {a : s // a ≠ m}, LinearMap.ker (core_arithmetic_eq_lem_218 (some a.1.1))
  have q : ComplexAnalyticNs60 W 1 := ⟨Set.range fun a : {a : s // a ≠ m} => core_arithmetic_eq_lem_218 (some a.1.1), by rintro _ ⟨a, rfl⟩; exact combinatorics_graph_eq_lem_3712 _,
    fun x => by simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Set.forall_mem_range]⟩
  have sp := matrix_linear_eq_lem_2854 ((matrix_linear_eq_lem_7846 h).convex_measure_prop_lem_8 q)
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ : ∃ x ∈ 𝔲 ⊓ W, MatrixLinearNs1146 (coreArithmeticDef_352 (Fin r × Fin r) (coreArithmeticDef_352 (Fin r × Fin r) R + 1)) x ∧ core_arithmetic_eq_lem_218 (some m.1) x ≠ 0 := by
    by_contra! c
    have := push (s := {0}) sp (core_arithmetic_eq_lem_218 (some m.1)) (fun B b mm => c _ mm ⟨B, b, rfl⟩) e.1
      ⟨e.2, (Submodule.mem_iInf _).2 fun a => h0 a.1 a.2⟩
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at this
    exact one_ne_zero (h1.symm.trans this)
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (combinatorics_graph_eq_lem_3712 (some m.1)).val core_arithmetic_le_lem_5742
  obtain ⟨w, -, complexAnalyticDef_38⟩ := (combinatorics_graph_eq_lem_3712 (some m')).val core_arithmetic_le_lem_5742
  have ex : (⟨x, x1.1⟩ : 𝔲) = (z : ℚ) • e := hs (funext fun a => by
    change core_arithmetic_eq_lem_218 (some a.1) x = core_arithmetic_eq_lem_218 (some a.1) ((z : ℚ) • e.1)
    rw [map_smul, smul_eq_mul]
    by_cases c : a = m
    · rw [c, ← matrix_linear_ne_zero_lem_38, show core_arithmetic_eq_lem_218 (some m.1) e.1 = 1 from h1, mul_one]
    · rw [show core_arithmetic_eq_lem_218 (some a.1) e.1 = 0 from h0 a c, mul_zero]; exact (Submodule.mem_iInf _).1 x1.2 ⟨a, c⟩)
  rw [← matrix_linear_ne_zero_lem_38] at core_arithmetic_le_lem_5916
  have e2 : MatrixLinearNs1842.injDef_100 e.1 m' = Rat.divInt w z := by
    rw [Rat.divInt_eq_div, eq_div_iff core_arithmetic_le_lem_5916, complexAnalyticDef_38, show x = (z : ℚ) • e.1 from congrArg Subtype.val ex, map_smul, mul_comm]
    rfl
  have h2 := (submodule_matrix_card_lt_lem hB (Nat.zero_le R) hr le_rfl).2.2.2.1
  rw [← Int.natCast_natAbs] at matrix_linear_mem_lem_1776
  rw [e2]
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 (Int.cast_ne_zero.1 core_arithmetic_le_lem_5916)) (Int.natCast_dvd.1 (Rat.den_dvd w z))).trans
    ((Nat.cast_le.1 matrix_linear_mem_lem_1776).trans (CoreArithmeticNs1418.matrix_linear_eq_lem_192 hB (Le.mono ((Le.coreArithmeticDef_56 h2).mul (Le.mul Le.abelian_heights_le_lem_14 (((card_eq_lem_484 _ _ h2).mono (j := 11)).val
      (((card_eq_lem_484 _ _ h2).val (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R))).add Le.abelian_heights_le_lem_14)))))))
theorem combinatorics_graph_prop_lem_1106 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) {M R : ℕ} {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) (hB : ContainsSpecialLinear R) (hg : g ≤ R) (hr : r ≤ R) :
    D.CoreArithmeticNs2664 (absDef_574 g r) (E 9 R) := by
  obtain ⟨𝔭, T, a, e, p⟩ := C.tensor_liouville_exists_lem_92 G l (g := g) (r := r)
  obtain ⟨f, pf, hf⟩ := matrix_linear_exists_of_submodule_lem_42 l.val_fld_388 _ (submodule_matrix_card_lt_lem hB hg hr le_rfl) (𝔭 := 𝔭.toSubmodule) fun A => ⟨a.2.1 A, p A⟩
  have := hf ⊤ 0 ⟨∅, fun _ h => h.elim, fun x => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  rw [top_inf_eq] at this
  refine ⟨𝔭, T, a, submodule_matrix_eq_lem_22 (matrix_linear_eq_of_matrix_lem_1150 this (CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 hB (pf.val Le.abelian_heights_le_lem_14).mono))), ?_⟩
  rw [e]
  refine Set.Subset.antisymm (fun _ h => artin_galois_mem_lem_1248 _ h) ?_
  rintro _ ⟨γ, h, T', h', rfl⟩
  exact polynomial_rings_mem_lem_578 G l (tensor_liouville_eq_lem_816 l h) h'
end OptimalSubvarieties.ArtinGaloisNs1838

namespace OptimalSubvarieties.C
open Matrix Complex MatrixLinearNs2372 Filter Topology MvPolynomial
open Finsupp (degree mapDomain linearCombination)
open CoreArithmeticNs1418 (Le)
theorem combinatorics_graph_eq_lem_2208 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (cl : CoreArithmeticNs2082) : ArtinGaloisNs298.IsDegExistsPred4 := by
  intro g M c₁ 𝒯 hg r 𝔲 R hB hg' hr hM IsMatrixSumEqPred2 sp
  obtain ⟨K, t, hK', hK, hφ⟩ := ArtinGaloisNs1838.submodule_matrix_card_le_lem hB hr sp
  classical
  have b := coreArithmeticDef_2492 g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := tensor_liouville_exists_lem_92 G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let A : Set (tensorLiouvilleDef_74 g r M →₀ ℕ) := {β | ∀ v ∈ SchemesCurvesNs400 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (complexAnalyticDef_96 r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [core_arithmetic_prop_lem_2660, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have MatrixLinearNs996 : 0 < Fintype.card (complexAnalyticDef_96 r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  have WittSubspaceWeightNs10 : Fintype.card (complexAnalyticDef_96 r) * (K + 1) ≤ CoreArithmeticNs1418.E 3 R := CoreArithmeticNs1418.matrix_linear_eq_lem_192 hB (Le.mul (Le.core_arithmetic_le_lem_78 (ArtinGaloisNs1838.card_sum_iff_lem_2 r)
    (((Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 hr)).mul (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 hr))).add Le.abelian_heights_le_lem_14)) ((Le.coreArithmeticDef_56 hK').add Le.abelian_heights_le_lem_14))
  generalize Fintype.card (complexAnalyticDef_96 r) * (K + 1) = N at dA MatrixLinearNs996 WittSubspaceWeightNs10
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  have n1 : n ≤ CoreArithmeticNs1418.E 4 R := by
    have := Fintype.card_le_of_injective (fun (i : Fin n) (k : tensorLiouvilleDef_74 g r M) => (⟨(e.symm i).1 k,
      Nat.lt_succ_of_le ((Finsupp.le_degree k _).trans (dA _ (e.symm i).2).le)⟩ : Fin (N + 1))) fun i j h =>
        e.symm.injective (Subtype.ext (Finsupp.ext fun k => Fin.mk.inj (congrFun h k)))
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin] at this
    exact this.trans (CoreArithmeticNs1418.matrix_linear_eq_lem_192 hB (((Le.coreArithmeticDef_56 WittSubspaceWeightNs10).add Le.abelian_heights_le_lem_14).pow (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (ArtinGaloisNs298.R.card_le_lem_370 hB hg' hr hM)))))
  obtain ⟨α, hα, primeDef_258⟩ : ∃ α : Fin n → tensorLiouvilleDef_74 g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', IsDegMemPred 𝔲 (α i) (α i') := fun i i' => matrix_linear_iff_lem_942.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : complexAnalyticDef_96 r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => primeDef_258 (matrix_det_eq_lem c fun _ => K + 1) fun v _ => by rw [sum_eq_lem_1496, prod_eq_lem_68]
  choose ι hι using fun c (k : tensorLiouvilleDef_74 g r M) => primeDef_258 (matrix_det_eq_lem c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [sum_eq_lem_1496, map_add, prod_eq_lem_68, combinatorics_graph_prop_lem_1212, up]
  choose tensorLiouvilleDef_126 hp using fun c i => primeDef_258 (matrix_det_eq_lem c (IsMvpolyPolyCardExistsPred10 (α i))) fun v h => by rw [← hα i v h, sum_eq_lem_1496, prod_eq_lem_68, sum_eq_lem_1496]
  have log_norm_eventually_lem_2 : ∀ c β, β + degree β • α (i₀ c) = matrix_det_eq_lem c (IsMvpolyPolyCardExistsPred10 β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, combinatorics_graph_prop_lem_1212, matrix_linear_eq_lem_12092]
      conv_lhs => rw [← up k.1]
      simp only [map_add, matrix_linear_eq_lem_12092, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (complexAnalyticDef_96 r → ℤ)), ∃ (m : ℕ) (d : complexAnalyticDef_96 r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ matrix_det_eq_lem c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (complexAnalyticDef_96 r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : complexAnalyticDef_96 r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ matrix_det_eq_lem c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := primeDef_258 (matrix_det_eq_lem c fun o => (K + 1 + a o).toNat) fun v core_arithmetic_eq_lem_15176 => by
        rw [sum_eq_lem_1496, prod_eq_lem_68, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v core_arithmetic_eq_lem_15176, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', h_eq_hyp_8490, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, h_eq_hyp_8490]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have inj_ne_zero_lem_14 : ∀ {x : tensorLiouvilleDef_74 g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, mvpolyPolyDef_182 x (matrix_det_eq_lem c d) ≠ 0 := fun h d => by
    rw [prod_eq_lem_58]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ absDef_574 g r, ∀ s : Finset (tensorLiouvilleDef_74 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, IsDegMemPred 𝔲 β β') →
      ∃ (γ : tensorLiouvilleDef_74 g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : complexAnalyticDef_96 r → ℕ), ∀ o, IsMvpolyPolyCardExistsPred10 β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (IsMvpolyPolyCardExistsPred10 β₀), fun o => _ - IsMvpolyPolyCardExistsPred10 β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (matrix_det_eq_lem c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (IsMvpolyPolyCardExistsPred10 β o : ℤ) - IsMvpolyPolyCardExistsPred10 β₀ o) ((hφ _).2 fun v core_arithmetic_eq_lem_15176 => by
        have := matrix_linear_iff_lem_942.1 (hs β hβ β₀ hβ₀) v core_arithmetic_eq_lem_15176
        rw [sum_eq_lem_1496, sum_eq_lem_1496, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : matrix_det_eq_lem c (IsMvpolyPolyCardExistsPred10 β) + matrix_det_eq_lem c d₀ + m • α (i₀ c) = matrix_det_eq_lem c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + matrix_det_eq_lem c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = matrix_det_eq_lem c (IsMvpolyPolyCardExistsPred10 β) + matrix_det_eq_lem c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [log_norm_eventually_lem_2]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨matrix_det_eq_lem c d₀ + m • α (i₀ c), degree z₀, supp_deg_iff_lem.1 (by
      rw [matrix_linear_eq_lem_2014, matrix_linear_eq_lem_8246, h₀]; exact mul_ne_zero (inj_ne_zero_lem_14 hc _) (pow_ne_zero _ (inj_ne_zero_lem_14 hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right MatrixLinearNs996 ?_)
    rw [← deg_abs_sum_exists_lem dg, ← deg_abs_sum_exists_lem dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M, ∀ i, (∀ x : tensorLiouvilleDef_74 g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → mvpolyPolyDef_182 x (α i) ≠ 0) → i ∈ V, IsMatrixSumEqPred2,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, polynomial_rings_mem_lem_236⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, IsCoreArithmeticExistsPred468, hρ⟩ => ?_, ?_⟩,
    fun π i => primeDef_258 _ fun v h => ?_, hom, gen⟩, n1, fun i => (dg i).trans_le (CoreArithmeticNs1418.up WittSubspaceWeightNs10)⟩
  · choose c hc using (b.off T hT).2
    exact inj_ne_zero_lem_14 hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => mvpolyPolyDef_182 (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 polynomial_rings_mem_lem_236 i (hc i h)
    have TensorLiouvilleStruct38 : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → mvpolyPolyDef_182 y z = mvpolyPolyDef_182 y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right MatrixLinearNs996 (by rw [← deg_abs_sum_exists_lem dg, ← deg_abs_sum_exists_lem dg, e])))) fun T _ => by
          rw [map_sub, supp_iff_lem_56, supp_iff_lem_56, deg_abs_eq_lem_4, deg_abs_eq_lem_4, e, sub_self]
      rwa [map_sub, supp_iff_lem_56, supp_iff_lem_56, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, primeSpectrumIdealPrimeSpectrumDef_10⟩ := submodule_exists_of_sum_prod_lem (Set.range fun o i => (IsMvpolyPolyCardExistsPred10 (α i) o : ℚ)) (fun i => y (tensorLiouvilleDef_126 c i))
      (fun i => hc _ fun x _ h => hp c i ▸ inj_ne_zero_lem_14 h _) fun p q h => by
        have := TensorLiouvilleStruct38 (∑ i, Finsupp.single (tensorLiouvilleDef_126 c i) (p i)) (∑ i, Finsupp.single (tensorLiouvilleDef_126 c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (matrix_det_eq_lem c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (IsMvpolyPolyCardExistsPred10 (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [abs_sum_prod_mem_lem_2, matrix_linear_eq_lem_1586] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have sumDef_200 : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ inj_ne_zero_lem_14 h _
    have core_arithmetic_le_lem_1694 : ∀ k, (∀ x : tensorLiouvilleDef_74 g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (torus_fourier_ne_zero_lem_4 _) (hc _ fun x a a' => by
      rw [hι, matrix_linear_eq_lem_2014, matrix_linear_eq_lem_1586, pow_one]; exact mul_ne_zero (inj_ne_zero_lem_14 a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      core_arithmetic_le_lem_1694 _ fun x a _ => a u h⟩, fun o => ⟨c o, core_arithmetic_le_lem_1694 _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, matrix_linear_eq_lem_13820]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change mvpolyPolyDef_182 _ _ = 0
              rw [h₀, prod_eq_lem_58]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := tensorLiouvilleDef_6 (M := M) l mvpoly_poly_eq_lem_1986 hT fun o => mul_ne_zero (torus_fourier_ne_zero_lem_4 (τ o))
              (inj_ne_zero_lem_14 this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change mvpolyPolyDef_182 _ _ = _; rw [hι, matrix_linear_eq_lem_2014, matrix_linear_eq_lem_1586, pow_one])
        rw [map_mul, eval_X, matrix_linear_eq_lem_13820] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left sumDef_200
    refine ⟨T, hT, matrix_linear_eq_lem_12252 (matrix_linear_prop_of_deg_lem dg par) (matrix_linear_eq_lem_3008 ⟨y (i₀ c) ^ N, pow_ne_zero _ sumDef_200, funext fun i => ?_⟩)⟩
    have := TensorLiouvilleStruct38 (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (tensorLiouvilleDef_126 c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← log_norm_eventually_lem_2, dg])
    simp only [matrix_linear_eq_lem_2014, matrix_linear_eq_lem_1586, pow_one, matrix_linear_eq_lem_2352] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, primeSpectrumIdealPrimeSpectrumDef_10]
    refine (deg_eq_lem_64 _ _ _).trans ?_
    rw [abs_eq_lem_658, sum_eq_lem_1496]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', IsDegMemPred 𝔲 β β' → mvpolyPolyDef_182 (co M T') β * mvpolyPolyDef_182 (co M T) β' = mvpolyPolyDef_182 (co M T') β' * mvpolyPolyDef_182 (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := IsAbsExistsPred358 (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, prod_eq_lem_2 α (co M T') (j i) = ρ ^ e * ∏ i, prod_eq_lem_2 α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (mvpolyPolyDef_182 (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (matrix_linear_eq_lem_11870 (by simp))
    obtain ⟨w, hw, primeSpectrumIdealPrimeSpectrumDef_10⟩ := submodule_exists_of_sum_prod_lem (SchemesCurvesNs400 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← prod_eq_lem_58]
        rw [div_eq_div_iff (inj_ne_zero_lem_14 hc _) (inj_ne_zero_lem_14 hc _)]
        exact cr _ _ (matrix_linear_iff_lem_942.2 fun v core_arithmetic_eq_lem_15176 => by rw [sum_eq_lem_1496, sum_eq_lem_1496, prod_eq_lem_68, prod_eq_lem_68, h v core_arithmetic_eq_lem_15176])
    obtain ⟨a, S, m, e2⟩ := matrix_linear_exists_of_submodule_lem_2 hw
    obtain ⟨m', matrix_linear_eq_lem_9940⟩ := matrix_linear_mem_lem_2646 l mvpoly_poly_eq_lem_1986 hT (submodule_abs_eq_lem_4 IsMatrixSumEqPred2 m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, torus_fourier_ne_zero_lem_4 a, funext fun k => by
      rw [e1, Pi.smul_apply, matrix_linear_eq_lem_9940, primeSpectrumIdealPrimeSpectrumDef_10, e2, artin_galois_eq_lem_10166, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (abs_exists_lem_138 l IsMatrixSumEqPred2 hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine matrix_linear_eq_lem_12252 ?_ (matrix_linear_prop_of_deg_lem dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (abs_exists_lem_138 l IsMatrixSumEqPred2 hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, torus_fourier_ne_zero_lem_4 (core_arithmetic_le_lem_114 (α (i₀ c)) S), funext fun i =>
      (matrix_linear_eq_lem_7250 l mvpoly_poly_eq_lem_1986 hT (submodule_abs_eq_lem_4 IsMatrixSumEqPred2 m) (α i)).trans (by rw [submodule_exists_lem_32 (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp
end OptimalSubvarieties.C

namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372 NumberField
open CoreArithmeticNs1418 (Le)
variable {g r : ℕ}
theorem matrix_linear_prop_lem_1622 (l : coreArithmeticDef_1042) : ArtinGaloisNs298.IsSubmoduleAbsLePred2 := by
  intro g r 𝔲 c sp
  have fix : ∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → ∀ A ∈ subsetEqualIndicator g 𝔲, combinatoricsGraphDef_32 γ.1 * A * combinatoricsGraphDef_32 γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.val_fld_388 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.val_fld_346 g r).1 ℚ).1 _).1 ((l.val_fld_346 g r).2.2.1 γ hγ).1
    have := (((l.val_fld_346 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [PolynomialRingsNs660])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← matrix_eq_lem_772, mul_inv_cancel, show combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [matrixLinearDef_962]
  obtain ⟨γ₀, h0, hc⟩ := ArtinGaloisNs1838.submodule_matrix_eq_lem_22 (ArtinGaloisNs1838.submodule_eq_lem_232 (g := g) l.val_fld_388 sp)
  refine fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩
  have norm_sum_eq_lem_28 := matrix_linear_le_lem_2026 l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (subsetEqualIndicator g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((subsetEqualIndicator g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (norm_sum_eq_lem_28 hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (norm_sum_eq_lem_28 hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : subsetEqualIndicator g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := subsetEqualIndicator g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
theorem ncard_exists_lem_2 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hg : CoreArithmeticNs3170 g M c 𝒯)
    {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) {R : ℕ} (hB : CoreArithmeticNs1418.ContainsSpecialLinear R) (hr : r ≤ R) (sp : MatrixLinearNs1724 𝔲 R) :
    ∃ n : ℕ, n ≤ CoreArithmeticNs1418.E 3 R ∧ ∀ p ∈ absDef_574 g r, ∃ T ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p, MatrixLinearNs1586 M 𝔲 T ∧
      ∀ (k : AlgClosureLoc10) [NumberField k], MatrixLinearNs1842.hasDerivDef_8 M ∈ k → (∀ i, IsMvpolyPolyCoeffNeZeroPred (D.θ T) i ∈ k) →
        (∀ i, IsAlgebraic ℚ (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) i)) ∧ (CoreArithmeticNs3204 k (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T))).ncard ≤ n := by
  classical
  have hu : PolynomialRingsNs2078 𝔲 := D.symm
  have coreArithmeticDef_2492 := b.val_fld_5832 g r M c 𝒯 hg
  obtain ⟨s, hs⟩ := bij_eq_lem_32 hu
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  have exp : ∀ S ∈ submoduleMatrixSubmoduleDef ℂ 𝔲, ∀ m', mvpoly_poly_tot_deg_eq_lem_16 S (some m') = ∑ m : s, mvpoly_poly_tot_deg_eq_lem_16 S (some m.1) * injDef_100 (e m).1 m' := fun S hS m' => by
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have lin : ∀ m', injDef_100 (∑ m : s, injDef_100 A m.1 • e m).1 m' = ∑ m : s, injDef_100 A m.1 * injDef_100 (e m).1 m' := fun m' => by
        simp [injDef_100, sum_mulVec, dotProduct_sum, smul_mulVec]
      have : (⟨A, hA⟩ : 𝔲) = ∑ m : s, injDef_100 A m.1 • e m := hs.1 (funext fun m => by
        simp only [lin, show ∀ a : s, injDef_100 (e a).1 m.1 = (Pi.single a 1 : s → ℚ) m from fun a => congrFun (he a) m]
        simp [Pi.single_apply])
      simp only [matrix_linear_eq_lem_5078]
      rw [← this] at lin
      exact_mod_cast lin m'
    | zero => simp [mvpoly_poly_tot_deg_eq_lem_16]
    | add x y _ _ a b => simp only [matrix_linear_eq_lem_4482, add_mul, Finset.sum_add_distrib, ← a, ← b]
    | smul c x _ a => simp only [matrix_linear_eq_zero_lem_1112, mul_assoc, ← Finset.mul_sum, ← a]
  let q : ℕ := ∏ x : s × CombinatoricsGraphNs978 r, (injDef_100 (e x.1).1 x.2).den
  have q0 : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  let Ω := Fintype.piFinset fun _ : complexAnalyticDef_96 r => Polynomial.nthRootsFinset q (1 : ℂ)
  have r2 : Le 1 (CoreArithmeticNs1418.E 2 R) (r * r) := (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 hr)).mul (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 hr))
  have witt_subspace_eq_lem_336 : Le 4 (CoreArithmeticNs1418.E 2 R) q := Le.core_arithmetic_le_lem_78 (Finset.prod_le_pow_card _ _ (CoreArithmeticNs1418.E 2 R) fun x _ =>
    ArtinGaloisNs1838.combinatorics_graph_le_of_inj_lem hB hr sp hs.1 (e x.1) x.1 ((congrFun (he x.1) x.1).trans (Pi.single_eq_same _ _))
      (fun a c => (congrFun (he x.1) a).trans (Pi.single_eq_of_ne c _)) x.2)
    ((Le.coreArithmeticDef_56 le_rfl).pow (Le.core_arithmetic_le_lem_78 (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe]
      exact Nat.mul_le_mul ((Finset.card_le_univ s).trans (ArtinGaloisNs1838.card_le_lem_154 r)) (ArtinGaloisNs1838.card_le_lem_154 r)) (r2.mul r2)))
  refine ⟨Ω.card, CoreArithmeticNs1418.matrix_linear_eq_lem_192 hB (Le.core_arithmetic_le_lem_78 ((Fintype.card_piFinset _).trans_le (Finset.prod_le_pow_card _ _ q fun _ _ =>
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots q 1)))
      (witt_subspace_eq_lem_336.pow (Le.core_arithmetic_le_lem_78 (ArtinGaloisNs1838.card_sum_iff_lem_2 r) (r2.add Le.abelian_heights_le_lem_14)).mono).mono), fun p hp => ?_⟩
  choose cc hc using (coreArithmeticDef_2492.off p hp).2
  let t : s → ℂ := fun m => Complex.log (OptimalSubvarieties.co M p (none, cc none) / OptimalSubvarieties.co M p (some m.1, cc (some m.1))) / (Real.pi * I)
  let S : ArtinGaloisNs1088 r := ∑ m : s, t m • (e m).1.map (Rat.cast : ℚ → ℂ)
  have hS : S ∈ submoduleMatrixSubmoduleDef ℂ 𝔲 := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e m).2, rfl⟩)
  have W : ∀ T ∈ absDef_574 g r, OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T = _ := fun T h => (((l.val_fld_3830 g r).2.2 T h).2.2.2.2.2 𝔲 hu).2.2.2
  have matrix_linear_ne_zero_lem_350 : p + IsMatrixCoeffMatrixEqZeroPred g S ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p := W p hp ▸ ⟨S, hS, rfl⟩
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have artin_galois_iff_lem_64 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have n0 : OptimalSubvarieties.co M (p + IsMatrixCoeffMatrixEqZeroPred g S) (none, cc none) ≠ 0 := by
    rw [matrix_linear_eq_lem_11548 l b.hB1 M hu hp hS, matrix_linear_eq_zero_lem_480, x0, mul_one]; exact hc none
  have n1 : ∀ m ∈ s, OptimalSubvarieties.co M (p + IsMatrixCoeffMatrixEqZeroPred g S) (some m, cc (some m)) = OptimalSubvarieties.co M (p + IsMatrixCoeffMatrixEqZeroPred g S) (none, cc none) := fun m hm => by
    have : mvpoly_poly_tot_deg_eq_lem_16 S (some m) = t ⟨m, hm⟩ := by
      have : mvpoly_poly_tot_deg_eq_lem_16 S (some m) = ∑ a : s, t a * mvpoly_poly_tot_deg_eq_lem_16 ((e a).1.map (Rat.cast : ℚ → ℂ)) (some m) := by
        simp [S, mvpoly_poly_tot_deg_eq_lem_16, sum_mulVec, dotProduct_sum, smul_mulVec]
      simp only [this, matrix_linear_eq_lem_5078, show ∀ a : s, injDef_100 (e a).1 m = (Pi.single a 1 : s → ℚ) ⟨m, hm⟩ from fun a => congrFun (he a) ⟨m, hm⟩]
      simp [Pi.single_apply, apply_ite]
    rw [matrix_linear_eq_lem_11548 l b.hB1 M hu hp hS, matrix_linear_eq_lem_11548 l b.hB1 M hu hp hS, matrix_linear_eq_zero_lem_480, x0, mul_one, this, ex,
      show 2 * Real.pi * I * (t ⟨m, hm⟩ / 2) = t ⟨m, hm⟩ * (Real.pi * I) by ring, div_mul_cancel₀ _ artin_galois_iff_lem_64,
      Complex.exp_log (div_ne_zero (hc _) (hc _)), mul_div_cancel₀ _ (hc _)]
  refine ⟨_, matrix_linear_ne_zero_lem_350, ⟨s, cc, hs, n0, n1⟩, fun k _ hz hk => ?_⟩
  have hT := matrix_linear_ne_zero_lem_350.1
  generalize p + IsMatrixCoeffMatrixEqZeroPred g S = T at n0 n1 hk hT ⊢
  have sub : CoreArithmeticNs3204 k (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) ⊆ (fun ω : complexAnalyticDef_96 r → ℂ => IsMvpolyPolyCoeffNeZeroPred fun i : tensorLiouvilleDef_74 g r M => OptimalSubvarieties.co M T i * ω i.1) '' Ω := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨T', -, -, val_lt_lem_128⟩ := b.val_fld_656 g r M hg.polynomial_rings_prop_lem_952.1 hg.galois_mem_lem_4 σ (hσ _ (by rw [MatrixLinearNs2372.hasDerivDef_8, matrix_linear_ne_zero_lem_36 hg.polynomial_rings_prop_lem_952.1]; exact zpow_mem hz _)) T hT
    obtain ⟨γ, hγ, T₁, h1, e1⟩ := (D.sep T hT T' val_lt_lem_128.2.1).1 (artin_galois_iff_lem_850 (D.matrix_linear_ne_zero_of_matrix_lem_2 hT)
      ((matrix_linear_eq_lem_8806 (matrix_linear_prop_lem_1206 D val_lt_lem_128)).trans (funext fun i => hσ _ (hk i))))
    have e2 := matrix_linear_eq_lem_8806 val_lt_lem_128
    rw [e1, artin_galois_eq_lem_1958 (((coreArithmeticDef_2492.mem γ).1 hγ).2 T₁ h1.1)] at e2
    obtain ⟨S', hS', rfl⟩ := W T hT ▸ h1
    rw [funext (matrix_linear_eq_lem_11548 l b.hB1 M hu hT hS')] at e2
    refine ⟨fun o => ex (mvpoly_poly_tot_deg_eq_lem_16 S' o / 2), Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => ?_), e2⟩
    rw [Polynomial.mem_nthRootsFinset q0]
    rcases o with _ | m'
    · rw [matrix_linear_eq_zero_lem_480, x0, one_pow]
    have : ∀ m : s, ∃ z : ℤ, q * (mvpoly_poly_tot_deg_eq_lem_16 S' (some m.1) * injDef_100 (e m).1 m') = 2 * z := fun m => by
      have h := congrFun e2 ((some m.1, cc (some m.1)), (none, cc none))
      simp only [IsMvpolyPolyCoeffNeZeroPred, n1 _ m.2, matrix_linear_eq_zero_lem_480, x0, mul_one, div_self n0, map_one, mul_div_cancel_left₀ _ n0] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      obtain ⟨w, hw⟩ : (injDef_100 (e m).1 m').den ∣ q := Finset.dvd_prod_of_mem (fun x : s × CombinatoricsGraphNs978 r => (injDef_100 (e x.1).1 x.2).den)
        (Finset.mem_univ (m, m'))
      have a : mvpoly_poly_tot_deg_eq_lem_16 S' (some m.1) = 2 * n := mul_left_cancel₀ artin_galois_iff_lem_64 (by linear_combination hn)
      have d : ((injDef_100 (e m).1 m' : ℚ) : ℂ) * (injDef_100 (e m).1 m').den = (injDef_100 (e m).1 m').num := by
        exact_mod_cast Rat.mul_den_eq_num (injDef_100 (e m).1 m')
      exact ⟨n * w * (injDef_100 (e m).1 m').num, by rw [a, hw]; push_cast; linear_combination 2 * n * w * d⟩
    choose z hz using this
    rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨∑ m, z m, ?_⟩
    have : q * mvpoly_poly_tot_deg_eq_lem_16 S' (some m') = 2 * ∑ m, (z m : ℂ) := by
      rw [exp S' hS', Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hz m
    push_cast
    linear_combination Real.pi * I * this
  have fin := (Ω.finite_toSet.image _).subset sub
  refine ⟨fun i => ?_, (Set.ncard_le_ncard sub (Ω.finite_toSet.image _)).trans
    ((Set.ncard_image_le Ω.finite_toSet).trans_eq (Set.ncard_coe_finset _))⟩
  have : IsAlgebraic k (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) i) := (G.f.val_fld_6430 k.toSubfield (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_1080 _ fun a h => MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_exists_lem_354 k h)).2.1 _
    ((fin.image fun x => x i).countable.mono (by rintro _ ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, rfl⟩))
  exact this.restrictScalars ℚ
theorem combinatorics_graph_eq_lem_5040 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) (artinGaloisDef_1108 : ArtinGaloisNs298.IsWittSubspaceEqPred1046) : ArtinGaloisNs298.IsNcardExistsPred50 := fun g M lv r 𝔲 D R scheme_eq_lem_284 p hp => by
  obtain ⟨hB, -, hr, -⟩ := scheme_eq_lem_284.1.matrix_linear_mem_of_mvpoly_poly_lem_134 lv
  obtain ⟨n, n1, h⟩ := ncard_exists_lem_2 G l b (artinGaloisDef_1108 g M lv).good D hB hr scheme_eq_lem_284.2.2.2
  obtain ⟨T, h1, h2, h3⟩ := h p hp
  exact ⟨T, h1, h2, fun k _ a b => ⟨(h3 k a b).1, (h3 k a b).2.trans (CoreArithmeticNs1418.up n1)⟩⟩
end OptimalSubvarieties.MatrixLinearNs1842
