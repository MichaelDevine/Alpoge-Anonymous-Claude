import Proofs.ComplexAnalytic.CMatrixAbsExists
import Proofs.CoreArithmetic.PCoreArithmeticEqPart3

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.C.CoreArithmeticNs3114
open MatrixLinearNs2372 Matrix Complex CoreArithmeticNs1418 CoreArithmeticNs1418.P
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080)
variable {g M : ℕ}

def Q (c : MatrixLinearNs1568 g M) (b : ℕ) (F : complexAnalyticDef_90 g → MatrixLinearNs774 g → ℂ) : Prop :=
  (∀ v ∈ ConvexMeasureNs1340 g, ConvexMeasureDynNs (F v)) ∧ CoreArithmeticNs226 (complexAnalyticDef_138 M) b fun v => sumDef_210 M c (F v) v / MatrixLinearNs2180 M v
def submoduleDef_14 (M : ℕ) (v : complexAnalyticDef_90 g) (i : Option (Fin g)) (u : MatrixLinearNs774 g) : ℂ := i.elim 1 fun i => complexAnalyticDef_140 M v i u
variable {c : MatrixLinearNs1568 g M} {b b' : ℕ} {F F' : complexAnalyticDef_90 g → MatrixLinearNs774 g → ℂ}
theorem Q.mono (h : Q c b F) (hb : b ≤ b' := by norm_num) : Q c b' F := ⟨h.1, h.2.mono hb⟩
theorem Q.congr (h : Q c b F) (e : ∀ v ∈ ConvexMeasureNs1340 g, ∀ u, F' v u = F v u) : Q c b F' :=
  ⟨fun v core_arithmetic_eq_lem_15176 => by rw [funext (e v core_arithmetic_eq_lem_15176)]; exact h.1 v core_arithmetic_eq_lem_15176, h.2.congr fun v core_arithmetic_eq_lem_15176 => by rw [funext (e v core_arithmetic_eq_lem_15176)]⟩
variable (core_arithmetic_iff_lem_726 : IsConvexLtPred)
include core_arithmetic_iff_lem_726
theorem Q.add (h : Q c b F) (h' : Q c b F') : Q c b fun v u => F v u + F' v u :=
  ⟨fun v core_arithmetic_eq_lem_15176 => combinatorics_graph_eq_lem_3012 core_arithmetic_iff_lem_726 (h.1 v core_arithmetic_eq_lem_15176) (h'.1 v core_arithmetic_eq_lem_15176), (h.2.add h'.2).congr fun v core_arithmetic_eq_lem_15176 => by
    rw [(combinatorics_graph_eq_lem_1808 core_arithmetic_iff_lem_726 M c).add' (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176) (h.1 v core_arithmetic_eq_lem_15176) (h'.1 v core_arithmetic_eq_lem_15176), add_div]⟩
theorem Q.mul (h : Q c b F) (a : MatrixLinearNs996 g M ⊕ (Fin g × Fin g) ⊕ Fin g × Fin g) : Q c (b + 1) fun v u => complexAnalyticDef_138 M a v * F v u :=
  ⟨fun v core_arithmetic_eq_lem_15176 => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _) (h.1 v core_arithmetic_eq_lem_15176), (h.2.mul (CoreArithmeticNs226.polynomialRingsDef_42 a)).congr fun v core_arithmetic_eq_lem_15176 => by
    rw [(combinatorics_graph_eq_lem_1808 core_arithmetic_iff_lem_726 M c).matrix_det_eq_zero_lem_2]; ring⟩
theorem Q.h (h : Q c b F) (i j : Fin g) : Q c (b + 1) fun v u => complexAnalyticDef_2 M v i j * F v u := h.mul core_arithmetic_iff_lem_726 (.inr (.inr (i, j)))
theorem rep (sum_eq_lem_1098 : IsDetNeZeroPred8) (hM : MatrixLinearNs1324 g M) (h : ∀ a, Q c b fun v u => submoduleDef_14 M v a u * F v u) (i : Option (Fin g)) :
    Q c (b + 1) fun v u => mvpolyPolySumDef_62 i u * F v u := by
  rcases i with _ | i
  · exact (h none).mono b.le_succ
  have e : ∀ v ∈ ConvexMeasureNs1340 g, (fun u => mvpolyPolySumDef_62 (some i) u * F v u) = fun u => ∑ a, complexAnalyticDef_78 M v a i * (submoduleDef_14 M v (some a) u * F v u) :=
    fun v core_arithmetic_eq_lem_15176 => funext fun u => by
      have : u ᵥ* (complexAnalyticDef_78 M v)⁻¹ ᵥ* complexAnalyticDef_78 M v = u := by
        rw [vecMul_vecMul, nonsing_inv_mul _ ((sum_eq_lem_1098 g M hM).2.2 v core_arithmetic_eq_lem_15176).2.1.isUnit, vecMul_one]
      simp only [← mul_assoc, ← Finset.sum_mul]
      have k : u i = ∑ a, complexAnalyticDef_140 M v a u * complexAnalyticDef_78 M v a i := (congrFun this i).symm
      have k' : u i = ∑ a, complexAnalyticDef_78 M v a i * complexAnalyticDef_140 M v a u := k.trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
      exact congrArg (· * F v u) k'
  refine ⟨fun v core_arithmetic_eq_lem_15176 => ?_, (CoreArithmeticNs226.core_arithmetic_prop_lem_8 Finset.univ fun a => (h (some a)).2.mul (CoreArithmeticNs226.polynomialRingsDef_42 (.inr (.inl (a, i))))).congr fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · beta_reduce
    rw [e v core_arithmetic_eq_lem_15176]
    exact sum_mem_lem_1500 core_arithmetic_iff_lem_726 _ fun a => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _) ((h _).1 v core_arithmetic_eq_lem_15176)
  · beta_reduce
    rw [e v core_arithmetic_eq_lem_15176, (combinatorics_graph_eq_lem_1808 core_arithmetic_iff_lem_726 M c).core_arithmetic_prop_lem_8 core_arithmetic_iff_lem_726 (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176) _ _ fun a => (h (some a)).1 v core_arithmetic_eq_lem_15176, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by simp only [complexAnalyticDef_138, Sum.elim_inr, Sum.elim_inl]; ring

theorem card_prod_ne_zero_lem (idealSubmoduleDef : IsComplexAnalyticEqPred252) (hM : MatrixLinearNs1324 g M) (i j k l : Option (Fin g)) :
    Q c 91 fun v u => submoduleDef_14 M v i u * submoduleDef_14 M v j u * submoduleDef_14 M v k u * submoduleDef_14 M v l u := by
  have r : ∀ {f : complexAnalyticDef_90 g → ℂ}, CoreArithmeticNs226 (absDef_232 M) 90 f → CoreArithmeticNs226 (complexAnalyticDef_138 M) 90 f := CoreArithmeticNs226.rename .inl fun _ => rfl
  have q0 : Q c 1 fun _ _ => 1 := ⟨fun _ _ => combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726, CoreArithmeticNs226.polynomialRingsDef_42 (φ := complexAnalyticDef_138 M) (.inl (.inl c))⟩
  have witt_subspace_eq_lem_336 : ∀ i, Q c 1 fun v u => complexAnalyticDef_140 M v i u := fun i =>
    ⟨fun v _ => combinatorics_graph_mem_lem_26 core_arithmetic_iff_lem_726 M v i, CoreArithmeticNs226.polynomialRingsDef_42 (φ := complexAnalyticDef_138 M) (.inl (.inr (.inl (c, i))))⟩
  have p2 : ∀ i j, Q c 90 fun v u => complexAnalyticDef_38 M v i j u := fun i j =>
    ⟨fun v _ => core_arithmetic_eq_lem_7850 core_arithmetic_iff_lem_726 v i j, r (idealSubmoduleDef g M hM c i j i i).1⟩
  have core_arithmetic_ne_zero_lem_70 : ∀ i j k, Q c 90 fun v u => complexAnalyticDef_128 M v i j k u := fun i j k =>
    ⟨fun v _ => core_arithmetic_eq_lem_15346 core_arithmetic_iff_lem_726 v i j k, r (idealSubmoduleDef g M hM c i j k i).2.1⟩
  have matrix_linear_le_lem_512 : ∀ i j k l, Q c 90 fun v u => complexAnalyticDef_66 M v i j k l u := fun i j k l =>
    ⟨fun v _ => core_arithmetic_eq_lem_18694 core_arithmetic_iff_lem_726 v i j k l, r (idealSubmoduleDef g M hM c i j k l).2.2⟩
  have core_arithmetic_exists_lem_182 : ∀ i j, Q c 90 fun v u => complexAnalyticDef_140 M v i u * complexAnalyticDef_140 M v j u := fun i j =>
    ((p2 i j).add core_arithmetic_iff_lem_726 (q0.h core_arithmetic_iff_lem_726 i j).mono).congr fun v _ u => by simp only [complexAnalyticDef_38]; ring
  have matrix_linear_ne_zero_lem_334 : ∀ i j k, Q c 90 fun v u => complexAnalyticDef_140 M v i u * complexAnalyticDef_140 M v j u * complexAnalyticDef_140 M v k u := fun i j k =>
    ((core_arithmetic_ne_zero_lem_70 i j k).add core_arithmetic_iff_lem_726 ((((witt_subspace_eq_lem_336 k).h core_arithmetic_iff_lem_726 i j).add core_arithmetic_iff_lem_726 ((witt_subspace_eq_lem_336 j).h core_arithmetic_iff_lem_726 i k)).add core_arithmetic_iff_lem_726 ((witt_subspace_eq_lem_336 i).h core_arithmetic_iff_lem_726 j k)).mono).congr
      fun v _ u => by simp only [complexAnalyticDef_128]; ring
  have s : ∀ i j k l, Q c 91 fun v u => complexAnalyticDef_2 M v i j * complexAnalyticDef_38 M v k l u + complexAnalyticDef_2 M v k l * complexAnalyticDef_38 M v i j u +
      complexAnalyticDef_2 M v i j * (complexAnalyticDef_2 M v k l * 1) := fun i j k l =>
    (((p2 k l).h core_arithmetic_iff_lem_726 i j).add core_arithmetic_iff_lem_726 ((p2 i j).h core_arithmetic_iff_lem_726 k l)).add core_arithmetic_iff_lem_726 ((q0.h core_arithmetic_iff_lem_726 k l).h core_arithmetic_iff_lem_726 i j).mono
  have core_arithmetic_exists_lem_1208 : ∀ i j k l, Q c 91 fun v u => complexAnalyticDef_140 M v i u * complexAnalyticDef_140 M v j u * complexAnalyticDef_140 M v k u * complexAnalyticDef_140 M v l u := fun i j k l =>
    (((((matrix_linear_le_lem_512 i j k l).mono (by norm_num)).add core_arithmetic_iff_lem_726 (s i j k l)).add core_arithmetic_iff_lem_726 (s i k j l)).add core_arithmetic_iff_lem_726 (s i l j k)).congr
      fun v _ u => by simp only [complexAnalyticDef_66, complexAnalyticDef_38]; ring
  rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k <;> rcases l with _ | l <;>
    simp only [submoduleDef_14, Option.elim, mul_one, one_mul]
  exacts [q0.mono, (witt_subspace_eq_lem_336 _).mono, (witt_subspace_eq_lem_336 _).mono, (core_arithmetic_exists_lem_182 _ _).mono, (witt_subspace_eq_lem_336 _).mono, (core_arithmetic_exists_lem_182 _ _).mono, (core_arithmetic_exists_lem_182 _ _).mono, (matrix_linear_ne_zero_lem_334 _ _ _).mono,
    (witt_subspace_eq_lem_336 _).mono, (core_arithmetic_exists_lem_182 _ _).mono, (core_arithmetic_exists_lem_182 _ _).mono, (matrix_linear_ne_zero_lem_334 _ _ _).mono, (core_arithmetic_exists_lem_182 _ _).mono, (matrix_linear_ne_zero_lem_334 _ _ _).mono, (matrix_linear_ne_zero_lem_334 _ _ _).mono, core_arithmetic_exists_lem_1208 _ _ _ _]

theorem core_arithmetic_eq_lem_10912 (sum_eq_lem_1098 : IsDetNeZeroPred8) (idealSubmoduleDef : IsComplexAnalyticEqPred252) : CoreArithmeticNs3114 := by
  intro g M hM c i j k l
  have a1 : ∀ j k l, Q c 92 fun v u => mvpolyPolySumDef_62 i u * (submoduleDef_14 M v j u * submoduleDef_14 M v k u * submoduleDef_14 M v l u) := fun j k l =>
    rep core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM (fun a => (card_prod_ne_zero_lem core_arithmetic_iff_lem_726 idealSubmoduleDef hM a j k l).congr fun _ _ _ => by ring) i
  have a2 : ∀ k l, Q c 93 fun v u => mvpolyPolySumDef_62 j u * (mvpolyPolySumDef_62 i u * submoduleDef_14 M v k u * submoduleDef_14 M v l u) := fun k l =>
    rep core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM (fun a => (a1 a k l).congr fun _ _ _ => by ring) j
  have a3 : ∀ l, Q c 94 fun v u => mvpolyPolySumDef_62 k u * (mvpolyPolySumDef_62 i u * mvpolyPolySumDef_62 j u * submoduleDef_14 M v l u) := fun l =>
    rep core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM (fun a => (a2 a l).congr fun _ _ _ => by ring) k
  have polynomial_rings_le_lem_1128 : Q c 95 fun _ u => mvpolyPolySumDef_62 l u * (mvpolyPolySumDef_62 i u * mvpolyPolySumDef_62 j u * mvpolyPolySumDef_62 k u) :=
    rep core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM (fun a => (a3 a).congr fun _ _ _ => by ring) l
  have polynomial_rings_le_lem_1056 : Q c 95 fun _ u => mvpolyPolySumDef_62 i u * mvpolyPolySumDef_62 j u * mvpolyPolySumDef_62 k u * mvpolyPolySumDef_62 l u := polynomial_rings_le_lem_1128.congr fun _ _ _ => by ring
  exact polynomial_rings_le_lem_1056.2.mono

end ArtinGaloisNs298.C.CoreArithmeticNs3114
