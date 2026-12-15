module

public import Proofs.ConvexMeasure.MatrixLinearNs370SplitSumExists22
public import Proofs.ConvexMeasure.MatrixLinearNs370CoeffSum16

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs298
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}

theorem core_arithmetic_lt_lem_136 (l : OnePoint k) (x y : k[X]) : convexMeasureDef_430 (l.map φ) (x.map φ) (y.map φ) = (convexMeasureDef_430 l x y).map φ := by
  cases l <;> simp [convexMeasureDef_430]

theorem core_arithmetic_eq_lem_4582 (b : OnePoint k) (D : ℕ) (q : k[X]) : valPrimeSpectrumDef_6 (b.map φ) D (q.map φ) = valPrimeSpectrumDef_6 b D q := by
  cases b
  · simp [valPrimeSpectrumDef_6]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem core_arithmetic_eq_lem_11586 {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]} (h : IsNatDegEqZeroPred n N b l D x y) :
    IsNatDegEqZeroPred n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨natDegree_map_le.trans h.1, natDegree_map_le.trans h.2.1, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  simpa only [core_arithmetic_lt_lem_136, core_arithmetic_eq_lem_4582, Polynomial.map_eq_zero] using h.2.2 v core_arithmetic_eq_lem_15176

theorem core_arithmetic_eq_lem_11172 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    prodZmodDef_2 n N (fun v => (b v).map φ) = (prodZmodDef_2 n N b).map φ := by
  rw [prodZmodDef_2, prodZmodDef_2, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases b v <;> simp

theorem core_arithmetic_le_of_coprime_lem_6 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsCoprimeLePred18 (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    sumDef_72 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ convexMeasureDef_200 (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, s, s', hd⟩ := sum_exists_lem_22 n N id id (Set.injOn_id _)
  have up : sumDef_72 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ 2 * G := by
    have abelian_heights_eq_lem_3072 := convex_measure_ne_of_coprime_sum_lem (Option.map_injective φ.injective).injOn hG (core_arithmetic_eq_lem_11586 φ s) (core_arithmetic_eq_lem_11586 φ s')
      ((by simp [← hd] : _ = (prodZmodDef_2 n N id).map φ).trans (core_arithmetic_eq_lem_11172 φ n N id).symm) h'
    by_cases coreArithmeticDef_1500 : f' * y.map φ = g' * x.map φ
    · exact (abelian_heights_eq_lem_3072.1 coreArithmeticDef_1500).le
    · exact (abelian_heights_eq_lem_3072.2 coreArithmeticDef_1500).trans (by omega)
  obtain ⟨f₀, g₀, matrix_linear_mem_of_val_lem_10, nonneg⟩ := convex_measure_exists_lem_402 (fun v => 2 * n v) (fun v => even_two_mul _) N
  have := h.2 f₀ g₀ matrix_linear_mem_of_val_lem_10.1
  have abelian_heights_eq_lem_3072 := convex_measure_ne_of_coprime_sum_lem (Set.injOn_id _) hG s s' hd h.1
  rw [← convexMeasureDef_200] at abelian_heights_eq_lem_3072
  by_cases coreArithmeticDef_1500 : f * y = g * x
  · exact up.trans (abelian_heights_eq_lem_3072.1 coreArithmeticDef_1500).ge
  · have := abelian_heights_eq_lem_3072.2 coreArithmeticDef_1500
    omega

theorem core_arithmetic_eq_lem_8078 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    sumDef_72 (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = sumDef_72 a N b l f g := by
  rw [sumDef_72, sumDef_72, ← Finset.sum_coe_sort N, ← N.equivFin.symm.sum_comp]

variable [DecidableEq k']
theorem core_arithmetic_exists_lem_350 [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ := (Set.finite_range φ).exists_notMem
  let γ : GL (Fin 2) k' := GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp [det_fin_two])
  have infty : γ • (OnePoint.infty : OnePoint k') = c := by simp [γ, OnePoint.smul_infty_eq_ite]
  have fin : ∀ v : OnePoint k, ∃ b : k', γ • (b : OnePoint k') = v.map φ := fun v => by
    refine (OnePoint.ne_infty_iff_exists (x := γ⁻¹ • v.map φ)).1 (fun h => ?_) |>.imp fun b hb => ?_
    · rw [inv_smul_eq_iff, infty] at h
      cases v
      · simp at h
      · exact hc ⟨_, by simpa using h⟩
    · rw [hb, smul_inv_smul]
  choose b hb using fin
  exact ⟨γ, b, hb⟩

theorem tensor_liouville_prop_lem_14 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsCoprimeLePred18 (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      sumDef_72 (fun v => 2 * n v) N b (fun v => v.map φ) F G = convexMeasureDef_200 (fun v => 2 * n v) N f g ∧
      (∀ s, coeffDef_78 F G (b s) = (coeffDef_78 f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        sumDef_72 (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤ convexMeasureDef_200 (fun v => 2 * n v) N f g := by
  obtain ⟨co, abelian_heights_eq_lem_3072, val⟩ := coprime_eq_lem_6 γ (fun v => 2 * n v) N b (fun v => v.map φ) ((isCoprime_map φ).2 h.1)
  obtain ⟨h_step_hyp_16898, val'⟩ := convex_measure_eq_lem_3360 φ (fun v => 2 * n v) N id id f g
  refine ⟨_, _, co, ?_, fun s => by rw [val, hb, val'], fun F' G' h' => ?_⟩
  · simp only [abelian_heights_eq_lem_3072, hb]
    exact h_step_hyp_16898
  · obtain ⟨artin_galois_eq_zero_lem_818, back, -⟩ := coprime_eq_lem_6 γ⁻¹ (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) h'
    have move : (fun v : OnePoint k => γ⁻¹ • v.map φ) = b := funext fun v => by rw [← hb, inv_smul_smul]
    rw [← move, ← back]
    exact core_arithmetic_le_of_coprime_lem_6 φ h artin_galois_eq_zero_lem_818

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs298
