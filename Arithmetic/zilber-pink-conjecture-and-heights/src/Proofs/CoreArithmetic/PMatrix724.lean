import Proofs.CoreArithmetic.PCoreArithmeticEqPart3

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.P
open MatrixLinearNs2372 Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080)
variable {g M : ℕ}

abbrev matrixDef_724 (p : complexAnalyticDef_106 g) : ArtinGaloisNs1088 g := sym (Pi.single p 1)
def IsSumEqPred54 (p : complexAnalyticDef_106 g) (f : Fin g → Fin g → ℂ) : ℂ := ∑ q : Fin g × Fin g, Real.pi * I * matrixDef_724 p q.1 q.2 * f q.1 q.2
theorem core_arithmetic_eq_lem_8702 {ν : Type} {φ : ν → complexAnalyticDef_90 g → ℂ} {b : ℕ} (p : complexAnalyticDef_106 g) {f : Fin g → Fin g → complexAnalyticDef_90 g → ℂ} (h : ∀ i j, CoreArithmeticNs226 φ b (f i j)) :
    CoreArithmeticNs226 φ b fun v => IsSumEqPred54 p fun i j => f i j v := CoreArithmeticNs226.core_arithmetic_prop_lem_8 _ fun q => (h q.1 q.2).matrix_det_eq_zero_lem_2 _
theorem sum_eq_lem_620 (p : complexAnalyticDef_106 g) (f f' : Fin g → Fin g → ℂ) : IsSumEqPred54 p (fun i j => f i j + f' i j) = IsSumEqPred54 p f + IsSumEqPred54 p f' := by
  simp only [IsSumEqPred54, mul_add, Finset.sum_add_distrib]
theorem sum_eq_lem_502 (p : complexAnalyticDef_106 g) (f : Fin g → Fin g → Fin g → ℂ) (a : Fin g → ℂ) :
    ∑ k, IsSumEqPred54 p (f k) * a k = IsSumEqPred54 p fun i j => ∑ k, f k i j * a k := by
  simp only [IsSumEqPred54, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
theorem core_arithmetic_eq_lem_21834 (p : complexAnalyticDef_106 g) (x y : Fin g → ℂ) :
    IsSumEqPred54 p (fun i j => y i * x j + y j * x i) = 2 * Real.pi * I * (x ⬝ᵥ matrixDef_724 p *ᵥ y) := by
  have h : ∀ x y : Fin g → ℂ, IsSumEqPred54 p (fun i j => y j * x i) = Real.pi * I * (x ⬝ᵥ matrixDef_724 p *ᵥ y) := fun x y => by
    simp only [IsSumEqPred54, Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [sum_eq_lem_620, h]
  simp only [mul_comm (y _)]
  rw [h, dotProduct_mulVec y, ← mulVec_transpose, core_arithmetic_eq_lem_16472, dotProduct_comm]; ring

section
variable (core_arithmetic_iff_lem_726 : IsConvexLtPred) (sum_eq_lem_1098 : IsDetNeZeroPred8) (hM : MatrixLinearNs1324 g M) (p : complexAnalyticDef_106 g) {μ : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ} (f : CombinatoricsGraphNs120 μ) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1340 g)
include core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM f core_arithmetic_eq_lem_15176
theorem core_arithmetic_exists_lem_828 : MatrixLinearNs78 v (matrixDef_688 M p v) (fun u => μ 1 u / MatrixLinearNs2180 M u) (IsSumEqPred54 p fun i j => μ (complexAnalyticDef_38 M v i j) v / MatrixLinearNs2180 M v) := by
  simpa only [Pi.one_apply, mul_one, IsSumEqPred54] using sum_eq_lem_1970 core_arithmetic_iff_lem_726 f core_arithmetic_eq_lem_15176 sum_eq_lem_1098 hM p (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726)
theorem core_arithmetic_eq_lem_3242 : ∃ d : Fin g → ℂ, (∀ j, MatrixLinearNs78 v (matrixDef_688 M p v) (fun u => μ (fun x => x j) u / MatrixLinearNs2180 M u) (d j)) ∧
    ∀ k, (d ᵥ* (complexAnalyticDef_78 M v)⁻¹) k = IsSumEqPred54 p (fun i j => μ (complexAnalyticDef_128 M v i j k) v / MatrixLinearNs2180 M v) +
      ((fun l => μ (complexAnalyticDef_140 M v l) v / MatrixLinearNs2180 M v) ᵥ* (matrixDef_724 p * (2 * Real.pi * I : ℂ) • complexAnalyticDef_2 M v)) k := by
  refine ⟨fun l => IsSumEqPred54 p fun i j => μ (fun u => complexAnalyticDef_38 M v i j u * u l) v / MatrixLinearNs2180 M v,
    fun j => sum_eq_lem_1970 core_arithmetic_iff_lem_726 f core_arithmetic_eq_lem_15176 sum_eq_lem_1098 hM p (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 j), fun k => ?_⟩
  have c := fun z i => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 z) (combinatorics_graph_mem_lem_26 core_arithmetic_iff_lem_726 M v i)
  have e : ∀ i j, ∑ l, μ (fun u => complexAnalyticDef_38 M v i j u * u l) v / MatrixLinearNs2180 M v * (complexAnalyticDef_78 M v)⁻¹ l k = μ (complexAnalyticDef_128 M v i j k) v / MatrixLinearNs2180 M v +
      (complexAnalyticDef_2 M v i k * (μ (complexAnalyticDef_140 M v j) v / MatrixLinearNs2180 M v) + complexAnalyticDef_2 M v j k * (μ (complexAnalyticDef_140 M v i) v / MatrixLinearNs2180 M v)) := fun i j => by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc, ← add_div]
    rw [← norm_le_lem_46 core_arithmetic_iff_lem_726 f core_arithmetic_eq_lem_15176 (core_arithmetic_eq_lem_7850 core_arithmetic_iff_lem_726 v i j), ← f.matrix_det_eq_zero_lem_2, ← f.matrix_det_eq_zero_lem_2, ← f.add' (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176) (c _ _) (c _ _),
      ← f.add' (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176) (core_arithmetic_eq_lem_15346 core_arithmetic_iff_lem_726 v i j k) (combinatorics_graph_eq_lem_3012 core_arithmetic_iff_lem_726 (c _ _) (c _ _))]
    congr 2; funext u; simp only [complexAnalyticDef_38, complexAnalyticDef_128]; ring
  refine (sum_eq_lem_502 p (fun l i j => μ (fun u => complexAnalyticDef_38 M v i j u * u l) v / MatrixLinearNs2180 M v) _).trans ?_
  simp only [e]
  rw [sum_eq_lem_620, core_arithmetic_eq_lem_21834 p _ fun i => complexAnalyticDef_2 M v i k, Matrix.mul_smul, vecMul_smul]
  rfl
end

theorem core_arithmetic_eq_lem_10736 : IsComplexAnalyticEqPred234 := by
  intro core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 sum_eq_lem_1098 idealSubmoduleDef g M hM
  have IsComplexAnalyticEqPred252 := core_arithmetic_eq_lem_2692 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 idealSubmoduleDef hM
  have IsCoreArithmeticMemPred14 := core_arithmetic_eq_lem_15322 core_arithmetic_iff_lem_726 idealSubmoduleDef hM
  have nb : ∀ v ∈ ConvexMeasureNs1340 g, ∀ᶠ u in 𝓝 v, u ∈ ConvexMeasureNs1340 g := fun v core_arithmetic_eq_lem_15176 => (core_arithmetic_iff_lem_726 g).2.2.2.2.1.mem_nhds core_arithmetic_eq_lem_15176
  have ne : ∀ v ∈ ConvexMeasureNs1340 g, ∀ i j c, CoreArithmeticNs1748 M (complexAnalyticDef_42 i + complexAnalyticDef_42 j) c 1 v ≠ 0 := fun v core_arithmetic_eq_lem_15176 => ((sum_eq_lem_1098 g M hM).2.2 v core_arithmetic_eq_lem_15176).1
  have n1 : ∀ v ∈ ConvexMeasureNs1340 g, ∀ i, CoreArithmeticNs1748 M (complexAnalyticDef_42 (some i)) 0 1 v ≠ 0 := fun v core_arithmetic_eq_lem_15176 i => by simpa [complexAnalyticDef_42] using ne v core_arithmetic_eq_lem_15176 (some i) none 0
  have n0 : ∀ v ∈ ConvexMeasureNs1340 g, MatrixLinearNs2180 M v ≠ 0 := fun v core_arithmetic_eq_lem_15176 => core_arithmetic_ne_zero_lem_236 sum_eq_lem_1098 hM core_arithmetic_eq_lem_15176 0
  have matrix_linear_le_lem_1332 : ∀ v ∈ ConvexMeasureNs1340 g, (complexAnalyticDef_78 M v).det ≠ 0 := fun v core_arithmetic_eq_lem_15176 => ((sum_eq_lem_1098 g M hM).2.2 v core_arithmetic_eq_lem_15176).2.1
  let o : MatrixLinearNs1568 g M := fun _ => ⟨0, hM.nat_deg_exists_lem_2⟩
  have core_arithmetic_iff_lem_206 : ∀ i j, CoreArithmeticNs226 (absDef_232 M) 1 fun v => MatrixLinearNs2180 M v / CoreArithmeticNs1748 M (complexAnalyticDef_42 i + complexAnalyticDef_42 j) 0 1 v := fun i j =>
    CoreArithmeticNs226.polynomialRingsDef_42 (φ := absDef_232 M) (.inr (.inr ((i, j), o)))
  have core_arithmetic_le_lem_4728 : ∀ i, CoreArithmeticNs226 (absDef_232 M) 1 fun v => MatrixLinearNs2180 M v / CoreArithmeticNs1748 M (complexAnalyticDef_42 (some i)) 0 1 v := fun i => by simpa [complexAnalyticDef_42] using core_arithmetic_iff_lem_206 (some i) none
  have h_step_hyp_52344 : ∀ {μ}, CombinatoricsGraphNs120 μ → ∀ v ∈ ConvexMeasureNs1340 g, ∀ k, μ (complexAnalyticDef_140 M v k) v / MatrixLinearNs2180 M v =
      ∑ j, μ (fun x => x j) v / MatrixLinearNs2180 M v * (complexAnalyticDef_78 M v)⁻¹ j k := fun f v core_arithmetic_eq_lem_15176 k => by
    have := norm_le_lem_46 (M := M) core_arithmetic_iff_lem_726 f core_arithmetic_eq_lem_15176 (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) k
    simp only [Pi.one_apply, one_mul] at this
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← this]
  let d2 := fun (p : complexAnalyticDef_106 g) (μ : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ) v => IsSumEqPred54 p fun i j => μ (complexAnalyticDef_38 M v i j) v / MatrixLinearNs2180 M v
  let d3 := fun (p : complexAnalyticDef_106 g) (μ : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ) k v => IsSumEqPred54 p fun i j => μ (complexAnalyticDef_128 M v i j k) v / MatrixLinearNs2180 M v
  let ρ : complexAnalyticDef_106 g → complexAnalyticDef_90 g → ArtinGaloisNs1088 g := fun p v => of fun l k => (d3 p (CoreArithmeticNs1748 M (complexAnalyticDef_42 (some l)) 0) k v -
    (1 : ArtinGaloisNs1088 g) l k * d2 p (CoreArithmeticNs1748 M (complexAnalyticDef_42 (some l)) 0) v) * (MatrixLinearNs2180 M v / CoreArithmeticNs1748 M (complexAnalyticDef_42 (some l)) 0 1 v)
  have h_step_hyp_49252 : ∀ p l k, CoreArithmeticNs226 (absDef_232 M) 91 fun v => ρ p v l k := fun p l k =>
    ((core_arithmetic_eq_lem_8702 p fun i j => (IsComplexAnalyticEqPred252 _ _).prop_fld_68 i j k).core_arithmetic_prop_lem_12 ((core_arithmetic_eq_lem_8702 p (IsComplexAnalyticEqPred252 _ _).core_arithmetic_eq_lem_9840).matrix_det_eq_zero_lem_2 _)).mul (core_arithmetic_le_lem_4728 l)
  let h : complexAnalyticDef_90 g → ArtinGaloisNs1088 g := fun v => (2 * Real.pi * I : ℂ) • complexAnalyticDef_2 M v
  have h_le_hyp_2858 : ∀ p, ∀ v ∈ ConvexMeasureNs1340 g, CoreArithmeticNs3762 v (matrixDef_688 M p v) (complexAnalyticDef_78 M) ((ρ p v + matrixDef_724 p * h v) * complexAnalyticDef_78 M v) := fun p v core_arithmetic_eq_lem_15176 => by
    have hB := mul_nonsing_inv _ (matrix_linear_le_lem_1332 v core_arithmetic_eq_lem_15176).isUnit
    choose d hd e using fun l => core_arithmetic_eq_lem_3242 core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM p (IsComplexAnalyticEqPred252 (complexAnalyticDef_42 (some l)) 0).f core_arithmetic_eq_lem_15176
    have k : CoreArithmeticNs3762 v (matrixDef_688 M p v) (complexAnalyticDef_78 M) (of fun l j => (d l j - complexAnalyticDef_78 M v l j * d2 p (CoreArithmeticNs1748 M (complexAnalyticDef_42 (some l)) 0) v) *
        (MatrixLinearNs2180 M v / CoreArithmeticNs1748 M (complexAnalyticDef_42 (some l)) 0 1 v)) := fun l j => by
      have a := n1 v core_arithmetic_eq_lem_15176 l
      have b := n0 v core_arithmetic_eq_lem_15176
      refine (((hd l j).core_arithmetic_eq_lem_300 (core_arithmetic_exists_lem_828 core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM p (IsComplexAnalyticEqPred252 _ _).f core_arithmetic_eq_lem_15176) (div_ne_zero a b)).congr
        ((nb v core_arithmetic_eq_lem_15176).mono fun u hu => div_div_div_cancel_right₀ (n0 u hu) _ _)).eq ?_
      simp only [complexAnalyticDef_78, of_apply, d2]; field_simp
    convert k using 1
    refine Eq.trans (congrArg (· * complexAnalyticDef_78 M v) (Eq.symm ?_)) (nonsing_inv_mul_cancel_right _ _ (matrix_linear_le_lem_1332 v core_arithmetic_eq_lem_15176).isUnit)
    ext l k
    have a := n1 v core_arithmetic_eq_lem_15176 l
    have b := n0 v core_arithmetic_eq_lem_15176
    have q : (fun i => CoreArithmeticNs1748 M (complexAnalyticDef_42 (some l)) 0 (complexAnalyticDef_140 M v i) v / MatrixLinearNs2180 M v) =
        (CoreArithmeticNs1748 M (complexAnalyticDef_42 (some l)) 0 1 v / MatrixLinearNs2180 M v) • Pi.single l 1 := by
      funext i
      rw [h_step_hyp_52344 (IsComplexAnalyticEqPred252 _ _).f v core_arithmetic_eq_lem_15176, Pi.smul_apply, Pi.single_apply, smul_eq_mul, if_congr eq_comm rfl rfl, ← Matrix.one_apply,
        ← hB, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [complexAnalyticDef_78, of_apply]; field_simp
    have e' := e l k
    rw [q, smul_vecMul, single_one_vecMul, Pi.smul_apply, smul_eq_mul] at e'
    have : (of (fun l j => (d l j - complexAnalyticDef_78 M v l j * d2 p (CoreArithmeticNs1748 M (complexAnalyticDef_42 (some l)) 0) v) * (MatrixLinearNs2180 M v / CoreArithmeticNs1748 M (complexAnalyticDef_42 (some l)) 0 1 v)) *
        (complexAnalyticDef_78 M v)⁻¹) l k = ((d l ᵥ* (complexAnalyticDef_78 M v)⁻¹) k - (complexAnalyticDef_78 M v * (complexAnalyticDef_78 M v)⁻¹) l k * d2 p (CoreArithmeticNs1748 M (complexAnalyticDef_42 (some l)) 0) v) *
          (MatrixLinearNs2180 M v / CoreArithmeticNs1748 M (complexAnalyticDef_42 (some l)) 0 1 v) := by
      simp only [Matrix.mul_apply, of_apply, vecMul, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hB, e']
    simp only [Matrix.add_apply, ρ, of_apply, d3, h, Matrix.row]; field_simp; ring
  have dA : ∀ p, ∀ v ∈ ConvexMeasureNs1340 g, CoreArithmeticNs3762 v (matrixDef_688 M p v) (fun u => (complexAnalyticDef_78 M u)⁻¹) (-((complexAnalyticDef_78 M v)⁻¹ * (ρ p v + matrixDef_724 p * h v))) := fun p v core_arithmetic_eq_lem_15176 => by
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ (matrix_linear_le_lem_1332 v core_arithmetic_eq_lem_15176).isUnit, Matrix.mul_one] using (h_le_hyp_2858 p v core_arithmetic_eq_lem_15176).core_arithmetic_eq_lem_90 (matrix_linear_le_lem_1332 v core_arithmetic_eq_lem_15176)
  have h_diff_hyp_18 : ∀ p a, ∃ D, CoreArithmeticNs226 (absDef_232 M) 200 D ∧ ∀ v ∈ ConvexMeasureNs1340 g, MatrixLinearNs78 v (matrixDef_688 M p v) (absDef_232 M a) (D v) := by
    rintro p (c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩)
    · exact ⟨_, (core_arithmetic_eq_lem_8702 p (IsCoreArithmeticMemPred14 c).core_arithmetic_eq_lem_9840).mono, fun v core_arithmetic_eq_lem_15176 => core_arithmetic_exists_lem_828 core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM p (IsCoreArithmeticMemPred14 c).f core_arithmetic_eq_lem_15176⟩
    · refine ⟨_, ((core_arithmetic_eq_lem_8702 p fun i j => (IsCoreArithmeticMemPred14 c).prop_fld_68 i j k).mono.core_arithmetic_prop_lem_12 (CoreArithmeticNs226.core_arithmetic_prop_lem_8 Finset.univ fun l => ((IsCoreArithmeticMemPred14 c).mvpolyPolyDef_950 l).mul (h_step_hyp_49252 p l k))).mono,
        fun v core_arithmetic_eq_lem_15176 => ?_⟩
      obtain ⟨d, hd, e⟩ := core_arithmetic_eq_lem_3242 core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM p (IsCoreArithmeticMemPred14 c).f core_arithmetic_eq_lem_15176
      refine ((MatrixLinearNs78.core_arithmetic_prop_lem_8 Finset.univ fun j => (hd j).mul (dA p v core_arithmetic_eq_lem_15176 j k)).congr
        ((nb v core_arithmetic_eq_lem_15176).mono fun u hu => (h_step_hyp_52344 (IsCoreArithmeticMemPred14 c).f u hu k).symm)).eq ?_
      have q : (fun l => sumDef_210 M c (complexAnalyticDef_140 M v l) v / MatrixLinearNs2180 M v) = (fun j => sumDef_210 M c (fun x => x j) v / MatrixLinearNs2180 M v) ᵥ* (complexAnalyticDef_78 M v)⁻¹ :=
        funext (h_step_hyp_52344 (IsCoreArithmeticMemPred14 c).f v core_arithmetic_eq_lem_15176)
      rw [Finset.sum_add_distrib]
      change (d ᵥ* _) k + ((fun j => sumDef_210 M c (fun x => x j) v / MatrixLinearNs2180 M v) ᵥ* _) k =
        _ - ((fun l => sumDef_210 M c (complexAnalyticDef_140 M v l) v / MatrixLinearNs2180 M v) ᵥ* ρ p v) k
      rw [vecMul_neg, ← vecMul_vecMul, ← q, vecMul_add, e]
      simp only [Pi.neg_apply, Pi.add_apply, h]; ring
    · let a : MatrixLinearNs996 g M := .inr (.inr ((i, j), c))
      refine ⟨_, (((core_arithmetic_eq_lem_8702 p (IsComplexAnalyticEqPred252 (complexAnalyticDef_42 i + complexAnalyticDef_42 j) fun i => c i).core_arithmetic_eq_lem_9840).mul ((CoreArithmeticNs226.polynomialRingsDef_42 a).mul (CoreArithmeticNs226.polynomialRingsDef_42 a))).mvpoly_poly_eq_lem_14).mono, fun v core_arithmetic_eq_lem_15176 => ?_⟩
      have a1 := ne v core_arithmetic_eq_lem_15176 i j fun i => c i
      have b := n0 v core_arithmetic_eq_lem_15176
      refine (((MatrixLinearNs78.const 1).core_arithmetic_eq_lem_300 (core_arithmetic_exists_lem_828 core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM p (IsComplexAnalyticEqPred252 _ _).f core_arithmetic_eq_lem_15176) (div_ne_zero a1 b)).congr
        (Eventually.of_forall fun u => one_div_div _ _)).eq ?_
      simp only [a, absDef_232]; field_simp; ring
  refine ⟨fun a v core_arithmetic_eq_lem_15176 => ?_, fun p => ⟨fun a => ?_, fun k => ?_, ?_⟩⟩
  · rcases a with c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩
    · exact ((IsCoreArithmeticMemPred14 c).f.matrix_linear_eq_lem_6810 _ (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) v (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176)).fun_div ((IsComplexAnalyticEqPred252 0 0).f.matrix_linear_eq_lem_6810 _ (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) v (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176)) (n0 v core_arithmetic_eq_lem_15176)
    · obtain ⟨D, -, hD⟩ := h_diff_hyp_18 ⟨(k, k), le_rfl⟩ (.inr (.inl (c, k)))
      exact (hD v core_arithmetic_eq_lem_15176).1
    · exact ((IsComplexAnalyticEqPred252 0 0).f.matrix_linear_eq_lem_6810 _ (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) v (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176)).fun_div ((IsComplexAnalyticEqPred252 _ _).f.matrix_linear_eq_lem_6810 _ (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) v (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176))
        (ne v core_arithmetic_eq_lem_15176 i j _)
  · obtain ⟨D, h1, h2⟩ := h_diff_hyp_18 p a
    exact h1.congr fun v core_arithmetic_eq_lem_15176 => (h2 v core_arithmetic_eq_lem_15176).2
  · refine (((((core_arithmetic_eq_lem_8702 p (IsComplexAnalyticEqPred252 (complexAnalyticDef_42 (some k.1.1) + complexAnalyticDef_42 (some k.1.2)) 0).core_arithmetic_eq_lem_9840).mul (core_arithmetic_iff_lem_206 (some k.1.1) (some k.1.2))).core_arithmetic_prop_lem_12
      ((core_arithmetic_eq_lem_8702 p (IsComplexAnalyticEqPred252 (complexAnalyticDef_42 (some k.1.1)) 0).core_arithmetic_eq_lem_9840).mul (core_arithmetic_le_lem_4728 k.1.1))).core_arithmetic_prop_lem_12
      ((core_arithmetic_eq_lem_8702 p (IsComplexAnalyticEqPred252 (complexAnalyticDef_42 (some k.1.2)) 0).core_arithmetic_eq_lem_9840).mul (core_arithmetic_le_lem_4728 k.1.2))).matrix_det_eq_zero_lem_2 (2 * Real.pi * I)⁻¹).mono.congr fun v core_arithmetic_eq_lem_15176 => ?_
    have matrix_linear_eq_lem_6810 := fun q => ((sum_eq_lem_1098 g M hM).1 q v core_arithmetic_eq_lem_15176).1
    have s : MatrixLinearNs78 v (matrixDef_688 M p v) (fun u => u k + IsSuppAbsLePred M u k) (matrixDerivDef_4 M v p k) := (MatrixLinearNs78.add
      ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : complexAnalyticDef_106 g => ℂ) k).analyticAt v, rfl⟩ ⟨matrix_linear_eq_lem_6810 k, rfl⟩).eq (by
        rw [ContinuousLinearMap.fderiv, matrixDerivDef_4, of_apply, Pi.add_apply,
          fderiv_pi (φ := fun q u => IsSuppAbsLePred M u q) fun q => (matrix_linear_eq_lem_6810 q).differentiableAt]
        rfl)
    have x := ((MatrixLinearNs78.const (2 * Real.pi * I)).mul s).comp analyticAt_cexp (hasDerivAt_exp _)
    have H := fun k => core_arithmetic_exists_lem_828 core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM p (IsComplexAnalyticEqPred252 k 0).f core_arithmetic_eq_lem_15176
    have a1 := n1 v core_arithmetic_eq_lem_15176 k.1.1
    have a2 := n1 v core_arithmetic_eq_lem_15176 k.1.2
    have a3 := ne v core_arithmetic_eq_lem_15176 (some k.1.1) (some k.1.2) 0
    have b := n0 v core_arithmetic_eq_lem_15176
    have y := ((H (complexAnalyticDef_42 (some k.1.1) + complexAnalyticDef_42 (some k.1.2))).core_arithmetic_eq_lem_300 ((H _).mul (H _))
      (mul_ne_zero (div_ne_zero a1 b) (div_ne_zero a2 b))).congr (h := fun u => ex (u k + IsSuppAbsLePred M u k))
      ((nb v core_arithmetic_eq_lem_15176).mono fun u hu => by
        have := n0 u hu; have := n1 u hu k.1.1; have := n1 u hu k.1.2
        simp only [((sum_eq_lem_1098 g M hM).2.2 u hu).2.2.2 k]; field_simp)
    have z := x.2.symm.trans y.2
    have w : exp (2 * Real.pi * I * (v k + IsSuppAbsLePred M v k)) = _ := ((sum_eq_lem_1098 g M hM).2.2 v core_arithmetic_eq_lem_15176).2.2.2 k
    rw [w, zero_mul, zero_add] at z
    have t := two_pi_I_ne_zero
    generalize 2 * (Real.pi : ℂ) * I = κ at t z ⊢
    field_simp at z ⊢
    linear_combination z
  · let β : complexAnalyticDef_90 g → ArtinGaloisNs1088 g := fun v => of fun k l => 2 * Real.pi * I * IsSumEqPred54 p fun i j => CoreArithmeticNs1748 M 0 0 (complexAnalyticDef_66 M v i j k l) v / MatrixLinearNs2180 M v
    refine ⟨fun v => fromBlocks (-ρ p v) (matrixDef_724 p) (β v) (ρ p v)ᵀ, ?_, fun v core_arithmetic_eq_lem_15176 i j => ?_⟩
    · rintro (i | i) (j | j)
      exacts [(h_step_hyp_49252 p i j).mvpoly_poly_eq_lem_14.mono, CoreArithmeticNs226.const _, ((core_arithmetic_eq_lem_8702 p fun a b => (IsComplexAnalyticEqPred252 0 0).prop_fld_1064 a b i j).matrix_det_eq_zero_lem_2 _).mono, (h_step_hyp_49252 p j i).mono]
    have h1 := nonsing_inv_mul _ (matrix_linear_le_lem_1332 v core_arithmetic_eq_lem_15176).isUnit
    have h2 := mul_nonsing_inv _ (matrix_linear_le_lem_1332 v core_arithmetic_eq_lem_15176).isUnit
    have h3 : (complexAnalyticDef_78 M v)⁻¹ᵀ * (complexAnalyticDef_78 M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have h4 : (complexAnalyticDef_78 M v)ᵀ * (complexAnalyticDef_78 M v)⁻¹ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    have un : ∀ X : ArtinGaloisNs1088 g, (complexAnalyticDef_78 M v)ᵀ * ((complexAnalyticDef_78 M v)⁻¹ᵀ * X * (complexAnalyticDef_78 M v)⁻¹) * complexAnalyticDef_78 M v = X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
    have coreArithmeticDef_776 : (2 * Real.pi * I : ℂ) • complexAnalyticDef_6 M v = (complexAnalyticDef_78 M v)ᵀ * h v * complexAnalyticDef_78 M v := by
      simp only [h, complexAnalyticDef_2, Matrix.mul_smul, Matrix.smul_mul, un]
    have hT : (h v)ᵀ = h v := by ext i j; simp only [h, transpose_apply, Matrix.smul_apply, combinatorics_graph_eq_lem_4488 M v i j]
    have diff_on_diff_fld : CoreArithmeticNs3762 v (matrixDef_688 M p v) sym ((complexAnalyticDef_78 M v)⁻¹ * matrixDef_724 p * (complexAnalyticDef_78 M v)⁻¹ᵀ) := fun i j => ⟨cont_lt_lem_4 i j v, by
      rw [← matrix_eq_lem_2478 (X := _ * _ * _) (by simp [transpose_mul, core_arithmetic_eq_lem_16472, Matrix.mul_assoc])]
      change _ = sym (matrixDef_688 M p v) i j
      generalize matrixDef_688 M p v = Δ
      simp only [sym, of_apply]
      split_ifs <;> exact DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : complexAnalyticDef_106 g => ℂ) _).fderiv Δ⟩
    have h_diff_on_diff_hyp_44 : CoreArithmeticNs3762 v (matrixDef_688 M p v) (fun u => (2 * Real.pi * I : ℂ) • complexAnalyticDef_6 M u) ((complexAnalyticDef_78 M v)ᵀ * (β v + h v * matrixDef_724 p * h v) * complexAnalyticDef_78 M v) := by
      have f := (IsComplexAnalyticEqPred252 0 0).f
      have hH := combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176
      let D : ArtinGaloisNs1088 g := of fun k l => IsSumEqPred54 p fun i j => CoreArithmeticNs1748 M 0 0 (fun u => complexAnalyticDef_38 M v i j u * (u k * u l)) v / MatrixLinearNs2180 M v
      have e : (2 * Real.pi * I : ℂ) • ((complexAnalyticDef_78 M v)⁻¹ᵀ * D * (complexAnalyticDef_78 M v)⁻¹) = β v + h v * matrixDef_724 p * h v := by
        ext k l
        have c := fun z i j => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 z) (core_arithmetic_eq_lem_7850 (M := M) core_arithmetic_iff_lem_726 v i j)
        have e1 : ∀ i j, ∑ b, (∑ a, CoreArithmeticNs1748 M 0 0 (fun u => complexAnalyticDef_38 M v i j u * (u a * u b)) v / MatrixLinearNs2180 M v * (complexAnalyticDef_78 M v)⁻¹ a k) *
            (complexAnalyticDef_78 M v)⁻¹ b l = CoreArithmeticNs1748 M 0 0 (complexAnalyticDef_66 M v i j k l) v / MatrixLinearNs2180 M v + (complexAnalyticDef_2 M v i l * complexAnalyticDef_2 M v k j + complexAnalyticDef_2 M v j l * complexAnalyticDef_2 M v k i) := by
          intro i j
          have b := n0 v core_arithmetic_eq_lem_15176
          have r : ∀ b, ∑ a, CoreArithmeticNs1748 M 0 0 (fun u => complexAnalyticDef_38 M v i j u * (u a * u b)) v * (complexAnalyticDef_78 M v)⁻¹ a k =
              CoreArithmeticNs1748 M 0 0 (fun u => complexAnalyticDef_38 M v i j u * complexAnalyticDef_140 M v k u * u b) v := fun b => by
            have := norm_le_lem_46 (M := M) core_arithmetic_iff_lem_726 f core_arithmetic_eq_lem_15176 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (core_arithmetic_eq_lem_7850 (M := M) core_arithmetic_iff_lem_726 v i j) (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 b)) k
            refine (Finset.sum_congr rfl fun a _ => ?_).trans (this.symm.trans ?_)
            · congr 2; funext u; ring
            · congr 1; funext u; ring
          simp only [div_mul_eq_mul_div, ← Finset.sum_div, r]
          rw [← norm_le_lem_46 core_arithmetic_iff_lem_726 f core_arithmetic_eq_lem_15176 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (core_arithmetic_eq_lem_7850 core_arithmetic_iff_lem_726 v i j) (combinatorics_graph_mem_lem_26 core_arithmetic_iff_lem_726 M v k)), div_add' _ _ _ b]
          have s := f.core_arithmetic_prop_lem_8 core_arithmetic_iff_lem_726 hH Finset.univ ![1, complexAnalyticDef_2 M v i k, complexAnalyticDef_2 M v i l, complexAnalyticDef_2 M v j k, complexAnalyticDef_2 M v j l, complexAnalyticDef_2 M v k l,
            complexAnalyticDef_2 M v i l * complexAnalyticDef_2 M v k j + complexAnalyticDef_2 M v j l * complexAnalyticDef_2 M v k i]
            (F := ![complexAnalyticDef_66 M v i j k l, complexAnalyticDef_38 M v j l, complexAnalyticDef_38 M v j k, complexAnalyticDef_38 M v i l, complexAnalyticDef_38 M v i k, complexAnalyticDef_38 M v i j, 1]) fun r => by
              fin_cases r
              exacts [core_arithmetic_eq_lem_18694 core_arithmetic_iff_lem_726 v _ _ _ _, core_arithmetic_eq_lem_7850 core_arithmetic_iff_lem_726 v _ _, core_arithmetic_eq_lem_7850 core_arithmetic_iff_lem_726 v _ _, core_arithmetic_eq_lem_7850 core_arithmetic_iff_lem_726 v _ _, core_arithmetic_eq_lem_7850 core_arithmetic_iff_lem_726 v _ _, core_arithmetic_eq_lem_7850 core_arithmetic_iff_lem_726 v _ _,
                combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, core_arithmetic_eq_zero_lem_1060 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176 sum_eq_lem_1098 hM, mul_zero,
            zero_add, add_zero, one_mul] at s
          rw [MatrixLinearNs2180, ← s]; congr 2; funext u
          simp only [complexAnalyticDef_66, complexAnalyticDef_38, Pi.one_apply, combinatorics_graph_eq_lem_4488 M v j k, combinatorics_graph_eq_lem_4488 M v i k]; ring
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := _ * D), Matrix.mul_apply (N := D), transpose_apply, D,
          of_apply, mul_comm ((complexAnalyticDef_78 M v)⁻¹ _ k), sum_eq_lem_502, e1]
        rw [sum_eq_lem_620, core_arithmetic_eq_lem_21834 p (fun j => complexAnalyticDef_2 M v k j) fun i => complexAnalyticDef_2 M v i l, mul_add, Matrix.mul_assoc]
        simp only [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rfl
      rw [← e, Matrix.mul_smul, Matrix.smul_mul, un]
      exact fun k l => ((MatrixLinearNs78.const _).mul (sum_eq_lem_1970 core_arithmetic_iff_lem_726 f core_arithmetic_eq_lem_15176 sum_eq_lem_1098 hM p (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 k) (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 l)))).eq (by
        rw [zero_mul, zero_add]; rfl)
    have deriv_coeff_nat_deg_le_lem_2 : CoreArithmeticNs3762 v (matrixDef_688 M p v) (fun u => (complexAnalyticDef_78 M u)ᵀ) ((complexAnalyticDef_78 M v)ᵀ * ((ρ p v)ᵀ + h v * matrixDef_724 p)) := fun i j =>
      (h_le_hyp_2858 p v core_arithmetic_eq_lem_15176 j i).eq (by
        rw [← transpose_apply (_ * _), transpose_mul, transpose_add, transpose_mul, hT, core_arithmetic_eq_lem_16472])
    have := ((((CoreArithmeticNs3762.const 1).disjointDef diff_on_diff_fld (CoreArithmeticNs3762.const 0) (CoreArithmeticNs3762.const 1)).mul ((CoreArithmeticNs3762.const 1).disjointDef (CoreArithmeticNs3762.const 0) h_diff_on_diff_hyp_44 (CoreArithmeticNs3762.const 1))).mul
      ((dA p v core_arithmetic_eq_lem_15176).disjointDef (CoreArithmeticNs3762.const 0) (CoreArithmeticNs3762.const 0) deriv_coeff_nat_deg_le_lem_2) i j).2
    rw [coreArithmeticDef_776, core_arithmetic_eq_lem_8168 h1 h2 h3, ← coreArithmeticDef_776] at this
    exact this

end CoreArithmeticNs1418.P
