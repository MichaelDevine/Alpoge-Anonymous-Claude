module
public import Proofs.Measure.MeasureZmodPrime76
public import Proofs.Measure.MeasurableMeasureZmodLe2
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Submodule.SubmodulePrimeNnreal4

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1876.MeasureMatrixNs15
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

section Frame
variable {R : Type} [CommRing R]

private def matrixLinearMapFinsuppDef (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.linearCombination R fun l =>
    if h : l < r + 1 then ∑ k, M ⟨l, h⟩ k • Finsupp.single (k : ℕ) (1 : R) else Finsupp.single l 1

private theorem finsupp_sum_eq_of_matrix_lem (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (l : Fin (r + 1)) :
    matrixLinearMapFinsuppDef M (Finsupp.single (l : ℕ) 1) = ∑ k, M l k • Finsupp.single (k : ℕ) (1 : R) := by
  simp only [matrixLinearMapFinsuppDef, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · rfl
  · exact absurd l.isLt h

private theorem finsupp_eq_of_matrix_lem (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) {l : ℕ} (hl : r + 1 ≤ l) :
    matrixLinearMapFinsuppDef M (Finsupp.single l 1) = Finsupp.single l (1 : R) := by
  simp only [matrixLinearMapFinsuppDef, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · exact absurd hl (not_le.2 h)
  · rfl

private theorem eq_of_matrix_lem_104 (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    matrixLinearMapFinsuppDef A ∘ₗ matrixLinearMapFinsuppDef B = matrixLinearMapFinsuppDef (B * A) := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases hl : l < r + 1
  · obtain ⟨l, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    rw [finsupp_sum_eq_of_matrix_lem, finsupp_sum_eq_of_matrix_lem, map_sum]
    simp only [map_smul, finsupp_sum_eq_of_matrix_lem, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  · rw [finsupp_eq_of_matrix_lem _ (not_lt.1 hl), finsupp_eq_of_matrix_lem _ (not_lt.1 hl), finsupp_eq_of_matrix_lem _ (not_lt.1 hl)]

private theorem matrix_linear_map_eq_lem : matrixLinearMapFinsuppDef (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  by_cases hl : l < r + 1
  · obtain ⟨l, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    rw [finsupp_sum_eq_of_matrix_lem]
    simp [Matrix.one_apply]
  · exact finsupp_eq_of_matrix_lem _ (not_lt.1 hl)

end Frame

private def aux_sym_5633 (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det) : aux_sym_2902 p 0 :=
  ⟨LinearEquiv.ofLinearMap (matrixLinearMapFinsuppDef C) (matrixLinearMapFinsuppDef C⁻¹)
      (by rw [eq_of_matrix_lem_104, Matrix.nonsing_inv_mul _ hC, matrix_linear_map_eq_lem])
      (by rw [eq_of_matrix_lem_104, Matrix.mul_nonsing_inv _ hC, matrix_linear_map_eq_lem]),
    Filter.eventually_atTop.2 ⟨r + 1, fun _ hn => finsupp_eq_of_matrix_lem C hn⟩⟩

omit [Fact p.Prime] in
private theorem sum_eq_of_matrix_det_lem_4 (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det)
    (l : Fin (r + 1)) : aux_sym_1256.aux_sym_53 (aux_sym_5633 C hC) l = ∑ k, C l k • (aux_sym_253 (k : ℕ) : aux_sym_7019 p 0) :=
  finsupp_sum_eq_of_matrix_lem C l

omit [Fact p.Prime] in
private theorem sum_of_finset_lem_4 {κ : Type} (s : Finset κ) (f : κ → aux_sym_7019 p 0) (ω : aux_sym_1797) :
    aux_sym_4243 ι (∑ k ∈ s, f k) ω = ∑ k ∈ s, aux_sym_4243 ι (f k) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_4243, aux_sym_198]
  | insert a s ha ih =>
    simp only [aux_sym_4243] at ih ⊢
    simp only [Finset.sum_insert ha, aux_lem_32335, ih]

omit [Fact p.Prime] in
private theorem eq_of_matrix_det_lem_81 (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det)
    (l : Fin (r + 1)) (ω : aux_sym_1797) : aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (aux_sym_5633 C hC) l) ω = (C *ᵥ aux_sym_225 (p := p) ι r ω) l := by
  rw [sum_eq_of_matrix_det_lem_4, sum_of_finset_lem_4]
  simp only [Matrix.mulVec, dotProduct, AuxNs1876.aux_sym_225]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [aux_sym_4243, aux_eq_lem_4425]

omit [Fact p.Prime] in
private theorem eq_of_matrix_det_lem_7 (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det) :
    AuxNs4096.aux_decl_431 (aux_sym_5633 C hC) (fun _ : Fin (r + 1) => 1) = low p 0 (r + 1) := by
  have hln : ∀ a : aux_sym_7019 p 0, aux_decl_292 a 1 = Submodule.span _ {a} := fun a => by simp [aux_decl_292]
  simp only [AuxNs4096.aux_decl_431, hln]
  rw [← Submodule.span_iUnion, Set.iUnion_singleton_eq_range, low, Finsupp.supported_eq_span_single]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    dsimp only
    rw [sum_eq_of_matrix_det_lem_4]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k : ℕ), k.isLt, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    have e : Finsupp.single (i : ℕ) (1 : ZMod (p ^ 1)) = ∑ l, C⁻¹ i l • aux_sym_1256.aux_sym_53 (aux_sym_5633 C hC) l := by
      have h := congrArg (fun f => f (Finsupp.single (i : ℕ) (1 : ZMod (p ^ 1)))) (eq_of_matrix_lem_104 C C⁻¹)
      simp only [LinearMap.comp_apply, Matrix.nonsing_inv_mul _ hC, matrix_linear_map_eq_lem, LinearMap.id_apply] at h
      rw [← h, finsupp_sum_eq_of_matrix_lem, map_sum]
      simp only [map_smul]
      rfl
    dsimp only
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem nnreal_of_matrix_det_lem (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam)
    {C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))} (hC : IsUnit C.det) :
    aux_sym_9833.Cone.aux_decl_413 S 1 (aux_sym_10817 r 1 (aux_sym_9676 U)) (fun ω => C *ᵥ aux_sym_225 (p := p) ι r ω) =
      (r : ℝ≥0) • S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) := by
  have hF : (fun ω => C *ᵥ aux_sym_225 (p := p) ι r ω) =
      fun ω (l : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (aux_sym_5633 C hC) l) ω := by
    funext ω l
    exact (eq_of_matrix_det_lem_81 C hC l ω).symm
  have hU : AuxNs2909 fun ω (l : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (aux_sym_5633 C hC) l) ω :=
    aux_lem_18355 (aux_sym_5633 C hC) (r + 1)
  have hV : aux_sym_10817 r 1 (aux_sym_9676 U) = (r : ℝ≥0) • fun _ : Fin (r + 1) => aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U) := by
    funext i k μ
    simp [aux_sym_10817, nsmul_eq_mul]
  have hst : ∀ _ : Fin (r + 1), aux_sym_9833.AuxNs5949 1 (aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) := fun _ =>
    aux_sym_9833.Cone.AuxNs6610.of_measurable_lem_11 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  rw [hF, hV, aux_sym_9833.Cone.eq_of_nnreal_lem_142 S hst _ hU, ← eq_of_matrix_det_lem_7 C hC, S.aux_eq_lem_9565 h_step_6258.pf (fun _ => le_rfl)]
  congr 1
  simp only [aux_sym_9833.Cone.aux_decl_413, aux_sym_10109.aux_sym_6809]
  refine aux_eq_lem_11186 fun α _ => ?_
  have hc : aux_sym_9833.aux_sym_23 p (aux_sym_9676 U) = aux_sym_9676 U := by simpa using aux_sym_9833.Cone.AuxNs6610.eq_of_nnreal_lem_553 (p := p) hUI 1
  simp [aux_sym_9833.zmodPrimeNnrealDef_6, aux_sym_9833.Cone.auxDef_5939, hc]

end aux_sym_10207.AuxNs829.AuxNs1876.MeasureMatrixNs15
