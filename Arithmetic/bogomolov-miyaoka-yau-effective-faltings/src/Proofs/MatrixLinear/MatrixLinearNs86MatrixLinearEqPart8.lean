import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

namespace MatrixLinearNs740

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F)

theorem matrix_linear_eq_lem_5672 (hP : ArtinGaloisStruct334) {a : Derivation ℤ F F} {D D' : Finset (Place k F)} {N N' : ℕ}
    (h : CoreArithmeticNs524 a D (fun P => P.polynomial_rings_exists_lem_18) N) (hD : D ⊆ D') (hN : N ≤ N') (h1 : 1 ≤ N') :
    CoreArithmeticNs524 a D' (fun P => P.polynomial_rings_exists_lem_18) N' := by
  refine ⟨fun P _ => ?_, fun P hP' => h.2 P fun hm => hP' (hD hm)⟩
  by_cases hm : P ∈ D
  · exact ⟨(h.1 P hm).1, P.sum_mem_lem_1812 (by omega) (h.1 P hm).2⟩
  · exact ⟨P.matrix_linear_exists_lem_1188 hP, P.sum_mem_lem_1812 (by omega) (h.2 P hm)⟩

omit [MatrixLinearNs232 k F] in
theorem convex_measure_eq_of_disjoint_lem_26 {d d' : Derivation ℤ k k} {a a' : Derivation ℤ F F} (ha : ConvexMeasureNs256 d a) (ha' : ConvexMeasureNs256 d' a') :
    ConvexMeasureNs256 (d + d') (a + a') := fun c => by
  rw [Derivation.add_apply, Derivation.add_apply, ha c, ha' c, map_add]

omit [MatrixLinearNs232 k F] in
theorem matrix_linear_prop_lem_6 (c : k) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : ConvexMeasureNs256 d a) :
    ConvexMeasureNs256 (c • d) (algebraMap k F c • a) := fun e => by
  rw [Derivation.smul_apply, Derivation.smul_apply, ha e, smul_eq_mul, smul_eq_mul, map_mul]

theorem sum_exists_lem_150 (hP : ArtinGaloisStruct334) (h_step_hyp_52242 : IsMatrixLinearExistsPred52) (h_step_hyp_52528 : IsSumMemPred6) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (ha : ConvexMeasureNs256 d a) : ∃ (D : Finset (Place k F)) (N : ℕ), ∀ D' N', D ⊆ D' → N ≤ N' →
      ∀ q ∈ X.R 2 0, sumDef_80 X a q = ∑ P ∈ D', P.mvpoly_poly_tot_deg_exists_lem P.polynomial_rings_exists_lem_18 (-1) (q / X.D P.polynomial_rings_exists_lem_18 ^ 2 * a P.polynomial_rings_exists_lem_18) := by
  obtain ⟨⟨D, N, h⟩, -⟩ := h_step_hyp_52242 k F X d a ha
  refine ⟨D, N + 1, fun D' N' hD hN q hq => ?_⟩
  exact h_step_hyp_52528 k F X d a D' _ N' ha (matrix_linear_eq_lem_5672 hP h hD (by omega) (by omega)) q hq

theorem matrix_linear_eq_lem_5142 (hL : LinearRecurrenceNs64) (hCf : IsMatrixLinearIffPred34) (h_step_hyp_52242 : IsMatrixLinearExistsPred52) (h_step_hyp_52528 : IsSumMemPred6) {d d' : Derivation ℤ k k}
    {a a' : Derivation ℤ F F} (ha : ConvexMeasureNs256 d a) (ha' : ConvexMeasureNs256 d' a') (q : F) (hq : q ∈ X.R 2 0) :
    sumDef_80 X (a + a') q = sumDef_80 X a q + sumDef_80 X a' q := by
  obtain ⟨D₁, N₁, e₁⟩ := sum_exists_lem_150 X hL.val_fld_3306 h_step_hyp_52242 h_step_hyp_52528 ha
  obtain ⟨D₂, N₂, e₂⟩ := sum_exists_lem_150 X hL.val_fld_3306 h_step_hyp_52242 h_step_hyp_52528 ha'
  obtain ⟨D₃, N₃, e₃⟩ := sum_exists_lem_150 X hL.val_fld_3306 h_step_hyp_52242 h_step_hyp_52528 (convex_measure_eq_of_disjoint_lem_26 ha ha')
  rw [e₁ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    e₂ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    e₃ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Derivation.add_apply, mul_add]
  exact (hCf k F X P _ (P.matrix_linear_exists_lem_1188 hL.val_fld_3306)).1 _ _ _

theorem matrix_linear_eq_lem_11910 (hL : LinearRecurrenceNs64) (hCf : IsMatrixLinearIffPred34) (h_step_hyp_52242 : IsMatrixLinearExistsPred52) (h_step_hyp_52528 : IsSumMemPred6) (c : k) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : ConvexMeasureNs256 d a) (q : F) (hq : q ∈ X.R 2 0) :
    sumDef_80 X (algebraMap k F c • a) q = c * sumDef_80 X a q := by
  obtain ⟨D₁, N₁, e₁⟩ := sum_exists_lem_150 X hL.val_fld_3306 h_step_hyp_52242 h_step_hyp_52528 ha
  obtain ⟨D₂, N₂, e₂⟩ := sum_exists_lem_150 X hL.val_fld_3306 h_step_hyp_52242 h_step_hyp_52528 (matrix_linear_prop_lem_6 c ha)
  rw [e₁ (D₁ ∪ D₂) (N₁ + N₂) Finset.subset_union_left (by omega) q hq,
    e₂ (D₁ ∪ D₂) (N₁ + N₂) Finset.subset_union_right (by omega) q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← (hCf k F X P _ (P.matrix_linear_exists_lem_1188 hL.val_fld_3306)).2.1, Derivation.smul_apply, smul_eq_mul,
    Algebra.smul_def]
  ring_nf

theorem matrix_linear_eq_lem_13086 (hL : LinearRecurrenceNs64) (hCf : IsMatrixLinearIffPred34) (h_step_hyp_52242 : IsMatrixLinearExistsPred52) (h_step_hyp_52528 : IsSumMemPred6) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : ConvexMeasureNs256 d a) (q q' : F) (hq : q ∈ X.R 2 0) (hq' : q' ∈ X.R 2 0) :
    sumDef_80 X a (q + q') = sumDef_80 X a q + sumDef_80 X a q' := by
  obtain ⟨D, N, e⟩ := sum_exists_lem_150 X hL.val_fld_3306 h_step_hyp_52242 h_step_hyp_52528 ha
  rw [e D N le_rfl le_rfl _ (add_mem hq hq'), e D N le_rfl le_rfl q hq, e D N le_rfl le_rfl q' hq',
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [add_div, add_mul]
  exact (hCf k F X P _ (P.matrix_linear_exists_lem_1188 hL.val_fld_3306)).1 _ _ _

theorem matrix_linear_eq_lem_4128 (hL : LinearRecurrenceNs64) (hCf : IsMatrixLinearIffPred34) (h_step_hyp_52242 : IsMatrixLinearExistsPred52) (h_step_hyp_52528 : IsSumMemPred6) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : ConvexMeasureNs256 d a) (c : k) (q : F) (hq : q ∈ X.R 2 0) :
    sumDef_80 X a (c • q) = c * sumDef_80 X a q := by
  obtain ⟨D, N, e⟩ := sum_exists_lem_150 X hL.val_fld_3306 h_step_hyp_52242 h_step_hyp_52528 ha
  rw [e D N le_rfl le_rfl _ (Submodule.smul_mem _ c hq), e D N le_rfl le_rfl q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← (hCf k F X P _ (P.matrix_linear_exists_lem_1188 hL.val_fld_3306)).2.1, Algebra.smul_def, Algebra.smul_def]
  ring_nf

theorem matrix_linear_eq_zero_lem_388 (hL : LinearRecurrenceNs64) (h_step_hyp_39332 : IsMatrixLinearExistsPred214) (f q : F) : sumDef_80 X (mvpoly_poly_val_exists_lem X f) q = 0 := by
  have h : ∀ P : Place k F, X.tensor_liouville_le_lem_2 P (q * mvpoly_poly_val_exists_lem X f P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) = X.tensor_liouville_le_lem_2 P (q * f) := fun P => by
    rw [((h_step_hyp_39332 k F X).2.1 f).2]
    have := Frame.matrix_linear_ne_zero_lem_434 hL.val_fld_270 hL.val_fld_2444 hL.val_fld_2134 X P (P.matrix_linear_exists_lem_1188 hL.val_fld_3306)
    congr 1
    field_simp
  obtain ⟨S, hS, hsum⟩ := hL.val_fld_2920 k F X (q * f)
  unfold sumDef_80
  rw [finsum_congr h, finsum_eq_sum_of_support_subset _ (s := S) fun P hP => ?_]
  · exact hsum
  · by_contra hn
    exact hP (hS P hn)

theorem matrix_linear_eq_lem_1268 (hL : LinearRecurrenceNs64) (hCf : IsMatrixLinearIffPred34) (h_step_hyp_39332 : IsMatrixLinearExistsPred214) (h_step_hyp_52242 : IsMatrixLinearExistsPred52) (h_step_hyp_52528 : IsSumMemPred6)
    {d : Derivation ℤ k k} {a a' : Derivation ℤ F F} (ha : ConvexMeasureNs256 d a) (ha' : ConvexMeasureNs256 d a') (q : F)
    (hq : q ∈ X.R 2 0) : sumDef_80 X a' q = sumDef_80 X a q := by
  rw [((h_step_hyp_39332 k F X).2.2.2 d a ha).1 a' ha', matrix_linear_eq_lem_5142 X hL hCf h_step_hyp_52242 h_step_hyp_52528 ha ((h_step_hyp_39332 k F X).2.1 _).1 q hq,
    matrix_linear_eq_zero_lem_388 X hL h_step_hyp_39332, add_zero]

end MatrixLinearNs740

open MatrixLinearNs740 in
theorem matrix_linear_eq_lem_13906 : IsMatrixLinearEqPred1720 := by
  intro hL hCf h_step_hyp_39332 h_step_hyp_52242 h_step_hyp_52528 k F _ _ _ _ X
  choose A hA using fun d : Derivation ℤ k k => ((h_step_hyp_39332 k F X).1 d 0).exists
  refine ⟨LinearMap.mk₂ k (fun d (q : X.R 2 0) => sumDef_80 X (A d) q) (fun d d' q => ?_) (fun c d q => ?_)
    (fun d q q' => ?_) (fun c d q => ?_), fun d a ha q => ?_⟩
  · rw [← matrix_linear_eq_lem_1268 X hL hCf h_step_hyp_39332 h_step_hyp_52242 h_step_hyp_52528 (hA (d + d')).1 (convex_measure_eq_of_disjoint_lem_26 (hA d).1 (hA d').1) q q.2,
      matrix_linear_eq_lem_5142 X hL hCf h_step_hyp_52242 h_step_hyp_52528 (hA d).1 (hA d').1 q q.2]
  · rw [smul_eq_mul, ← matrix_linear_eq_lem_11910 X hL hCf h_step_hyp_52242 h_step_hyp_52528 c (hA d).1 q q.2]
    exact (matrix_linear_eq_lem_1268 X hL hCf h_step_hyp_39332 h_step_hyp_52242 h_step_hyp_52528 (hA (c • d)).1 (matrix_linear_prop_lem_6 c (hA d).1) q q.2).symm
  · rw [Submodule.coe_add]
    exact matrix_linear_eq_lem_13086 X hL hCf h_step_hyp_52242 h_step_hyp_52528 (hA d).1 q q' q.2 q'.2
  · rw [Submodule.coe_smul, smul_eq_mul]
    exact matrix_linear_eq_lem_4128 X hL hCf h_step_hyp_52242 h_step_hyp_52528 (hA d).1 c q q.2
  · rw [LinearMap.mk₂_apply]
    exact matrix_linear_eq_lem_1268 X hL hCf h_step_hyp_39332 h_step_hyp_52242 h_step_hyp_52528 (hA d).1 ha q q.2

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
