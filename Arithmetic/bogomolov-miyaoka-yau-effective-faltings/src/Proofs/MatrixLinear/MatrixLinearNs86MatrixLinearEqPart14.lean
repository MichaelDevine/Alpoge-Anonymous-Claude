import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

namespace MatrixLinearNs1242

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem matrix_linear_eq_lem_13664 (X : Frame k F) (n : ℤ) (z : F) (P : Place k F) (i : ℤ)
    (h1 : ∀ i f g, P.mvpoly_poly_tot_deg_exists_lem z i (f + g) = P.mvpoly_poly_tot_deg_exists_lem z i f + P.mvpoly_poly_tot_deg_exists_lem z i g)
    (h2 : ∀ i (c : k) f, P.mvpoly_poly_tot_deg_exists_lem z i (c • f) = c * P.mvpoly_poly_tot_deg_exists_lem z i f) :
    ∃ φ : F →ₗ[k] k, ∀ q, φ q = coeff_eq_lem_6 X n z P i q :=
  ⟨{ toFun := coeff_eq_lem_6 X n z P i
     map_add' := fun f g => by simp only [coeff_eq_lem_6, add_div, h1]
     map_smul' := fun c f => by simp only [coeff_eq_lem_6, smul_div_assoc, h2, RingHom.id_apply, smul_eq_mul] },
    fun _ => rfl⟩

variable [MatrixLinearNs232 k F]

theorem combinatorics_graph_prop_lem_968 (hC : LinearRecurrenceNs64) (P : Place k F) {m : ℤ} (c : k) {f : F} (hf : P.suppSumProdDef m f) :
    P.suppSumProdDef m (c • f) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact P.matrix_linear_le_lem_2294 m
  · rw [Algebra.smul_def]
    rcases hf with hf | hf
    · exact Or.inl (by simp [hf])
    · exact Or.inr (by rw [P.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 hc]; exact hf)

theorem matrix_linear_prop_lem_578 (hC : LinearRecurrenceNs64) (X : Frame k F) (n : ℤ) {x P : Place k F} (hxP : x ≠ P) (m : ℤ)
    {f : F} (hf : f ∈ X.R n (Finsupp.single x m)) : P.suppSumProdDef (-(n * X.K P)) f := by
  rw [Frame.R, hC.val_fld_2362 k F] at hf
  simpa [Finsupp.single_apply, hxP] using hf P

theorem matrix_linear_exists_lem_840 (hC : LinearRecurrenceNs64) (h_eq_hyp_8192 : IsMatrixLinearIffPred34) (X : Frame k F) {n : ℤ} (hg : 2 ≤ genus k F)
    (hn : 2 ≤ n) (P : Place k F) (z : F) (hz : P.nat_deg_exists_lem z = 1) : ∃ e, MatrixLinearDefsNs X n P z e := by
  obtain ⟨h1, -, h3, h4, h5, -, -, -, h_eq_hyp_32, -⟩ := h_eq_hyp_8192 k F X P z hz
  have hDz : X.D z ≠ 0 := X.matrix_linear_ne_zero_lem_434 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 P hz
  have IsSumExistsPred28 := fun (i : ℤ) (f : F) => (h_eq_hyp_32 n i f).trans (h5 i _)
  have witt_subspace_eq_zero_lem_174 : X.R 1 (-(n • X.K)) = ⊥ := by
    show matrixDef_200 k _ = ⊥
    refine hC.val_fld_1184 k F _ ?_
    have hg' : (2 : ℤ) ≤ genus k F := by exact_mod_cast hg
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_eq_lem_5160, SchemesCurvesNs8.matrix_linear_le_lem_708, SchemesCurvesNs8.matrix_linear_le_lem_708, hC.val_fld_2456 k F X]
    nlinarith
  suffices h : ∀ j : ℕ, ∃ f : F, f ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧
      ∀ i, coeff_eq_lem_6 X n z P (matrix_linear_eq_lem_8260 i) f = if i = j then 1 else 0 by
    choose e he using h
    exact ⟨e, he⟩
  intro j
  obtain ⟨f, hf1, hf2⟩ := (hC.core_arithmetic_eq_lem_1738 k F X (n • X.K) {P} fun _ => z ^ matrix_linear_eq_lem_8260 j * X.D z ^ n).mpr (by
    intro q hq
    rw [witt_subspace_eq_zero_lem_174, Submodule.mem_bot] at hq
    rw [hq, Finset.sum_singleton, mul_zero]
    have h0 := (hC.val_fld_5768 k F X P 0 0 0).1
    rw [add_zero] at h0
    linear_combination -h0)
  have hd := hf1 P (Finset.mem_singleton_self P)
  rw [Finsupp.smul_apply, smul_eq_mul, show -(n * X.K P) = 0 - n * X.K P by ring, IsSumExistsPred28] at hd
  have hsplit : f / X.D z ^ n = (f - z ^ matrix_linear_eq_lem_8260 j * X.D z ^ n) / X.D z ^ n + z ^ matrix_linear_eq_lem_8260 j * algebraMap k F 1 := by
    rw [map_one, mul_one, sub_div, mul_div_assoc, div_self (zpow_ne_zero n hDz), mul_one, sub_add_cancel]
  have h_step_hyp_40776 : ∀ l < 0, P.mvpoly_poly_tot_deg_exists_lem z l (f / X.D z ^ n) = if l = matrix_linear_eq_lem_8260 j then 1 else 0 := by
    intro l hl
    rw [hsplit, h1, hd l hl, h3, h4, zero_add]
    simp only [sub_eq_zero]
  refine ⟨f, ?_, fun i => ?_⟩
  · rw [Frame.R, hC.val_fld_2362 k F]
    intro P'
    by_cases hP' : P' = P
    · rw [hP']
      have hE : (n • X.K + Finsupp.single P ((j : ℤ) + 1)) P = n * X.K P - matrix_linear_eq_lem_8260 j := by
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, matrix_linear_eq_lem_8260]
        ring
      rw [hE, show -(n * X.K P - matrix_linear_eq_lem_8260 j) = matrix_linear_eq_lem_8260 j - n * X.K P by ring, IsSumExistsPred28]
      intro l hl
      rw [h_step_hyp_40776 l (by unfold matrix_linear_eq_lem_8260 at hl; omega), ite_eq_right_iff]
      exact fun h' => absurd h' (by omega)
    · have hE : (n • X.K + Finsupp.single P ((j : ℤ) + 1)) P' = (n • X.K) P' := by
        simp [Ne.symm hP']
      rw [hE]
      exact hf2 P' (by simpa using hP')
  · change P.mvpoly_poly_tot_deg_exists_lem z (matrix_linear_eq_lem_8260 i) (f / X.D z ^ n) = _
    rw [h_step_hyp_40776 _ (by unfold matrix_linear_eq_lem_8260; omega)]
    by_cases hij : i = j <;> simp [hij, matrix_linear_eq_lem_8260]

theorem core_arithmetic_mem_of_norm_lem (hC : LinearRecurrenceNs64) (h_eq_hyp_8192 : IsMatrixLinearIffPred34) (hL : IsMatrixLinearExistsPred52) (X : Frame k F) (n : ℤ)
    {d : Derivation ℤ k k} {a : Derivation ℤ F F} {D : Finset (Place k F)} {z : Place k F → F} {N : ℕ}
    {e : Place k F → ℕ → F} (hl : ConvexMeasureNs256 d a) (hp : CoreArithmeticNs524 a D z N) (he : ∀ P ∈ D, MatrixLinearDefsNs X n P (z P) (e P))
    {h : F} (hh : h ∈ X.R n 0) :
    sum_eq_lem_6 X n a h - ∑ x ∈ D, ∑ j ∈ Finset.range N, coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a h) • e x j ∈ X.R n 0 := by
  rw [Frame.R, hC.val_fld_2362 k F] at hh ⊢
  have hE : ∀ P : Place k F, (n • X.K + 0) P = n * X.K P := fun P => by simp
  simp only [hE] at hh ⊢
  obtain ⟨-, hLP⟩ := hL k F X d a hl
  intro P
  by_cases hP : P ∈ D
  · obtain ⟨hz, h_dvd_hyp_62⟩ := hp.1 P hP
    obtain ⟨h1, h2, -, -, h5, -, -, -, h_eq_hyp_32, -⟩ := h_eq_hyp_8192 k F X P (z P) hz
    have IsSumExistsPred28 := fun (i : ℤ) (f : F) => (h_eq_hyp_32 n i f).trans (h5 i _)
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := ((hLP P (z P) hz).1 N h_dvd_hyp_62 (-(n * X.K P)) h (hh P)).2 n
    rw [show -(n * X.K P) - (N : ℤ) = -(N : ℤ) - n * X.K P by ring, IsSumExistsPred28] at polynomial_rings_le_of_mvpoly_poly_lem_152
    rw [show -(n * X.K P) = 0 - n * X.K P by ring, IsSumExistsPred28]
    intro l h_ne_zero_hyp_608
    obtain ⟨j', rfl⟩ : ∃ j' : ℕ, l = matrix_linear_eq_lem_8260 j' := ⟨(-l - 1).toNat, by unfold matrix_linear_eq_lem_8260; omega⟩
    obtain ⟨φ, hφ⟩ := matrix_linear_eq_lem_13664 X n (z P) P (matrix_linear_eq_lem_8260 j') h1 h2
    change coeff_eq_lem_6 X n (z P) P (matrix_linear_eq_lem_8260 j') _ = 0
    rw [← hφ, map_sub, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [hφ]
    rw [Finset.sum_eq_single P (fun x hx hxP => Finset.sum_eq_zero fun j _ => ?_) (fun h' => absurd hP h')]
    · simp only [(he P hP _).2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with hj
      · exact sub_self _
      · rw [sub_zero]
        exact polynomial_rings_le_of_mvpoly_poly_lem_152 _ (by rw [Finset.mem_range, not_lt] at hj; unfold matrix_linear_eq_lem_8260; omega)
    · have h0 := matrix_linear_prop_lem_578 hC X n hxP _ (he x hx j).1
      rw [show -(n * X.K P) = 0 - n * X.K P by ring, IsSumExistsPred28] at h0
      rw [show coeff_eq_lem_6 X n (z P) P (matrix_linear_eq_lem_8260 j') (e x j) = 0 from h0 _ (by unfold matrix_linear_eq_lem_8260; omega), mul_zero]
  · have hz := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
    have h_lin_indep_hyp_32 := (((hLP P P.polynomial_rings_exists_lem_18 hz).2.1 (hp.2 P hP)) h).2 n (hh P)
    refine P.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 h_lin_indep_hyp_32 (P.sum_mem_lem_1008 hC.artinGaloisDef_482 _ _ _ fun x hx =>
      P.sum_mem_lem_1008 hC.artinGaloisDef_482 _ _ _ fun j _ => combinatorics_graph_prop_lem_968 hC P _ ?_)
    exact matrix_linear_prop_lem_578 hC X n (ne_of_mem_of_not_mem hx hP) _ (he x hx j).1

end MatrixLinearNs1242

theorem sum_exists_lem_10 : IsMatrixLinearEqPred1422 := by
  intro hC h_eq_hyp_8192 hL k F _ _ _ _ X n
  refine ⟨fun hg hn P z hz => MatrixLinearNs1242.matrix_linear_exists_lem_840 hC h_eq_hyp_8192 X hg hn P z hz, ?_⟩
  intro d a D z N e r q hl hp he hq
  have hmem : ∀ i, ∃ m : Fin r → k, ∑ j, m j • q j =
      sum_eq_lem_6 X n a (q i) - ∑ x ∈ D, ∑ j ∈ Finset.range N, coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (q i)) • e x j := by
    intro i
    rw [← Submodule.mem_span_range_iff_exists_fun, hq]
    refine MatrixLinearNs1242.core_arithmetic_mem_of_norm_lem hC h_eq_hyp_8192 hL X n hl hp he ?_
    rw [← hq]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose m hm using hmem
  refine ⟨_, m, fun i => ?_, rfl⟩
  simp only [hm i, sub_add_cancel]

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
