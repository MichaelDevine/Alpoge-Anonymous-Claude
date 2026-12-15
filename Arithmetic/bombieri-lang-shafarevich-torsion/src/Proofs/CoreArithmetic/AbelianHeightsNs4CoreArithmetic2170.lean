import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticExistsPart5
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinearEqPart5

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 PolynomialRingsNs410 Matrix PolynomialRingsNs1366

open private AbelianHeightsNs520.core_arithmetic_eq_zero_lem_132 from Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinearEqPart5

namespace CoreArithmeticNs2474

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : PolynomialRingsNs1366 g k Γ)

noncomputable def coreArithmeticDef_2170 (a : V (Fin g)) : AddSubgroup (V (Fin g)) := AddSubgroup.zmultiples a ⊔ X.matrixMatrixDef_12

noncomputable def coreArithmeticDef_882 (r : ℕ) (a : V (Fin g)) : AddSubgroup (V (Fin g)) :=
  matrixLinearDef_1114 (S := {F | MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F}) (fun _ h => h.matrix_linear_eq_lem_158) (coreArithmeticDef_2170 X a)

variable {X}

theorem core_arithmetic_prop_lem_1892 (ad : CoreArithmeticNs3486) {σ : Γ} {u u' v v' : V (Fin g)} (hu : X.IsArtinGaloisExistsPred326 σ u u') (core_arithmetic_eq_lem_15176 : X.IsArtinGaloisExistsPred326 σ v v') :
    X.IsArtinGaloisExistsPred326 σ (u + v) (u' + v') := by
  have h₀ := ad _ _ _ X σ _ _ _ _ core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176
  have h₁ := ad _ _ _ X σ _ _ _ _ h₀ core_arithmetic_eq_lem_15176
  simpa using ad _ _ _ X σ _ _ _ _ hu h₁

theorem core_arithmetic_prop_lem_1756 (un : MatrixLinearNs1326) (ad : CoreArithmeticNs3486) {a : V (Fin g)} (fa : X.ConvexMeasureFixedNs a) (σ : Γ) {m : V (Fin g)}
    (hm : m ∈ coreArithmeticDef_2170 X a) : X.IsArtinGaloisExistsPred326 σ m m := by
  have h₀ : X.IsArtinGaloisExistsPred326 σ 0 0 := by simpa using ad _ _ _ X σ _ _ _ _ (fa σ) (fa σ)
  let T : AddSubgroup (V (Fin g)) :=
    { carrier := {u | X.IsArtinGaloisExistsPred326 σ u u}
      zero_mem' := h₀
      add_mem' := fun hu core_arithmetic_eq_lem_15176 => core_arithmetic_prop_lem_1892 ad hu core_arithmetic_eq_lem_15176
      neg_mem' := fun hu => by simpa using ad _ _ _ X σ _ _ _ _ h₀ hu }
  have period {x} (hx : x ∈ X.matrixMatrixDef_12) : x ∈ T :=
    ((un _ _ _ X σ).1 0 0 x x h₀ (by simpa using hx)).2 (by simpa using hx)
  exact (sup_le (AddSubgroup.zmultiples_le.2 (fa σ)) fun _ => period) hm

theorem core_arithmetic_mem_lem_1284 (ex : PolynomialRingsNs180) (un : MatrixLinearNs1326) (ad : CoreArithmeticNs3486) {a : V (Fin g)} (fa : X.ConvexMeasureFixedNs a)
    (r₀ : r ≠ 0) (hr : Even r) {σ : Γ} {y y' : V (Fin g)} (hy : y ∈ coreArithmeticDef_882 X r a) (h : X.IsArtinGaloisExistsPred326 σ y y') :
    y' ∈ coreArithmeticDef_882 X r a := by
  intro F hF x hz
  obtain ⟨G, hG, c⟩ := X.matrix_linear_exists_lem_1342 σ⁻¹ r₀ hr hF
  obtain ⟨x', hx⟩ := ex _ _ _ X σ⁻¹ x
  have zero_iff {u u' : V (Fin g)} (h : X.IsArtinGaloisExistsPred326 σ⁻¹ u u') : F u = 0 ↔ G u' = 0 := by
    obtain ⟨κ, inf_place_fld_8, hκ⟩ := h r r₀ hr
    rw [← (σ⁻¹ : Γ).1.map_eq_zero_iff, hκ F G hF hG c, mul_eq_zero, or_iff_right inf_place_fld_8]
  refine (zero_iff (core_arithmetic_prop_lem_1892 ad hx ((un _ _ _ X σ).2.2 y y' h))).2 (hy G hG x' fun m hm => ?_)
  exact (zero_iff (core_arithmetic_prop_lem_1892 ad hx (core_arithmetic_prop_lem_1756 un ad fa σ⁻¹ hm))).1 (hz m hm)

theorem core_arithmetic_eq_zero_lem_170 {F : V (Fin g) → ℂ} (r₀ : r ≠ 0) (hF : MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F) {a : V (Fin g)}
    (z : ∀ j : ℕ, F (j • a) = 0) {m : V (Fin g)} (hm : m ∈ coreArithmeticDef_2170 X a) : F m = 0 := by
  have h₂ : AbelianHeightsNs520 (2 * k) X.Ω (r ^ 2) F := ⟨hF.1, fun l => by
    have e : ((2 * k : ℕ) : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l = (k : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem ((2 : ℤ) • l) := by
      rw [matrix_linear_eq_zero_lem_1018, smul_smul]
      push_cast
      ring_nf
    rw [e]
    exact (X.matrix_linear_iff_lem_10 hF).period _⟩
  obtain ⟨_, ⟨n, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hm
  have sum_eq_lem_1310 := AbelianHeightsNs520.core_arithmetic_eq_zero_lem_132 X.absDef_314 (even_two_mul k) (mul_ne_zero two_ne_zero X.ne_zero) h₂
    (pow_ne_zero 2 r₀) z n
  have t := congrFun (hF.2 b hb) (n • a)
  rw [sum_eq_lem_1310, mvpoly_poly_eq_lem_4] at t
  exact (mul_eq_zero.1 t).resolve_left (torus_fourier_ne_zero_lem_4 _)

end CoreArithmeticNs2474

theorem core_arithmetic_exists_lem_166 : PolynomialRingsNs180 → MatrixLinearNs1326 → CoreArithmeticNs3486 → CoreArithmeticNs2474 := by
  intro ex un ad g k Γ X r t a ht r₀ hr fa mvpoly_poly_eq_lem_1152
  obtain ⟨F₀, hF₀, z₀, h_step_hyp_62070⟩ : ∃ F, MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F ∧ (∀ j : ℕ, F (j • a) = 0) ∧ F ≠ 0 := by
    simpa [IsAbelianHeightsEqZeroPred4] using mvpoly_poly_eq_lem_1152
  unfold coreArithmeticDef_1506
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H₀ := CoreArithmeticNs2474.coreArithmeticDef_882 X r a
  let H := H₀.comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (b) : (2 * r : ℝ) • b ∈ H ↔ b ∈ H₀ := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • b ∈ H₀ ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := matrix_linear_ne_zero_lem_124 g (2 * (r * k)) X.Ω H
    {G | AbelianHeightsNs520 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.absDef_314
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.matrix_linear_iff_lem_10 hF).tensorLiouvilleDef_6 r₀).deriv_exists_of_mvpoly_poly_lem_14 X.absDef_314 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀
          (hy _ ⟨hu, fun b hb => mul_eq_zero_of_left (hb F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show wittSubspaceDef_174 g (2 * (r * k)) ^ 2 ≤
      wittSubspaceDef_174 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold wittSubspaceDef_174
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (wittSubspaceDef_174 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (wittSubspaceDef_174 t _ ^ 2).factorial = c at hd c₀ ⊢
  have h_mem_hyp_724 {b} (hb : b ∈ CoreArithmeticNs2474.coreArithmeticDef_2170 X a) : b ∈ H₀ := fun _ _ _ z => z b hb
  have period {b} (hb : b ∈ X.lattice) : linear_recurrence_eq_of_computable_lem b ∈ H₀ := h_mem_hyp_724 (AddSubgroup.mem_sup_right ⟨b, hb, rfl⟩)
  replace index {y} (hy : y ∈ H₀) : ∃ l, (c : ℝ) • (y - e y) = (k : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 hy)
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, matrix_linear_eq_zero_lem_1018, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := matrix_linear_eq_zero_of_submodule_lem_10 (e := e) fun l => by
    obtain ⟨b, hb⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (matrix_linear_eq_lem_1662 l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent b (CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨l, hb⟩)))
    rw [show linear_recurrence_eq_of_computable_lem (k • b) = k • linear_recurrence_eq_of_computable_lem b from map_nsmul matrixLinearDef_536 k b, hb, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, matrix_linear_eq_zero_lem_1018, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  have h_mem_hyp_706 {b : PolynomialRingsStruct384 (Fin g)} (hb : linear_recurrence_eq_of_computable_lem b ∈ H₀) : c • b - p (c • b) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index hb
    obtain ⟨b', hb'⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (matrix_linear_eq_lem_1662 l)
    convert X.exponent b' (CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨l, hb'⟩) using 1
    refine CoreArithmeticNs2794.inj_eq_lem_52 ?_
    rw [← hp, ← hb', Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul matrixLinearDef_536 c _).trans (((congrArg _ (map_sub matrixLinearDef_536 _ _)).trans hl).trans
      (map_nsmul matrixLinearDef_536 k b').symm)
  have range' (x) : e x ∈ H₀ := (mem _).1 (by rw [← map_smul]; exact range _)
  have h_mem_hyp_3972 (b) : linear_recurrence_eq_of_computable_lem (p b) ∈ H₀ := by rw [hp]; exact range' _
  have schemes_curves_eq_lem_248 {b b' : PolynomialRingsStruct384 (Fin g)} (σ : Γ) (hb : linear_recurrence_eq_of_computable_lem b ∈ H₀) (h : X.action σ b = b') : linear_recurrence_eq_of_computable_lem b' ∈ H₀ :=
    CoreArithmeticNs2474.core_arithmetic_mem_lem_1284 ex un ad fa r₀ hr hb ((un _ _ _ X σ).2.1 b b' h)
  have core_arithmetic_eq_lem_15624 (b b' : PolynomialRingsStruct384 (Fin g)) : sym (linear_recurrence_eq_of_computable_lem b) (linear_recurrence_eq_of_computable_lem b') = IsMatrixSumEqPred2 b b' := by simp [sym, IsMatrixSumEqPred2, linear_recurrence_eq_of_computable_lem, dotProduct]
  refine ⟨p, e, ⟨he.linear.imp fun A hA b => by rw [hp, hA], fun b b' => ?_, fun b => CoreArithmeticNs2794.inj_eq_lem_52 ?_, ?_,
    fun l hl => ?_, fun σ b => ?_⟩, hp, c • a, ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← core_arithmetic_eq_lem_15624, ← core_arithmetic_eq_lem_15624, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h_step_hyp_62070 (matrix_linear_ne_zero_lem_384 X.absDef_314 hF₀.1 fun b => ?_)
    simpa using h_mem_hyp_3972 b F₀ hF₀ 0 fun m hm => by simpa using CoreArithmeticNs2474.core_arithmetic_eq_zero_lem_170 r₀ hF₀ z₀ hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (h_mem_hyp_706 (period hl))
  · obtain ⟨b₀, hb₀⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • b)))
    refine ⟨c • b₀, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (h_mem_hyp_706 (schemes_curves_eq_lem_248 σ (h_mem_hyp_3972 _) hb₀.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb₀, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨l, hl⟩ := index (h_mem_hyp_724 (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a)))
    obtain ⟨b, hb⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (matrix_linear_eq_lem_1662 l)
    refine PolynomialRingsNs1366.matrix_iff_lem_8.2 ⟨k • b, X.exponent b (CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨l, hb⟩), ?_⟩
    rw [show linear_recurrence_eq_of_computable_lem (k • b) = k • linear_recurrence_eq_of_computable_lem b from map_nsmul matrixLinearDef_536 k b, hb, ← Nat.cast_smul_eq_nsmul ℝ, ← hl, map_nsmul,
      smul_sub, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

end CoreArithmeticNs2522.AbelianHeightsNs4
