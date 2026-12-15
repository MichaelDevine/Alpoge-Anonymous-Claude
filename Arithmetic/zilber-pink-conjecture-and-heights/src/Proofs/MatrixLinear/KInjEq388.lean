import Proofs.LinearRecurrence.KLinearRecurrenceMatrix

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.ArtinGaloisNs3102.K
open Matrix Polynomial PureShimura.L
open Lie (matrix_linear_le_of_matrix_lem_2 MatrixLinearNs34)
open NormedSpace (exp)
open Lie Top Top.U
variable {D G H : PolynomialRingsNs280}

theorem inj_eq_lem_388 : IsMatrixEqZeroPred4 D D 1 := fun x h h' _ c e _ => by
  rw [matrix_mem_lem_142] at c e
  rw [mul_one, one_mul] at e
  exact matrix_inj_exists_lem D.mem e ▸ one_mulVec x ▸ c
theorem matrix_linear_prop_of_inj_lem_18 (IsMvpolyPolyCoeffNeZeroPred : IsMatrixInjExistsPred) {α β} (r : IsMatrixEqZeroPred4 D G α) (l : MatrixLinearNs2806 G.L H.L β) (i : Function.Injective β.mulVec)
    (f : PolynomialRingsNs232 H (LinearMap.range β.mulVecLin)) : IsMatrixEqZeroPred4 D H (β * α) := fun x h h' a c e z => by
  obtain ⟨γ, u, k⟩ := IsMvpolyPolyCoeffNeZeroPred G H β l i f
  have l' : MatrixLinearNs2806 G.L H.L (coeff_deg_sum_mem_lem β) := l.matrix_det_eq_lem_2 ℂ
  have v : ∀ y, γ *ᵥ coeff_deg_sum_mem_lem β *ᵥ y = y := fun y => by rw [mulVec_mulVec, u, one_mulVec]
  rw [matrix_eq_lem_2252] at a c e z
  rw [← mulVec_mulVec] at a c
  refine r x h (γ *ᵥ h') (linear_recurrence_prop_of_matrix_lem_4 u (l' _).symm a) (v _ ▸ submodule_mem_of_matrix_lem_2 k c :) ?_ fun b w => ?_
  · simpa only [← Matrix.mul_assoc, k, Matrix.mul_assoc _ γ, u, mul_one, Matrix.one_mul] using congrArg (γ * ·) e
  rw [← v b, matrix_linear_le_of_matrix_lem_2, ← MatrixLinearNs2806.matrix_linear_le_of_matrix_lem_2 k, show _ *ᵥ coeff_deg_sum_mem_lem β *ᵥ b = 0 from z _ (by rw [← Matrix.mul_assoc, ← l', Matrix.mul_assoc, w, Matrix.mul_zero]),
    mulVec_zero]
theorem matrix_linear_prop_lem_574 {m : ℕ} {F : Fin m → PolynomialRingsNs280} {ι π} (d : CoreArithmeticNs3580 D F ι π) {x y : IsPolynomialRingsEqPred490 D.n ℂ}
    (h : ∀ j, CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 (F j).L ℂ) (coeff_deg_sum_mem_lem (π j) *ᵥ x) (coeff_deg_sum_mem_lem (π j) *ᵥ y)) : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x y := by
  have o : ∀ i j, j ≠ i → ∀ v, coeff_deg_sum_mem_lem (π i) *ᵥ coeff_deg_sum_mem_lem (ι j) *ᵥ v = 0 := fun i j e v => by
    rw [mulVec_mulVec, ← matrix_eq_lem_2252, d.matrix_linear_eq_lem_5210 i j e, coeff_deg_sum_mem_lem, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]
  have : ∀ s : Finset (Fin m), CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x (x + ∑ j ∈ s, coeff_deg_sum_mem_lem (ι j) *ᵥ coeff_deg_sum_mem_lem (π j) *ᵥ (y - x)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using .refl
    | insert i s n k =>
      have S : CoreArithmeticNs3798 D.L (F i).L (coeff_deg_sum_mem_lem (ι i)) (coeff_deg_sum_mem_lem (π i)) := (d.matrix_linear_le_lem_2338 i).matrix_det_eq_lem_2 ℂ
      obtain ⟨c, e⟩ : ∃ c, x + ∑ j ∈ s, coeff_deg_sum_mem_lem (ι j) *ᵥ coeff_deg_sum_mem_lem (π j) *ᵥ (y - x) = coeff_deg_sum_mem_lem (ι i) *ᵥ coeff_deg_sum_mem_lem (π i) *ᵥ x + c := ⟨_, (add_sub_cancel _ _).symm⟩
      have z := congrArg (coeff_deg_sum_mem_lem (π i) *ᵥ ·) e
      beta_reduce at z
      rw [mulVec_add, mulVec_add, mulVec_sum, Finset.sum_eq_zero fun j a => o i j (ne_of_mem_of_not_mem a n) _,
        mulVec_mulVec _ (coeff_deg_sum_mem_lem (π i)), S.one, one_mulVec, add_right_inj] at z
      rw [Finset.sum_insert n, add_left_comm, e, ← add_assoc, ← mulVec_add, ← mulVec_add, sub_add_cancel]
      exact (e ▸ k :).trans (matrix_eq_lem_2710 (coeff_deg_sum_mem_lem (ι i) *ᵥ · + c) (coeff_deg_sum_mem_lem (ι i) *ᵥ ·) (fun _ _ => by rw [add_sub_add_right_eq_sub, mulVec_sub])
        (fun a b => by
          rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, matrix_eq_lem_1910 _ c, matrix_linear_eq_zero_lem_986, S.logHeightFinrankDef_2.matrix_linear_le_of_matrix_lem_2]
          simp only [mulVec_mulVec _ (ad D.L ℂ c), S.polynomial_rings_eq_lem_3548 c, ← z, sum_eq_zero_lem_176, Matrix.mul_zero, zero_mulVec, neg_zero, add_zero]) (h i))
  have e : ∑ j, coeff_deg_sum_mem_lem (ι j) * coeff_deg_sum_mem_lem (π j) = 1 := by
    simp only [← matrix_eq_lem_2252]
    exact (map_sum (Rat.castHom ℂ).mapMatrix _ _).symm.trans ((congrArg coeff_deg_sum_mem_lem d.sum).trans matrix_mem_lem_142)
  simpa only [supp_sum_mem_lem_26 e, add_sub_cancel] using this .univ

theorem complex_analytic_eq_lem_2 (ext : IsSubmoduleMatrixAbsExistsPred10) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) : IsLinearRecurrenceEqPred68 := fun hc core_arithmetic_eq_lem_13896 tensor_liouville_eq_lem_910 matrix_linear_mem_of_mvpoly_poly_lem_134 up _ IsMvpolyPolyCoeffNeZeroPred threeSiteGhzOrWittVar mvpoly_poly_ideal_mem_lem_34 D convexMeasureDef_126 => by
  obtain ⟨m, F, π, a, b⟩ := Top.U.matrix_linear_exists_lem_22 hc D
  have core_arithmetic_le_lem_4224 : ∀ {G α}, SchemesCurvesNs922 D G α 0 → Function.Injective α.mulVec := fun l => (injective_iff_map_eq_zero (mulVecLin _)).2 fun x e => by
    obtain ⟨⟨U, c, u1, core_arithmetic_eq_lem_20322⟩, -⟩ := sp D
    exact c.inf_eq_bot.le ⟨(core_arithmetic_eq_lem_20322 _ convexMeasureDef_126.1.1).2.2 _ convexMeasureDef_126 trivial, (u1 x).2 (l.ker x e)⟩
  have one : ∀ j, ∃ G α E, SchemesCurvesNs922 (F j) G α 0 ∧ Function.Injective α.mulVec ∧ Nonempty (CoreArithmeticNs228 G E) ∧ ConvexMeasureNs18 G.L ∧ IsMatrixEqZeroPred4 (F j) G α := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y⟩ := core_arithmetic_eq_lem_13896 _ _ _ (F j).mem (a j).1
    have x' := connectedComponentIn_subset _ _ x
    have ConvexMeasureNs1902 : J ≠ 0 := fun z => (a j).2.1 (matrix_linear_eq_zero_lem_128 (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (F j).mem)))
    obtain ⟨σ, s⟩ := matrix_linear_exists_lem_1004 P x' ConvexMeasureNs1902
    by_cases t : Aᵀ = A ∧ 2 ≤ r
    · obtain ⟨n, L, φ, e1, e2, matrix_linear_eq_lem_9940, Q, f, e⟩ := ext _ _ _ x' _ _ _ P E cm cm le_rfl
      exact ⟨⟨n, L, _, e2⟩, _, E, matrix_linear_prop_of_inj_lem_40 hc (matrix_linear_eq_of_matrix_lem_318 e1) (inj_prop_of_matrix_lem_2 e1.1) x (core_arithmetic_eq_lem_3774 φ ▸ e2) (core_arithmetic_eq_lem_3774 φ ▸ mem_connectedComponentIn e2),
        inj_prop_of_matrix_lem_2 e1.1, ⟨IsFinrankMatrixExistsPred6 (D := ⟨n, L, _, e2⟩) Q cm ⟨f, t.1, t.2, σ, e ▸ s⟩⟩, matrix_linear_eq_lem_8692 Q e2, 
        Matrix.mul_one (φ.map (Int.cast : ℤ → ℚ)) ▸ matrix_linear_prop_of_inj_lem_18
          (H := ⟨n, L, _, e2⟩) IsMvpolyPolyCoeffNeZeroPred inj_eq_lem_388 (matrix_linear_eq_of_matrix_lem_318 e1) (inj_prop_of_matrix_lem_2 e1.1) ⟨matrix_sum_eq_lem_46 (matrix_linear_eq_of_matrix_lem_318 e1), matrix_linear_eq_lem_9940.trans (Submodule.span_mono
            fun _ ⟨ω, v, p, q⟩ => ⟨ω, p, _, ⟨v, rfl⟩, q⟩)⟩⟩
    obtain ⟨G, α, l, i, p, q, k, z⟩ := mvpoly_poly_ideal_mem_lem_34 ⟨_, _, J, x'⟩ E r A P cm ConvexMeasureNs1902 ((tensor_liouville_eq_lem_910 r A _ P.matrix_linear_le_lem_378.1 (Set.forall_mem_range.2 y)
      ⟨_, ⟨σ, rfl⟩, s⟩).resolve_right fun h => t (h.elim (fun h => (matrix_linear_eq_of_matrix_lem_116 h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega)
        (·.elim (fun h => (matrix_linear_eq_of_matrix_lem_116 h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega) fun h =>
          ⟨(matrix_linear_eq_of_matrix_lem_116 h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩)))
    refine ⟨G, α, E, ⟨l.lie, l.cen, fun y u => l.mem y ((connectedComponentIn_eq x).le u), fun v e y u => l.ker v e y
      ((connectedComponentIn_eq x).le u)⟩, i, p, q, fun v h h' g c e w => ?_⟩
    have l' : MatrixLinearNs2806 (F j).L G.L (coeff_deg_sum_mem_lem α) := MatrixLinearNs2806.matrix_det_eq_lem_2 ℂ l.lie
    obtain ⟨β, u⟩ := artin_galois_eq_lem_6632 i
    replace u := (matrix_eq_lem_2252 _ _).symm.trans ((congrArg coeff_deg_sum_mem_lem u).trans matrix_mem_lem_142)
    obtain rfl := sub_eq_zero.1 (z (h' - coeff_deg_sum_mem_lem α *ᵥ h) (by rw [matrix_linear_eq_lem_7996, Matrix.sub_mul, e, l', sub_self]) fun b o => by
      rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_7996, sub_mulVec, show _ *ᵥ b = 0 from w b o, matrix_eq_lem_1910, mulVec_mulVec, o, zero_mulVec, neg_zero, sub_zero])
    exact threeSiteGhzOrWittVar ⟨_, _, J, x'⟩ E r A P t v h (linear_recurrence_prop_of_matrix_lem_4 u (l' _).symm g) (linear_recurrence_prop_of_matrix_lem_4 u e (abs_eq_lem_666 c g).1) fun σ => let ⟨_, d, f⟩ := k σ
      (f v).symm.trans (.trans ⟨abs_eq_zero_of_submodule_lem d (artin_galois_eq_lem_822 c), abs_eq_zero_of_submodule_lem d c⟩ (f h))
  choose G α E' l i p s r using one
  choose k hk using fun j => up _ _ (p j)
  obtain ⟨G₀, ι, ρ, d⟩ := matrix_linear_exists_lem_946 G
  obtain ⟨γ, matrixLinearDef_936, g⟩ := d.core_arithmetic_exists_of_log_surj_lem (fun j => (a j).2.2.1) b l
  obtain ⟨F₀, ι', ρ', d'⟩ := matrix_linear_exists_lem_946 F
  obtain ⟨γ', g1, g'⟩ := d'.core_arithmetic_exists_of_log_surj_lem (fun j => (a j).2.2.1) b fun j => matrix_linear_prop_of_inj_lem_40 (α := 1) hc (fun x => by simp) (fun _ _ => by simp)
    (mem_connectedComponentIn (F j).mem) (by simpa [matrix_eq_lem_870] using (F j).mem) (by
      rw [matrix_eq_lem_870, one_mulVec]; exact mem_connectedComponentIn (F j).mem)
  simp only [mulVec_zero, Finset.sum_const_zero, Matrix.one_mul] at g g' g1
  choose τ t using fun j => show ∃ τ : Matrix (Fin D.n) (Fin (F j).n) ℚ, π j * τ = 1 from
    let ⟨f, e⟩ := (toLin' (π j)).exists_rightInverse_of_surjective
      (Submodule.eq_top_of_finrank_eq ((a j).2.2.2.trans (Module.finrank_fin_fun ℚ).symm))
    ⟨LinearMap.toMatrix' f, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
  obtain ⟨β', u', k'⟩ := IsMvpolyPolyCoeffNeZeroPred D F₀ γ' g'.lie (core_arithmetic_le_lem_4224 g') ⟨matrix_sum_eq_lem_46 g'.lie, fun v _ => supp_sum_mem_lem_26 d'.sum v ▸ sum_mem fun j _ =>
    Submodule.subset_span ⟨ι' j * ρ' j, fun z => by rw [Matrix.mul_assoc, (d'.matrix_linear_le_lem_2338 j).matrix_linear_iff_of_submodule_lem_24, ← Matrix.mul_assoc, ← (d'.matrix_linear_le_lem_2338 j).polynomial_rings_eq_lem_3548,
      Matrix.mul_assoc], _, ⟨τ j *ᵥ ρ' j *ᵥ v, rfl⟩, by
        rw [mulVecLin_apply, ← mulVec_mulVec, mulVec_mulVec _ (ρ' j), g1, mulVec_mulVec _ (π j), t, one_mulVec]⟩⟩
  have abelianHeightsDef_526 : IsMatrixEqZeroPred4 D G₀ γ := fun x h h' q c e z => by
    have v : ∀ y, β' *ᵥ coeff_deg_sum_mem_lem γ' *ᵥ y = y := fun y => by rw [mulVec_mulVec, u', one_mulVec]
    refine v x ▸ v h ▸ submodule_mem_of_matrix_lem_2 k' (matrix_linear_prop_lem_574 d' fun j => ?_)
    have S : CoreArithmeticNs3798 G₀.L (G j).L (coeff_deg_sum_mem_lem (ι j)) (coeff_deg_sum_mem_lem (ρ j)) := (d.matrix_linear_le_lem_2338 j).matrix_det_eq_lem_2 ℂ
    have w : coeff_deg_sum_mem_lem (ρ j) * coeff_deg_sum_mem_lem γ = coeff_deg_sum_mem_lem (α j) * coeff_deg_sum_mem_lem (π j) := by rw [← matrix_eq_lem_2252, matrixLinearDef_936, matrix_eq_lem_2252]
    have w' : coeff_deg_sum_mem_lem (α j) *ᵥ coeff_deg_sum_mem_lem (π j) *ᵥ x = coeff_deg_sum_mem_lem (ρ j) *ᵥ coeff_deg_sum_mem_lem γ *ᵥ x := by rw [mulVec_mulVec, mulVec_mulVec, w]
    rw [mulVec_mulVec, mulVec_mulVec, ← matrix_eq_lem_2252, g1]
    refine r j _ _ (coeff_deg_sum_mem_lem (ρ j) *ᵥ h') (w' ▸ linear_recurrence_prop_of_matrix_lem_4 S.one (S.polynomial_rings_eq_lem_3548 _) q) (w' ▸ submodule_mem_of_matrix_lem_2 S.matrix_linear_iff_of_submodule_lem_24 c) ?_ fun b o => ?_
    · have := congrArg (coeff_deg_sum_mem_lem (ρ j) * · * coeff_deg_sum_mem_lem (τ j)) e
      simp only [← Matrix.mul_assoc, S.matrix_linear_iff_of_submodule_lem_24 h', w] at this
      rwa [Matrix.mul_assoc _ _ (coeff_deg_sum_mem_lem γ), w, Matrix.mul_assoc (coeff_deg_sum_mem_lem (α j)), (show MatrixLinearNs2806 D.L (F j).L (coeff_deg_sum_mem_lem (π j)) from MatrixLinearNs2806.matrix_det_eq_lem_2 ℂ (a j).2.2.1.1) h,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← matrix_eq_lem_2252 (π j), t, matrix_mem_lem_142, Matrix.mul_one,
        Matrix.mul_one] at this
    rw [← one_mulVec b, ← S.one, ← mulVec_mulVec, matrix_linear_le_of_matrix_lem_2, ← S.matrix_linear_iff_of_submodule_lem_24.matrix_linear_le_of_matrix_lem_2, show _ *ᵥ coeff_deg_sum_mem_lem (ι j) *ᵥ b = 0 from z _ (by
      rw [S.inc, Matrix.mul_assoc, w, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (coeff_deg_sum_mem_lem (α j)), o]; simp), mulVec_zero]
  classical
  obtain ⟨q, E, r1, r2, cm, sp, e⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 (Finset.univ.image E') (G₀.n + ∑ j, k j) fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact (p j).some.cm
  obtain ⟨D', β, x, y, o, w⟩ := core_arithmetic_le_lem_5026 cm (fun j => (d.matrix_linear_le_lem_2338 j).hom (d.sumDef_200 j)) (fun j x => ⟨_, (d.matrix_linear_le_lem_2338 j).coreArithmeticDef_34 x⟩) (fun x h y _ => by
    rw [matrix_sum_eq_lem_142 d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    hk j E cm t.1 (le_trans (Nat.mul_le_mul_right _ (le_add_left
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) t.2)
  have c := matrix_linear_eq_lem_12502 g x
  rw [mulVec_zero, add_zero] at c
  refine ⟨D', _, _, ⟨c.lie, fun y u => add_zero (submoduleMatrixMatrixDef_2 (β * γ) *ᵥ y) ▸ c.mem y u⟩, core_arithmetic_le_lem_4224 c, ⟨y, E, o, w, q, r1, r2, fun ν n1 polynomial_rings_not_lem_24 f f1 f2 =>
    sp ν n1 polynomial_rings_not_lem_24 f f1 (f2.trans (le_add_right (β.mulVecLin.finrank_range_le.trans_eq (Module.finrank_fin_fun ℚ))))⟩,
    fun v => ⟨_, mulVec_mulVec v β γ⟩, matrix_linear_prop_of_inj_lem_18 IsMvpolyPolyCoeffNeZeroPred abelianHeightsDef_526 x.lie ((injective_iff_map_eq_zero β.mulVecLin).2 fun v (h : β *ᵥ v = 0) =>
      matrix_sum_eq_lem_142 d.sum fun j => (matrix_linear_eq_zero_lem_210 (G j).mem (ext_iff_mulVec.2 fun z => ?_)).trans (mulVec_zero _).symm) y⟩
  have mvpoly_poly_eq_lem_1986 : ∀ u z, (β * ι j) *ᵥ ad (G j).L ℚ (ρ j *ᵥ u) *ᵥ z = ad D'.L ℚ (β *ᵥ u) *ᵥ (β * ι j) *ᵥ z := fun u z => by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← (d.matrix_linear_le_lem_2338 j).polynomial_rings_eq_lem_3548, ← Matrix.mul_assoc, x.lie, Matrix.mul_assoc, mulVec_mulVec]
  rcases (s j).2 (LinearMap.ker (β * ι j).mulVecLin) fun u z h => (((d.matrix_linear_le_lem_2338 j).logHeightFinrankDef_2.mul x.lie).matrix_linear_le_of_matrix_lem_2 u z).trans (by
    rw [show _ *ᵥ z = 0 from h, mulVec_zero]) with n | n
  · exact (n.le ((mvpoly_poly_eq_lem_1986 v z).trans (by rw [h, sum_eq_zero_lem_176, zero_mulVec]))).trans (zero_mulVec z).symm
  refine ((a j).2.1 (MatrixLinearNs2288.inj_eq_zero_lem_12 (LinearMap.ker_eq_bot.2 (i j)) ((add_zero _).symm.trans ((matrix_linear_eq_zero_lem_128 hc (matrix_linear_eq_zero_lem_210 (G j).mem
    (ext_iff_mulVec.2 fun z => (matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (fun u _ => ?_) z matrix_linear_mem_lem_2534).trans (zero_mulVec z).symm))
      ((l j).mem _ (mem_connectedComponentIn (F j).mem))).trans (mulVec_zero _).symm)))).elim
  rw [← d.sumDef_200, ← (d.matrix_linear_le_lem_2338 j).coreArithmeticDef_34 u, ← matrix_eq_lem_1592, ← (matrix_linear_eq_lem_9448 (d.matrix_linear_le_lem_2338 j).matrix_linear_iff_of_submodule_lem_24).matrix_linear_le_of_matrix_lem_2, x.ker _ ((mulVec_mulVec u β (ι j)).trans (n.ge trivial)) _
    (mem_connectedComponentIn G₀.mem), mulVec_zero]
  exact zero_mem _

end PureShimura.ArtinGaloisNs3102.K
