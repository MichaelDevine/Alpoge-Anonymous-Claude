import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem artin_galois_nonempty_lem_8 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hC : LinearRecurrenceNs64) (hA : DegStruct10)
    (ht : CoreArithmeticValuesNs L t) : Nonempty (ArtinGaloisDefsNs6 L t) := by
  obtain ⟨_, π, hπ, -⟩ := (hA.mean L Ω t ht).card_le_lem_860 CoreArithmeticNs172.IsWittSubspaceLePred2
  obtain ⟨P⟩ := (hC.val_fld_5518 L (CoreArithmeticNs172.IsWittSubspaceLePred2 (L := L) (t := t)).1).nonempty
  exact ⟨(hπ P).choose⟩

theorem witt_subspace_exists_lem_6 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hA : DegStruct10) (ht : CoreArithmeticValuesNs L t)
    (T : Finset Ω) : ∃ θ : ArtinGaloisDefsNs6 L t → ℝ≥0, (∀ b, 1 ≤ θ b) ∧ ConvexMeasureNs18 (fun b => matrixLinearDef_900 (θ b)) ∧ ∀ b, ∀ a ∈ T, b.1 a ≤ θ b := by
  have hM := hA.mean L Ω t ht
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => le_rfl, by simp only [matrix_linear_eq_zero_lem_146]; exact matrix_linear_eq_zero_lem_1228, by simp⟩
  | insert a T _ ih =>
    obtain ⟨θ, h1, h2, h3⟩ := ih
    by_cases ha : a = 0
    · exact ⟨θ, h1, h2, by simpa [ha] using h3⟩
    refine ⟨fun b => max (θ b) (b.1 a), fun b => le_max_of_le_left (h1 b), ?_, fun b c hc => ?_⟩
    · convert hM.map₂ min _ _ (by simp) h2 (hM.product a ha).1 using 2 with b
      have p1 : 0 < θ b := one_pos.trans_le (h1 b)
      have p2 : 0 < b.1 a := zero_lt_iff.mpr (by simpa using ha)
      beta_reduce
      rcases le_total (θ b) (b.1 a) with h | h
      · rw [max_eq_right h, min_eq_right (log_sum_prod_ne_zero_lem p1 h)]
      · rw [max_eq_left h, min_eq_left (log_sum_prod_ne_zero_lem p2 h)]
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact le_max_right _ _
      · exact le_max_of_le_left (h3 b c hc)

theorem artin_galois_eq_lem_5050 : IsArtinGaloisEqPred1976 := by
  intro ⟨hC, hA⟩ h_step_hyp_42604 h_step_hyp_61088 h_step_hyp_25424 h_step_hyp_11368 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL S₀ S a Z hW h_eq_hyp_4572
  have := hx.closed
  have hD := h_step_hyp_11368 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨hS, hmul, -⟩ := h_step_hyp_25424 Ω F
  obtain ⟨n0, n1, mvpoly_poly_submodule_exists_lem_6, hpos, hw⟩ := hW
  obtain ⟨h_step_hyp_7790, u1, -, wittMvpolyPolyDef_84, -⟩ := h_step_hyp_61088 Ω F (val_iff_lem_160 Ω S₀) Z
  have u4 := wittMvpolyPolyDef_84 (by rw [h_eq_hyp_4572.card hC]; exact hw)
  have hex : ∀ P : Z, ∃ c : F → Ω, h_step_hyp_7790 (∑ s ∈ S₀, c s • s) = Pi.single P 1 := fun P => by
    obtain ⟨e, he, h⟩ : Pi.single P 1 ∈ (matrixDef_200 Ω (val_iff_lem_160 Ω S₀)).map h_step_hyp_7790 := by rw [u4]; trivial
    rw [← mvpoly_poly_submodule_exists_lem_6] at he
    obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.mp he
    exact ⟨c, h⟩
  choose c hc using hex
  obtain ⟨θ, t1, t2, matrix_linear_le_lem_2088⟩ := witt_subspace_exists_lem_6 hA ht (Finset.univ.biUnion fun P : Z => S₀.image (c P))
  refine ⟨-(Z.card * integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (θ b)), fun R N N' nR hP s1 s2 ν ν' U U' hI hr hI' hm hH => ?_⟩
  have e1 := (hL.add _ _ _ hP.1 (artin_galois_eq_lem_7160 n1) s1).1
  have e2 := (hL.add _ _ _ (artin_galois_eq_lem_7160 n0) (artin_galois_eq_lem_7160 nR) s2).1
  rw [(hL.cl S n1).1] at e1
  rw [(hL.cl S₀ n0).1, (hL.cl R nR).1] at e2
  have h_eq_hyp_2260 := (hP.1.add (artin_galois_eq_lem_7160 n1)).congr s1
  have hP' : MatrixLinearProductsNs L t y B N' := ⟨h_eq_hyp_2260, hP.2.trans (by
    rw [hL.deg _ h_eq_hyp_2260, hL.deg _ hP.1, e1, SchemesCurvesNs8.witt_subspace_le_lem_1044]; exact_mod_cast by omega)⟩
  have := hC.val_fld_3990 Ω F (E N)
  have combinatoricsGraphDef_120 : U = matrixDef_200 Ω (E N) :=
    Submodule.eq_of_le_of_finrank_eq ((hD _ hP).2 ν U hI).1 (by exact_mod_cast hr.trans (hD _ hP).1.symm)
  have h_eq_hyp_106 := ((hD _ hP').2 ν' U' hI').1
  obtain ⟨ev, abelianHeightsDef_260, complexAnalyticDef_38, -, -⟩ := h_step_hyp_61088 Ω F (E N') Z
  have zmodDef_400 : ∀ P : Z, PolynomialRingsNs10 (l (core_arithmetic_eq_lem_154 K R) P) := fun P => hL.size _ (artin_galois_eq_lem_7160 nR) P
  have key : ∀ (b : ArtinGaloisDefsNs6 L t) (z : Z → Ω), ∃ φ ∈ U', ev φ = z ∧ ν' b φ ≤ θ b * prod_eq_lem_8 (fun P : Z => l (core_arithmetic_eq_lem_154 K R) P) b z := by
    intro b z
    have hr : ∀ P : Z, ∃ r ∈ R, b.1 (P.1.val (r * P.1.polynomial_rings_exists_lem_18 ^ val_iff_lem_160 Ω R P)) = l (core_arithmetic_eq_lem_154 K R) P b := fun P => by
      obtain ⟨r, -, h⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset R) ⟨⟨_, nR.choose_spec.1⟩, Finset.mem_univ _⟩
        fun i => b.1 (P.1.val (i / P.1.polynomial_rings_exists_lem_18 ^ low (fun s : R => (s : F)) P.1))
      exact ⟨r, r.2, by rw [(hL.cl R nR).2, core_arithmetic_eq_lem_236, h, ((hS R nR).2.2 P).1, zpow_neg, div_eq_mul_inv]⟩
    choose r r1 r2 using hr
    have matrix_linear_le_lem_238 : ∀ P : Z, P.1.val (r P * P.1.polynomial_rings_exists_lem_18 ^ val_iff_lem_160 Ω R P) ≠ 0 := fun P h => by
      have := (zmodDef_400 P).nat_deg_exists_lem_2 b
      rw [← r2, h, map_zero] at this
      exact lt_irrefl _ this
    have polynomial_rings_ne_zero_of_matrix_abs_lem := hI'.1.1 b
    have m : ∀ P : Z, (∑ s ∈ S₀, c P s • s) * r P ∈ U' ∧ ν' b ((∑ s ∈ S₀, c P s • s) * r P) ≤ θ b := fun P => by
      have q : ∀ s ∈ S₀, c P s • s * r P ∈ U' ∧ ν' b (c P s • s * r P) ≤ θ b := fun s hs => by
        obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := hH _ (Finset.mem_coe.mpr (Finset.mul_mem_mul hs (r1 P)))
        rw [smul_mul_assoc, matrix_linear_eq_zero_lem_1018 polynomial_rings_ne_zero_of_matrix_abs_lem _ witt_subspace_eq_lem_336]
        exact ⟨U'.smul_mem _ witt_subspace_eq_lem_336, (mul_le_of_le_one_right' (core_arithmetic_exists_lem_182 b)).trans (matrix_linear_le_lem_2088 b _ (Finset.mem_biUnion.mpr
          ⟨P, Finset.mem_univ _, Finset.mem_image_of_mem _ hs⟩))⟩
      rw [Finset.sum_mul]
      exact ⟨sum_mem fun s hs => (q s hs).1, sum_le_lem_694 polynomial_rings_ne_zero_of_matrix_abs_lem _ q⟩
    refine ⟨∑ P : Z, (z P / P.1.val (r P * P.1.polynomial_rings_exists_lem_18 ^ val_iff_lem_160 Ω R P)) • ((∑ s ∈ S₀, c P s • s) * r P),
      sum_mem fun P _ => U'.smul_mem _ (m P).1, ?_, sum_le_lem_694 polynomial_rings_ne_zero_of_matrix_abs_lem _ fun P _ => ⟨U'.smul_mem _ (m P).1, ?_⟩⟩
    · ext Q
      have q : ∀ P : Z, ev ((∑ s ∈ S₀, c P s • s) * r P) Q =
          (Pi.single P 1 : Z → Ω) Q * Q.1.val (r P * Q.1.polynomial_rings_exists_lem_18 ^ val_iff_lem_160 Ω R Q) := fun P => by
        have m0 : ∑ s ∈ S₀, c P s • s ∈ matrixDef_200 Ω (val_iff_lem_160 Ω S₀) := sum_mem fun s hs => Submodule.smul_mem _ _ ((hS S₀ n0).1 s hs)
        rw [abelianHeightsDef_260 _ (h_eq_hyp_106 (m P).1), e2, artin_galois_eq_lem_2396 hC m0 ((hS R nR).1 _ (r1 P)), ← u1 _ m0, hc]
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single Q]
      · rw [map_smul, Pi.smul_apply, q, Pi.single_eq_same, one_mul, smul_eq_mul, div_mul_cancel₀ _ (matrix_linear_le_lem_238 Q)]
      · intro P _ h
        rw [map_smul, Pi.smul_apply, q, Pi.single_eq_of_ne' h, zero_mul, smul_zero]
      · simp
    · rw [matrix_linear_eq_zero_lem_1018 polynomial_rings_ne_zero_of_matrix_abs_lem _ (m P).1, map_div₀, r2, mul_comm]
      exact mul_le_mul' (m P).2 (Finset.le_sup (f := fun P : Z => b.1 (z P) / l (core_arithmetic_eq_lem_154 K R) P b) (Finset.mem_univ P))
  obtain ⟨b₀⟩ := artin_galois_nonempty_lem_8 hC hA ht
  have combinatorics_graph_eq_lem_462 : U'.map ev = ⊤ := eq_top_iff.mpr fun z _ => let ⟨φ, h, e, _⟩ := key b₀ z; ⟨φ, h, e⟩
  have mvpolyPolyDef_862 : matrixDef_200 Ω (E N') ⊓ LinearMap.ker ev = U.map (LinearMap.mulLeft Ω a) := by
    have : E N' - ∑ P ∈ Z, Finsupp.single P 1 = E N - core_arithmetic_eq_lem_300 Ω a := by rw [e1, ← h_eq_hyp_4572.2.2]; abel
    rw [complexAnalyticDef_38, this, combinatoricsGraphDef_120]
    ext φ
    refine ⟨fun h => ⟨a⁻¹ * φ, (hmul a _ h_eq_hyp_4572.1 _).mp ?_, mul_inv_cancel_left₀ h_eq_hyp_4572.1 φ⟩, ?_⟩
    · rwa [mul_inv_cancel_left₀ h_eq_hyp_4572.1]
    · rintro ⟨ψ, h, rfl⟩
      exact (hmul a _ h_eq_hyp_4572.1 _).mpr h
  have h_step_hyp_9164 : U' = matrixDef_200 Ω (E N') := le_antisymm h_eq_hyp_106 fun ψ hψ => by
    obtain ⟨φ, h, e, -⟩ := key b₀ (ev ψ)
    have : ψ - φ ∈ matrixDef_200 Ω (E N') ⊓ LinearMap.ker ev := ⟨sub_mem hψ (h_eq_hyp_106 h), by simp [e]⟩
    rw [mvpolyPolyDef_862] at this
    obtain ⟨χ, h1, h2⟩ := this
    have := add_mem (hm χ h1).1 h
    rwa [show a * χ = ψ - φ from h2, sub_add_cancel] at this
  refine ⟨by rw [h_step_hyp_9164]; exact (hD _ hP').1, ?_⟩
  rw [← h_step_hyp_9164] at mvpolyPolyDef_862
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (hA.degree L Ω t ht F (Z → Ω) F).schemes_curves_prop_lem_1224 ν' ev U' hI'.1
  obtain ⟨g1, g2⟩ := h_step_hyp_42604 L Ω t ht Z _ zmodDef_400
  rw [combinatorics_graph_eq_lem_462] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  have linear_recurrence_eq_lem_486 := (hA.degree L Ω t ht (Z → Ω) (Z → Ω) F).map_le _ (fun b => coreArithmeticDef_68 (ν' b) ev U') LinearMap.id ⊤ θ g1
    (by rw [Submodule.map_id]; exact witt_subspace_eq_lem_336) (fun b => one_pos.trans_le (t1 b)) t2 fun b z _ => by
      obtain ⟨φ, h, rfl, e⟩ := key b z
      exact (matrix_linear_le_lem_744 ev h).trans e
  rw [LinearMap.ker_id, inf_bot_eq, artin_galois_prop_lem_1338 hA ht, Submodule.map_id, core_arithmetic_exists_lem_182, g2, mvpolyPolyDef_862, finrank_top, finrank_fintype_fun_eq_card,
    Fintype.card_coe, Finset.sum_coe_sort Z fun P => integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (l (core_arithmetic_eq_lem_154 K R) P b)] at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 := artin_galois_le_of_submodule_lem_6 hA ht (ν' := ν') (LinearMap.mulLeft Ω a) hI.1 (submodule_deg_le_lem hA ht hI'.1 (mvpolyPolyDef_862 ▸ inf_le_left))
    (fun b v core_arithmetic_eq_lem_15176 => (hm v core_arithmetic_eq_lem_15176).2 b) fun v _ h => (mul_eq_zero.mp h).resolve_left h_eq_hyp_4572.1
  linarith

end Arithmetic2.Parshin.MatrixLinearNs1896
