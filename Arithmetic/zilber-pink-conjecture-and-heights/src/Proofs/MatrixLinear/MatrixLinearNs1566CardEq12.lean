import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.ArtinGalois.AArtinGaloisEqPart4

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs1566
open PureShimura PureShimura.LT.A Matrix PureShimuraBounds.PolynomialRingsNs274
variable {F G : Sc} {R : ℕ} {σ τ ι : Type} [Fintype σ] {M : ι → Matrix τ σ ℂ} {x : σ → ℂ}
theorem card_eq_lem_12 (lin : SumStruct4 F) (b : ContainsSpecialLinear R) (c : Fintype.card σ ≤ R) (m : ∀ a, CoreArithmeticNs3798 R (M a)) (e : ∀ a, M a *ᵥ x = 0) :
    x ∈ Submodule.span ℂ {y | (∀ a, M a *ᵥ y = 0) ∧ LinearRecurrenceNs128 (F R) y} := by
  refine Submodule.span_mono ?_ (((lin R σ (ι × τ) (of fun p => M p.1 p.2) 0 ⊤ b c
    (fun p => m p.1 p.2) fun _ => polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 b)).1 fun _ => ⟨trivial, fun _ => trivial⟩).1 x (funext fun p => congrFun (e p.1) p.2))
  exact fun _ h => ⟨fun a => funext fun i => congrFun h.1 (a, i), h.2.1⟩
theorem cont_eq_zero_lem (lin : SumStruct4 F) (b : ContainsSpecialLinear R) (c : Fintype.card σ ≤ R) (m : ∀ a, CoreArithmeticNs3798 R (M a)) (v : ∀ a, LinearRecurrenceNs128 R (M a *ᵥ x))
    (u : ∀ y, (∀ a, M a *ᵥ y = 0) → y = 0) : LinearRecurrenceNs128 (F R) x := by
  obtain ⟨y, e, s, -⟩ := ((lin R σ (ι × τ) (of fun p => M p.1 p.2) (fun p => (M p.1 *ᵥ x) p.2) ⊤ b c
    (fun p => m p.1 p.2) fun p => v p.1 p.2).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 x rfl
  rwa [sub_eq_zero.1 (u (x - y) fun a => (mulVec_sub _ _ _).trans (sub_eq_zero.2 (funext fun i => (congrFun e (a, i)).symm)))]
theorem ext (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (h : ArtinGaloisNs3068 F G) (lin : SumStruct4 F) (bas : IsMvpolyPolySumExistsPred10 F) (matrix_linear_eq_lem_7804 : IsSubmoduleIffPred48 F) : IsMatrixExistsPred210 G := fun D E' r A P R s _ sp E cm le sf => by
  obtain ⟨s, IsMatrixSumEqPred2⟩ := artin_galois_iff_lem_370.1 s
  have g := h.1
  have b := artin_galois_le_lem_900 g s.1
  have u : ∀ k, R ≤ F^[k] R := fun k => up g R 0 k
  have c : ∀ k, Fintype.card (Fin D.n) ≤ F^[k] R := fun k => (Fintype.card_fin _).trans_le (s.2.1.trans (u k))
  have t : CoreArithmeticNs1322 D.L E A P.e P.f P.c := { det_eq_lem_342 P with polynomial_rings_mem_lem_312 := fun i k => le ((det_eq_lem_342 P).polynomial_rings_mem_lem_312 i k), supp_coeff_eq_lem_2 := fun i k => le ((det_eq_lem_342 P).supp_coeff_eq_lem_2 i k) }
  obtain ⟨π, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := matrix_linear_iff_of_submodule_lem_24 D.mem P t cm
  obtain ⟨θ, h_le_hyp_7984, ⟨Q, q0, witt_subspace_eq_lem_336, q⟩, core_arithmetic_exists_lem_50, h_step_hyp_47404, h_step_hyp_20378, T, -, T1, MatrixLinearNs352⟩ := ((matrix_linear_eq_lem_7804 R E s.1 sf).2.2.2.2 cm).2.2
  obtain ⟨a, a'⟩ := artin_galois_iff_lem_64 D.mem p1 p2 core_arithmetic_ne_zero_lem_70
  have coreArithmeticDef_570 : ∀ i, LinearRecurrenceNs128 R (Sum.elim P.e P.f i) ∧ π (Sum.elim P.e P.f i) = Sum.elim P.e P.f i :=
    Sum.forall.2 ⟨fun i => ⟨(sp.2 i).1, p2 _ (submodule_mem_lem_332 i)⟩, fun i => ⟨(sp.2 i).2, p2 _ (submodule_le_lem_174 i)⟩⟩
  have h_le_hyp_9456 : ∀ x, LinearRecurrenceNs128 R x → LinearRecurrenceNs128 (F^[5] R) (π x) := fun x v =>
    cont_eq_zero_lem (F := F) (M := fun v : {v // LinearRecurrenceNs128 (F^[2] R) v ∧ LinearRecurrenceNs128 (F^[2] R) (π v)} => ad D.L ℂ v.1) lin (b 4) (c 4)
      (fun w => (matrix_eq_lem_2300 g (s.mono (u 2)) w.2.1).mono (up g R 3 4))
      (fun w => (congrArg (LinearRecurrenceNs128 _) (a w.1 x)).mpr (card_eq_lem_36 (F := F) g (s.mono (u 2)) w.2.2 (v.mono (u 2)))) fun y k => artin_galois_exists_lem_988 D.mem fun z => by
        have sumDef_200 : π y = 0 := (a' y).1 fun i => k ⟨_, (coreArithmeticDef_570 i).1.mono (u 2), (coreArithmeticDef_570 i).2.symm ▸ (coreArithmeticDef_570 i).1.mono (u 2)⟩
        have abelianHeightsDef_260 : z - π z ∈ Submodule.span ℂ {y | (∀ i, ad D.L ℂ (Sum.elim P.e P.f i) *ᵥ y = 0) ∧ LinearRecurrenceNs128 (F^[2] R) y} :=
          card_eq_lem_12 (F := F) lin (b 1) (c 1) (fun i => matrix_eq_lem_2300 (F := F) g s (coreArithmeticDef_570 i).1) ((a' _).2 (by rw [map_sub, p2 _ (p1 z), sub_self]))
        have complexAnalyticDef_38 : B D.L y (z - π z) = 0 := (Submodule.span_le (p := LinearMap.ker (B D.L y))).2 (fun w m => (det_sum_eq_of_matrix_lem _ _).trans (neg_eq_zero.2
          (k ⟨w, m.2, by rw [(a' w).1 m.1]; exact fun _ => polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (b 2))⟩))) abelianHeightsDef_260
        rwa [map_sub, a, sumDef_200, map_zero, LinearMap.zero_apply, sub_zero] at complexAnalyticDef_38
  obtain ⟨n, h_ne_zero_hyp_1104, β, sβ⟩ := bas _ _ (LT.A.CoreArithmeticNs3620 π θ (F R)) (b 7) (c 7) (by
    rintro _ ⟨k, l, j, rfl⟩ i
    refine artin_galois_eq_lem_796 (F := F) g (b 6) ?_ (polynomial_rings_le_lem_1476 (h_le_hyp_9456 _ (matrix_eq_lem_1094 s.1 j) i) (up g R 5 6))
    have := sum_prod_le_lem_38 (s := Finset.range k) (f := fun _ => θ) g (b 1) ((Finset.card_range k).trans_le l) fun _ _ => ⟨Q, q0, witt_subspace_eq_lem_336, q⟩
    rw [Finset.prod_const, Finset.card_range] at this
    exact polynomial_rings_le_lem_1476 this (up g R 2 6))
  obtain ⟨L, φ, Θ, ι, ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩, em, pt, linear_recurrence_exists_of_matrix_lem_4, P', f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := artin_galois_prop_lem_2514 a2 D.mem P cm t p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 core_arithmetic_iff_lem_736 h_le_hyp_7984 core_arithmetic_exists_lem_50 h_step_hyp_47404 h_step_hyp_20378 T1 MatrixLinearNs352
    ((Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd core_arithmetic_exists_lem_50 q.2) q0).trans witt_subspace_eq_lem_336) β
  have h_step_hyp_36730 : CoreArithmeticNs3798 (F^[8] R) Θ := fun i j => e1 i j ▸ sβ j i
  have matrix_linear_le_lem_2338 : ∀ v, (∀ ρ, LinearRecurrenceNs128 (F^[10] R) (Θ *ᵥ S ρ v)) → LinearRecurrenceNs128 (F^[11] R) v := fun v k =>
    cont_eq_zero_lem (F := F) (M := fun ρ : LinearRecurrenceNs94 => Θ.map ρ.symm) lin (b 10) ((Fintype.card_fin _).trans_le (h_ne_zero_hyp_1104.trans (up g R 8 10)))
      (fun ρ => (h_step_hyp_36730.map ρ.symm.toRingHom).mono (up g R 8 10))
      (fun ρ i => by rw [← artin_galois_eq_lem_2466 ρ v, ← artin_galois_eq_of_matrix_lem_80]; exact coeff_ne_zero_lem_18 ρ.symm.toRingHom (k ρ i))
      fun y k => e2 y fun ρ => by_contra fun d => artin_galois_exists_lem_728 (σ := ρ.symm) d (by rw [artin_galois_eq_of_matrix_lem_80, artin_galois_eq_lem_2466, k])
  have s1 : ∀ {k} (ρ : LinearRecurrenceNs94) (j : Fin k), S ρ (Pi.single j 1) = Pi.single j 1 := fun ρ j => matrix_eq_zero_lem_264 j ▸ matrix_linear_eq_lem_7798 ρ _
  have core_arithmetic_eq_of_matrix_lem_184 := (Int.castRingHom ℂ).injective_int
  have h_mem_hyp_3732 : CoreArithmeticNs3798 (F^[11] R) φ := fun i j => polynomial_rings_eq_of_coeff_lem_18 (Int.castRingHom ℂ) core_arithmetic_eq_of_matrix_lem_184 (by
    have := matrix_linear_le_lem_2338 (coreArithmeticDef_2886 φ *ᵥ Pi.single j 1) (fun ρ => by rw [matrix_linear_eq_lem_662, s1]; exact (h_le_hyp_9456 _ (matrix_eq_lem_1094 s.1 j)).mono (up g R 5 10)) i
    rwa [mulVec_single_one] at this)
  have sι : ∀ x, LinearRecurrenceNs128 R x → LinearRecurrenceNs128 (G R) (ι x) := fun x v => (matrix_linear_le_lem_2338 _ fun ρ => by
    rw [matrix_linear_eq_lem_8308]
    split_ifs
    exacts [(h_le_hyp_9456 _ fun i => coeff_ne_zero_lem_18 ρ.toRingHom (v i)).mono (up g R 5 10), fun _ => polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (b 10))]).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 11)
  have sc : ∀ i k j, PolynomialRingsNs410 (F^[11] R) (L.c i k j : ℂ) := fun i k j => by
    have := matrix_linear_le_lem_2338 (B L (Pi.single i 1) (Pi.single j 1)) (fun ρ => by
      rw [matrix_linear_eq_lem_9940, s1, s1, mulVec_single_one, mulVec_single_one]
      exact card_eq_lem_36 (F := F) g (s.mono (u 8)) (h_step_hyp_36730 · i) (h_step_hyp_36730 · j)) k
    simpa [artin_galois_eq_lem_5694, ad, Pi.single_apply] using this
  refine ⟨⟨n, L, _, pt⟩, φ, artin_galois_iff_lem_370.2 ⟨PolynomialRingsNs1906.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 11) ⟨b 11, h_ne_zero_hyp_1104.trans (up g R 8 11), fun i k j => abs_le_lem_750 (polynomial_rings_eq_of_coeff_lem_18 (Int.castRingHom ℂ) core_arithmetic_eq_of_matrix_lem_184 (sc i k j))⟩,
    (matrix_card_le_lem_38 g (b 11) (c 11) (h_mem_hyp_3732.map (Int.castRingHom ℝ)) (IsMatrixSumEqPred2.mono (u 11))).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 12)⟩, h_mem_hyp_3732.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 11), em, rfl,
    linear_recurrence_exists_of_matrix_lem_4.trans (Submodule.span_mono ?_), P', f1, f2, sf.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 0), fun i => ?_⟩
  · exact fun _ ⟨ω, x, p, q⟩ => ⟨ω, p, x, q⟩
  rw [linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836]
  exact (sp.2 i).imp (sι _) (sι _)
end PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs1566
