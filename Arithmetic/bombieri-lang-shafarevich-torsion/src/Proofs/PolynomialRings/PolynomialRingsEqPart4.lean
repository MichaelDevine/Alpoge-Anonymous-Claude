import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.ArtinGalois.EffectiveFormNatDegLe

set_option autoImplicit false

open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm

theorem ProjectiveVarieties.E.PolynomialRingsNs1640.polynomial_rings_eq_of_matrix_lem_68 {s N : ℕ} {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (g : Matrix (Fin N) (Fin N) A)
    (F : ProjectiveVarieties.PolynomialRingsNs1434 s N A) : ProjectiveVarieties.matrixSumMatrixDef_20 (g.map ψ) (map ψ F) = map ψ (ProjectiveVarieties.matrixSumMatrixDef_20 g F) := by
  unfold ProjectiveVarieties.matrixSumMatrixDef_20
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul]
    simp only [map_mul, map_X, aeval_X, map_sum, map_C, Matrix.map_apply]

theorem ProjectiveVarieties.E.polynomial_rings_eq_lem_6598 : ProjectiveVarieties.CoreArithmeticNs14 → ProjectiveVarieties.E.PolynomialRingsStruct458 → ProjectiveVarieties.E.IsFinrankLePred10 := by
  intro _ e
  obtain ⟨combinatoricsGraphDef_634, h4, ArtinGaloisNs2688⟩ := e.val_fld_1084
  have coreArithmeticDef_926 := e.val_fld_2690
  have matrixLinearDef_486 := e.val_fld_5762
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((coreArithmeticDef_926 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((coreArithmeticDef_926 _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have IsTensorLiouvilleLePred : Computable fun σ => (σ + 1) ^ (σ * σ) := ((coreArithmeticDef_926 _ _).2 (ad i0 (cs 1)) (mu i0 i0)).2.2.1
  have mono : ∀ {L : Type} [Field L] {x : L} {H H' : ℝ}, H ≤ H' → PolynomialRingsNs10 H x → PolynomialRingsNs10 H' x := fun l h =>
    ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans l, q.2.2⟩, fun i => (h.2 i).trans l⟩
  refine ⟨fun σ => combinatoricsGraphDef_634 σ * ((σ + 1) ^ (σ * σ) + 1) + 0 + 1 + (σ + 1) ^ (σ * σ),
    ad (ad (ad (mu h4 (ad IsTensorLiouvilleLePred (cs 1))) (cs 0)) (cs 1)) IsTensorLiouvilleLePred, ?_⟩
  intro σ s N n d a b K _ _ F hσ _ _ k T p φ y τ H h_eq_hyp_8642 h_step_hyp_21232 H0 ⟨g, g', gg, complex_analytic_eq_lem_432, ac⟩ sz
  beta_reduce
  obtain ⟨L, _, _, ψ, u, fd, dl, rfl, rfl⟩ := FinrankMatrixSumStruct φ gg fun i j => by
    obtain ⟨a, a0, v, z⟩ := complex_analytic_eq_lem_432 i j
    choose P _ hP using v
    have q : ∀ k, φ (aeval y (P k)) = a k := fun k => (comp_aeval_apply y φ.toIntAlgHom (P k)).trans (hP k)
    exact ⟨fun k => aeval y (P k), fun o => a0 (_root_.funext fun k =>
      (q k).symm.trans ((congrArg φ (congrFun o k)).trans (map_zero φ))), by simpa only [q] using z⟩
  have := NumberField.of_module_finite K L
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have h_le_hyp_11130 : N ≤ σ := by omega
  have contDef_18 : finrank ℚ L ≤ (σ + 1) ^ (σ * σ) * finrank ℚ K := by
    rw [← finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul_right _ (dl.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ h_eq_hyp_8642) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul h_le_hyp_11130 h_le_hyp_11130))))
  generalize (σ + 1) ^ (σ * σ) = m at contDef_18 ⊢
  have convexMeasureDef_642 := (matrixLinearDef_486 0 0 _ 0 0 H H r1 H0).1
  have s2 : ∀ i, PolynomialRingsNs10 (IsMvpolyPolyCardExistsPred10 0 (finrank ℚ K) H) ((algebraMap K L ∘ τ) i) := fun i => mono convexMeasureDef_642
    ⟨(sz i).1.imp fun c q => ⟨q.1, q.2.1, by
      have := q.2.2.algebraMap (B := L)
      rwa [map_mul, map_natCast] at this⟩, fun j => (sz i).2 (j.comp (algebraMap K L))⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, u, contDef_18.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), fun α => ?_⟩
  refine mono (((matrixLinearDef_486 (combinatoricsGraphDef_634 σ) _ _ _ m H H r1 H0).2.2.2.2.2.2.1 contDef_18).1.trans
      ((matrixLinearDef_486 _ _ _ _ 0 H H r1 H0).2.2.1 (Nat.le_add_right _ _) le_rfl le_rfl))
    (ArtinGaloisNs2688 σ k h_eq_hyp_8642 p h_step_hyp_21232 L _ _ _ (H0.trans convexMeasureDef_642) s2 (((e.transfer _ L ℂ ψ 0 k 0 (algebraMap K L ∘ τ)).1 _).1 ?_))
  have q := ac α
  rw [← map_map, ProjectiveVarieties.E.PolynomialRingsNs1640.polynomial_rings_eq_of_matrix_lem_68, coeff_map] at q
  exact q
