import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.MatrixLinear.MatrixLinearNs648Ext

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.PolynomialRingsNs1048

theorem mvpoly_poly_eq_zero_of_inj_lem {E L I : Type} [Field E] [Field L] [Algebra E L] [Finite I] (z : I → L) : ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E),
    Function.Injective ι → T ⊆ Set.range ι → ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k), ∃ w : I → k,
      ∀ P : MvPolynomial I A, eval₂ ((algebraMap E L).comp ι) z P = 0 → eval₂ φ w P = 0 := by
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (aeval z : MvPolynomial I E →ₐ[E] L))
  obtain ⟨z', rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure E) hM
  obtain ⟨T, f, h⟩ := MatrixLinearNs648.spec z'
  refine ⟨T, f, fun A _ ι inj s k _ _ φ => (h A ι inj s k φ).imp fun w hw P e => hw P ?_⟩
  rw [← eval₂_map] at e ⊢
  exact (mem_vanishingIdeal_singleton_iff _ _).1 (le e)

theorem log_card_sum_le_lem {k A L I : Type} [CommRing k] [CommRing A] [CommRing L] [Algebra k L] [Fintype I] (ψ : A →+* L) (D : Derivation k L L)
    (h : ∀ c, D (ψ c) = 0) (z : I → L) (f : MvPolynomial I A) : D (eval₂ ψ z f) = ∑ i, eval₂ ψ z (pderiv i f) * D (z i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [h]
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, eval₂_add, hp, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    congr 1
    rw [Finset.sum_eq_single i (fun b _ n => by rw [pderiv_X_of_ne n.symm, eval₂_zero, zero_mul, mul_zero]) (by simp), pderiv_X_self, eval₂_one, one_mul]

variable {σ : WittSubspaceNs8} {A : Type} [CommRing A] (P : ConvexMeasureNs1584 σ A) (β : Fin σ.q)

def polynomial_rings_iff_lem_218 {K : Type} [CommRing K] (φ : A →+* K) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) (s : K) : K := eval₂ φ x (P.u β) * s *
  (Matrix.of fun a b : Fin σ.r × Fin σ.n => ∑ m, eval₂ φ x (P.h β * pderiv m (P.ψ β b.1 (σ.S β b.1 b.2)) -
    P.ψ β b.1 (σ.S β b.1 b.2) * pderiv m (P.h β)) * s ^ 2 * w a m).det

theorem polynomial_rings_eq_lem_5846 {K K' : Type} [CommRing K] [CommRing K'] (g : K →+* K') (φ : A →+* K) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) (s : K) :
    g (polynomial_rings_iff_lem_218 P β φ x w s) = polynomial_rings_iff_lem_218 P β (g.comp φ) (g ∘ x) (fun a m => g (w a m)) (g s) := by
  rw [polynomial_rings_iff_lem_218, polynomial_rings_iff_lem_218, map_mul, map_mul, eval₂_comp_left, g.map_det]
  refine congrArg _ (congrArg _ (Matrix.ext fun a b => ?_))
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul g, map_pow, eval₂_comp_left]

theorem zmod_eq_lem_400 {K : Type} [Field K] (φ : A →+* K) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) :
    P.sum_eq_lem_32 φ β x w = polynomial_rings_iff_lem_218 P β φ x w (eval₂ φ x (P.h β))⁻¹ := by
  simp only [ConvexMeasureNs1584.sum_eq_lem_32, polynomial_rings_iff_lem_218, div_eq_mul_inv, inv_pow]

theorem matrix_det_eq_lem_358 {k L : Type} [CommRing k] [Field L] [Algebra k L] (ψ : A →+* L) (D : Fin σ.r × Fin σ.n → Derivation k L L) (h : ∀ a c, D a (ψ c) = 0)
    (z : Fin σ.N' → L) : P.sum_eq_lem_32 ψ β z (fun a m => D a (z m)) = eval₂ ψ z (P.u β) / eval₂ ψ z (P.h β) *
      (Matrix.of fun u v : Fin σ.r × Fin σ.n => D u (P.IsConvexMeasureExistsPred2 ψ β z v.1 (σ.S β v.1 v.2))).det := by
  refine congrArg _ (congrArg _ (Matrix.ext fun a b => ?_))
  simp only [Matrix.of_apply, ConvexMeasureNs1584.IsConvexMeasureExistsPred2, Derivation.leibniz_div, log_card_sum_le_lem ψ _ (h a), smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, eval₂_sub, eval₂_mul]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem pass {K K' : Type} [Field K] [Field K'] (φ : A →+* K) (φ' : A →+* K') (I : Ideal (CombinatoricsGraphNs8 σ.N' A))
    (v : Fin σ.N' ⊕ (Fin σ.r × Fin σ.n) × Fin σ.N' ⊕ Bool → K) (v' : Fin σ.N' ⊕ (Fin σ.r × Fin σ.n) × Fin σ.N' ⊕ Bool → K')
    (H : ∀ Q, eval₂ φ v Q = 0 → eval₂ φ' v' Q = 0) (m : Fin σ.N') (on : ∀ f ∈ I, eval₂ φ (v ∘ .inl) f = 0)
    (mkPlacedTensor : ∀ a, (fun i => v (.inr (.inl (a, i)))) ∈ tangent_2 I φ (v ∘ .inl)) (h1 : eval₂ φ (v ∘ .inl) (P.h β) * v (.inr (.inr true)) = 1)
    (h2 : v (.inl m) * P.sum_eq_lem_32 φ β (v ∘ .inl) (fun a i => v (.inr (.inl (a, i)))) * v (.inr (.inr false)) = 1) :
    ∃ x w, ArtinGaloisNs2186 I φ' x ∧ (∀ a, w a ∈ tangent_2 I φ' x) ∧ P.sum_eq_lem_32 φ' β x w ≠ 0 := by
  have linear_recurrence_eq_lem_486 := H (rename .inl (P.h β) * X (.inr (.inr true)) - 1) (by rw [eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, eval₂_one, h1, sub_self])
  rw [eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, eval₂_one, sub_eq_zero] at linear_recurrence_eq_lem_486
  have e : ∀ {K : Type} [Field K] (φ : A →+* K) (v : Fin σ.N' ⊕ (Fin σ.r × Fin σ.n) × Fin σ.N' ⊕ Bool → K), eval₂ φ (v ∘ .inl) (P.h β) * v (.inr (.inr true)) = 1 →
      eval₂ φ v (X (.inl m) * polynomial_rings_iff_lem_218 P β C (X ∘ .inl) (fun a i => X (.inr (.inl (a, i)))) (X (.inr (.inr true))) * X (.inr (.inr false)) - 1) =
        v (.inl m) * P.sum_eq_lem_32 φ β (v ∘ .inl) (fun a i => v (.inr (.inl (a, i)))) * v (.inr (.inr false)) - 1 := fun φ v h => by
    rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, eval₂_one, zmod_eq_lem_400, ← eq_inv_of_mul_eq_one_right h, ← coe_eval₂Hom, polynomial_rings_eq_lem_5846, eval₂Hom_comp_C]
    simp only [Function.comp_def, eval₂Hom_X']
  have linear_recurrence_eq_lem_500 := (e φ' v' linear_recurrence_eq_lem_486).symm.trans (H _ ((e φ v h1).trans (sub_eq_zero.2 h2)))
  have linear_recurrence_eq_lem_320 := mul_ne_zero_iff.1 (left_ne_zero_of_mul_eq_one (sub_eq_zero.1 linear_recurrence_eq_lem_500))
  refine ⟨_, _, ⟨fun z => linear_recurrence_eq_lem_320.1 (congrFun z m), fun f q => ?_⟩, fun a f q => ?_, linear_recurrence_eq_lem_320.2⟩
  · rw [← eval₂_rename]
    exact H _ ((eval₂_rename _ _ _ _).trans (on f q))
  · have := H (∑ i, rename .inl (pderiv i f) * X (.inr (.inl (a, i)))) (by
      simp only [eval₂_sum, eval₂_mul, eval₂_rename, eval₂_X]
      exact mkPlacedTensor a f q)
    simpa only [eval₂_sum, eval₂_mul, eval₂_rename, eval₂_X] using this

end ProjectiveVarieties.PolynomialRingsNs1048

namespace ProjectiveVarieties
open PolynomialRingsNs1048

theorem polynomial_rings_eq_lem_2590 : CoreArithmeticNs14 → WittSubspaceVanishingNs2 → IsPolynomialRingsEqPred1092 := by
  intro o _ k E L J _ _ _ _ _ _ _ _ _ N n d a b e r m p κ τ δ y A₀ G G₀ γ γ₀ l₀ S₀ x D ω _ poly_prop_of_coeff_lem_4 _ _ _ _ _ ga N' d' q e' q' l S G' P z pa
  have _ : CharZero k := (algebraMap k ℂ).charZero
  have kill : ∀ u c, D (.inr u) (algebraMap E L c) = 0 := fun u c => by
    rw [((o.val_fld_4424 k L).2.2 E).2 p τ δ poly_prop_of_coeff_lem_4.basis poly_prop_of_coeff_lem_4.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((ga.dual (.inr u) (.inl i)).trans (ite_eq_right Sum.inr_ne_inl))
  have matrixLinearDef_936 : ∀ j, aeval z (G' j) = 0 := fun j => (pa.generic.2 _ _ (pa.lin_indep_exists_lem.1 j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩
  have on : ∀ {A : Type} [CommRing A] (ψ : A →+* L) (F : Fin q' → CombinatoricsGraphNs8 N' A), (∀ j, eval₂ ψ z (F j) = 0) → ∀ f ∈ gen F, eval₂ ψ z f = 0 := fun ψ F h =>
    show gen F ≤ RingHom.ker (eval₂Hom ψ z) from Ideal.span_le.2 (Set.range_subset_iff.2 h)
  obtain ⟨β, -⟩ := pa.cover L (algebraMap E L) z ⟨pa.generic.1, on _ G' matrixLinearDef_936⟩
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 pa.generic.1
  obtain ⟨h0, -, hω, -⟩ := pa.val β
  obtain ⟨T, artinGaloisDef_540, hT⟩ := mvpoly_poly_eq_zero_of_inj_lem (E := E) (Sum.elim z (Sum.elim (fun c : (Fin r × Fin n) × Fin N' => D (.inr c.1) (z c.2)) fun c : Bool =>
    cond c (aeval z (P.h β))⁻¹ (z i₀ * ω)⁻¹))
  refine ⟨T, artinGaloisDef_540, fun A _ _ _ G₁ P₁ _ h_step_hyp_38604 _ _ _ h_le_hyp_10430 coreArithmeticDef_660 φ => ?_⟩
  subst h_le_hyp_10430 coreArithmeticDef_660
  obtain ⟨w, hw⟩ := hT A (A.val : A →+* E) Subtype.val_injective (fun c h => ⟨⟨c, h_step_hyp_38604 h⟩, rfl⟩) ℂ (φ : A →+* ℂ)
  simp only [ConvexMeasureNs1584.complexAnalyticDef_134, ConvexMeasureNs1584.IsConvexMeasureExistsPred2, complexAnalyticDef_134, aeval_def, eval₂_map] at matrixLinearDef_936 h0 hω hw
  have z0 := on _ G₁ matrixLinearDef_936
  have polynomial_rings_eq_lem_3802 : ∀ u c, D (.inr u) (((algebraMap E L).comp (A.val : A →+* E)) c) = 0 := fun u c => kill u _
  obtain ⟨x', w', h⟩ := PolynomialRingsNs1048.pass P₁ β _ _ (gen G₁) _ w hw i₀ z0 (fun u f q => (log_card_sum_le_lem _ (D (.inr u)) (polynomial_rings_eq_lem_3802 u) z f).symm.trans (by rw [z0 f q, map_zero]))
    (mul_inv_cancel₀ h0) ((congrArg (z i₀ * · * (z i₀ * ω)⁻¹) ((matrix_det_eq_lem_358 P₁ β _ (fun u => D (.inr u)) polynomial_rings_eq_lem_3802 z).trans hω)).trans
      (mul_inv_cancel₀ (mul_ne_zero hi ga.ne)))
  exact ⟨x', β, w', h⟩

end ProjectiveVarieties
