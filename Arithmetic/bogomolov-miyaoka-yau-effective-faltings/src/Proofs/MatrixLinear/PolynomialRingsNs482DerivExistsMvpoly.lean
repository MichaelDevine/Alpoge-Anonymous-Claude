import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.WittSubspaceNs1084PolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs834CoeffEqMvpoly
import Proofs.MatrixLinear.PolynomialRingsNs1664IdealDerivMem

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482
open WittSubspaceNs1084 MatrixLinearNs834 PolynomialRingsNs1664



private theorem deriv_exists_of_mvpoly_poly_lem_8 {L : Type} [Field L] {δ : ℕ} {G : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsSmoothForm G) (k : Fin 3) (x : Fin 3 → L) (hk : x k = 1) (hx : eval x G = 0) :
    ∃ j ≠ k, eval x (pderiv j G) ≠ 0 := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have h := congrArg (eval x) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul, hx, smul_zero] at h
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [coeff_ne_zero_of_val_lem j hj, mul_zero]) (by simp), hk, one_mul] at h
  have h0 := polynomial_rings_eq_of_mvpoly_poly_lem_560 L (RingHom.id L) x hx fun i => by
    by_cases hi : i = k
    · subst hi; exact h
    · exact coeff_ne_zero_of_val_lem i hi
  have := congrFun h0 k
  simp [hk] at this

private theorem artin_galois_mem_lem_1300 {L K : Type} [Field L] [Field K] [Algebra L K] (R : Subalgebra L K)
    [IsIntegrallyClosed R] {x : K} (a b : R) (hx : x = a / b) (hint : IsIntegral R x) : x ∈ R := by
  have hinj : Function.Injective (Algebra.ofId R K) := Subtype.val_injective
  set φ := IsFractionRing.liftAlgHom (K := FractionRing R) hinj
  have hφ : ∀ r : R, φ (algebraMap R (FractionRing R) r) = r := fun r => by simp [φ]
  have hy : φ (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) = x := by
    rw [map_div₀, hφ, hφ, hx]
  rw [← hy] at hint
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing R)).1 inferInstance
    ((isIntegral_algHom_iff φ φ.toRingHom.injective).1 hint)
  rw [← hy, ← hr, hφ]; exact r.2

private theorem matrix_linear_prop_lem_2276 {L K : Type} [Field L] [Field K] [Algebra L K] (A R₁ R₂ : Subalgebra L K)
    (h₁ : A ≤ R₁) (h₂ : A ≤ R₂) (h : R₁ ⊓ R₂ ≤ A) [IsIntegrallyClosed R₁] [IsIntegrallyClosed R₂] :
    IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  have hinj : Function.Injective (Algebra.ofId A K) := Subtype.val_injective
  set φ := IsFractionRing.liftAlgHom (K := FractionRing A) hinj
  have hφ : ∀ r : A, φ (algebraMap A (FractionRing A) r) = r := fun r => by simp [φ]
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have hb : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have h_step_hyp_50392 : ((b : A) : K) ≠ 0 := fun h0 => hb (Subtype.ext h0)
  have hx' : φ x = (a : K) / ((b : A) : K) := by
    rw [eq_div_iff h_step_hyp_50392]
    have := congrArg φ hab
    rwa [map_mul, hφ, hφ] at this
  have hint : IsIntegral A (φ x) := (isIntegral_algHom_iff φ φ.toRingHom.injective).2 hx
  have hmem : ∀ (R : Subalgebra L K) [IsIntegrallyClosed R], A ≤ R → φ x ∈ R := fun R _ hR => by
    let : Algebra A R := (Subalgebra.inclusion hR).toAlgebra
    have : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact artin_galois_mem_lem_1300 R (Subalgebra.inclusion hR a) (Subalgebra.inclusion hR b) hx' hint.tower_top
  have hA : φ x ∈ A := h ⟨hmem R₁ h₁, hmem R₂ h₂⟩
  refine ⟨⟨φ x, hA⟩, φ.toRingHom.injective ?_⟩
  change φ _ = φ x
  rw [hφ]

private theorem lin_indep_prop_lem_68 {R : Type} [Field R] (N : ℕ) (f : ℕ → R⸨X⸩)
    (hf : ∀ j, Genus.CoreArithmeticEchelonNs2 (N + j) (f j)) :
    @LinearIndependent ℕ R R⸨X⸩ f _ _ Algebra.toModule := by
  classical
  let : Module R R⸨X⸩ := Algebra.toModule
  have key : ∀ (r : R) (y : R⸨X⸩) (n : ℤ), (algebraMap R R⸨X⸩ r * y).coeff n = r * y.coeff n := fun r y n => by
    have hC : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
      rw [HahnSeries.algebraMap_apply']
      simp
    rw [hC, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra coeff_ne_zero_of_val_lem
  set t := s.filter fun j => g j ≠ 0
  have ht : t.Nonempty := ⟨i, by simp [t, hi, coeff_ne_zero_of_val_lem]⟩
  have hm : t.max' ht ∈ t := t.max'_mem ht
  simp only [Algebra.smul_def] at hg
  have hc := congrArg (fun y : R⸨X⸩ => y.coeff (-((N + t.max' ht : ℕ) : ℤ))) hg
  simp only [HahnSeries.coeff_sum, key, HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single (t.max' ht), (hf _).1, mul_one] at hc
  · exact (Finset.mem_filter.1 hm).2 hc
  · intro j hj hjm
    by_cases h_ne_zero_hyp_298 : g j = 0
    · simp [h_ne_zero_hyp_298]
    · have h_step_hyp_17044 : j ∈ t := Finset.mem_filter.2 ⟨hj, h_ne_zero_hyp_298⟩
      have hlt : j < t.max' ht := lt_of_le_of_ne (t.le_max' j h_step_hyp_17044) hjm
      rw [(hf j).2 _ (by push_cast; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_filter.1 hm).1 h


theorem matrix_linear_eq_lem_6848 : IsCoreArithmeticEqPred92 := by
  intro cells matrixLinearDef_486 h_step_hyp_41364 pm δ L _ G X hpos
  obtain ⟨hG, polynomial_rings_eq_of_mvpoly_poly_lem_560, h_step_hyp_18768, h_step_hyp_61424, hX1, ρ, h_step_hyp_47926⟩ := id hpos
  have hmem : ∀ y, y ∈ lin_indep_eq_lem X ↔ LinearRecurrenceNs X y := ((matrixLinearDef_486 δ L G hG).2 _ X ρ h_step_hyp_47926).1
  have hc : ∀ i, (X i).coeff 0 = (![0, 1, 0] : Fin 3 → L) i := fun i => (h_step_hyp_47926.2.1 i).1
  have hreg : ∀ y, y ∈ lin_indep_eq_lem X ↔
      (∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H := fun y => by
    rw [hmem, polynomial_rings_iff_of_coeff_lem X y (by simpa using hc 0) (by simpa using hc 1) (by simpa using hc 2)]
  have h_ne_zero_hyp_112 : X 0 ≠ 0 := by
    rw [h_step_hyp_61424]; exact HahnSeries.single_ne_zero one_ne_zero
  have hψ : ∀ k, X k ≠ 0 → aeval (fun i => X i * (X k)⁻¹) G = 0 := fun k hk => by
    have := polynomial_rings_eq_of_mvpoly_poly_lem_662 hG (X k)⁻¹ X
    simp only [mul_comm _ (X k)⁻¹] at this ⊢
    rw [this, h_step_hyp_47926.1, mul_zero]
  have hnorm : ∀ k, X k ≠ 0 → IsAlgClosed L →
      IsIntegrallyClosed (Algebra.adjoin L (Set.range fun i => X i * (X k)⁻¹)) := fun k hk _ =>
    matrix_linear_prop_of_mvpoly_poly_lem_144 _ k G (mul_inv_cancel₀ hk) (hψ k hk)
      (deriv_exists_of_mvpoly_poly_lem_8 hG polynomial_rings_eq_of_mvpoly_poly_lem_560 k)
  have matrixLinearDef_1304 : ∀ y, X 2 = 0 →
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H :=
    fun y h => ⟨1, 0, isHomogeneous_zero _ _ _, by simp [h]⟩
  by_cases h2 : X 2 = 0
  · have heq : lin_indep_eq_lem X = Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) := by
      ext y; rw [hreg, submodule_iff_lem X 0 h_ne_zero_hyp_112]; exact ⟨fun h => h.1, fun h => ⟨h, matrixLinearDef_1304 y h2⟩⟩
    refine ⟨fun hL => heq ▸ hnorm 0 h_ne_zero_hyp_112 hL, (X 0)⁻¹, inv_ne_zero h_ne_zero_hyp_112, fun i => ?_⟩
    rw [heq, submodule_iff_lem X 0 h_ne_zero_hyp_112]
    exact ⟨1, MvPolynomial.X i, isHomogeneous_X _ _, by field_simp [h_ne_zero_hyp_112]; simp⟩
  · have hle₁ : lin_indep_eq_lem X ≤ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) := fun y hy => by
      rw [hreg] at hy; rw [submodule_iff_lem X 0 h_ne_zero_hyp_112]; exact hy.1
    have hle₂ : lin_indep_eq_lem X ≤ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) := fun y hy => by
      rw [hreg] at hy; rw [submodule_iff_lem X 2 h2]; exact hy.2
    have hinf : ∀ y, y ∈ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) →
        y ∈ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) → y ∈ lin_indep_eq_lem X := fun y h₁ h₂ => by
      rw [submodule_iff_lem X 0 h_ne_zero_hyp_112] at h₁; rw [submodule_iff_lem X 2 h2] at h₂; exact (hreg y).2 ⟨h₁, h₂⟩
    refine ⟨fun hL => ?_, ?_⟩
    · have := hnorm 0 h_ne_zero_hyp_112 hL
      have := hnorm 2 h2 hL
      exact matrix_linear_prop_lem_2276 _ _ _ hle₁ hle₂ fun y hy => hinf y hy.1 hy.2
    · obtain ⟨D, hD, h_step_hyp_41116⟩ := pm δ L G X hpos
      have h_step_hyp_666 : (fun i => (X i).map (RingHom.id L)) = X := by
        funext i; ext n; simp [HahnSeries.map_coeff]
      have h_step_hyp_42666 : D.map (RingHom.id L) = D := by
        cases D; simp only [Genus.CoreArithmeticNs2430.map, Genus.CoreArithmeticNs2430.mk.injEq, true_and]; funext j; ext n; simp [HahnSeries.map_coeff]
      have h_eq_hyp_6194 : D.ring = lin_indep_eq_lem X := by
        have := h_step_hyp_41116 L (RingHom.id L); rwa [h_step_hyp_42666, h_step_hyp_666] at this
      have hmonic := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 L (genus δ) D hD).2.1
      have sumDef_588 : ∀ j, D.f (2 * genus δ + j) ∈ lin_indep_eq_lem X := fun j => by
        rw [← h_eq_hyp_6194]; exact Algebra.subset_adjoin ⟨_, rfl⟩
      obtain ⟨c, hc0, h_subset_hyp_160⟩ := matrix_linear_exists_of_mvpoly_poly_lem_70 δ G X hG h_step_hyp_18768 h_step_hyp_47926.1 h_ne_zero_hyp_112 (by rw [hX1]) h2
        (fun j => D.f (2 * genus δ + j))
        (lin_indep_prop_lem_68 (2 * genus δ) _ fun j => hmonic _ (Nat.le_add_right _ _))
        (fun j => hle₁ (sumDef_588 j)) (fun j => hle₂ (sumDef_588 j))
      exact ⟨c, hc0, fun i => hinf _ (h_subset_hyp_160 i).1 (h_subset_hyp_160 i).2⟩


end Arithmetic2.MilnorWood.PolynomialRingsNs482
