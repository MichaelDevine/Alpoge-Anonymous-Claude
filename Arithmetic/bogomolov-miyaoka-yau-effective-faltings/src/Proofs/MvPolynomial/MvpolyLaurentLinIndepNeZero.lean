import Proofs.General.AuxLemmas912
import Proofs.MvPolynomial.MvpolyLaurentAlgHomEq2
import Proofs.MvPolynomial.MvpolyPolyMatrixEq46
import Proofs.Derivation.DerivationMvpolySubmoduleMem5

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513
open AuxNs6103 MvpolyPolyNs27 aux_sym_7744



private theorem mvpoly_ne_zero_lem_16 {L : Type} [Field L] {δ : ℕ} {G : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ)
    (aux_sym_4595 : mvpolyDef_82 G) (k : Fin 3) (x : Fin 3 → L) (hk : x k = 1) (hx : eval x G = 0) :
    ∃ j ≠ k, eval x (pderiv j G) ≠ 0 := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have h := congrArg (eval x) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul, hx, smul_zero] at h
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [aux_sym_8036 j hj, mul_zero]) (by simp), hk, one_mul] at h
  have h0 := aux_sym_4595 L (RingHom.id L) x hx fun i => by
    by_cases hi : i = k
    · subst hi; exact h
    · exact aux_sym_8036 i hi
  have := congrFun h0 k
  simp [hk] at this

private theorem aux_sym_10156 {L K : Type} [Field L] [Field K] [Algebra L K] (R : Subalgebra L K)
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

private theorem of_subalgebra_lem_52 {L K : Type} [Field L] [Field K] [Algebra L K] (A R₁ R₂ : Subalgebra L K)
    (h₁ : A ≤ R₁) (h₂ : A ≤ R₂) (h : R₁ ⊓ R₂ ≤ A) [IsIntegrallyClosed R₁] [IsIntegrallyClosed R₂] :
    IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  have hinj : Function.Injective (Algebra.ofId A K) := Subtype.val_injective
  set φ := IsFractionRing.liftAlgHom (K := FractionRing A) hinj
  have hφ : ∀ r : A, φ (algebraMap A (FractionRing A) r) = r := fun r => by simp [φ]
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have hb : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have h_step_44602 : ((b : A) : K) ≠ 0 := fun h0 => hb (Subtype.ext h0)
  have hx' : φ x = (a : K) / ((b : A) : K) := by
    rw [eq_div_iff h_step_44602]
    have := congrArg φ hab
    rwa [map_mul, hφ, hφ] at this
  have hint : IsIntegral A (φ x) := (isIntegral_algHom_iff φ φ.toRingHom.injective).2 hx
  have hmem : ∀ (R : Subalgebra L K) [IsIntegrallyClosed R], A ≤ R → φ x ∈ R := fun R _ hR => by
    let : Algebra A R := (Subalgebra.inclusion hR).toAlgebra
    have : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact aux_sym_10156 R (Subalgebra.inclusion hR a) (Subalgebra.inclusion hR b) hx' hint.tower_top
  have hA : φ x ∈ A := h ⟨hmem R₁ h₁, hmem R₂ h₂⟩
  refine ⟨⟨φ x, hA⟩, φ.toRingHom.injective ?_⟩
  change φ _ = φ x
  rw [hφ]

private theorem laurent_lin_indep_lem {R : Type} [Field R] (N : ℕ) (f : ℕ → R⸨X⸩)
    (hf : ∀ j, AuxNs3968.AuxNs2916 (N + j) (f j)) :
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
  by_contra aux_sym_8036
  set t := s.filter fun j => g j ≠ 0
  have ht : t.Nonempty := ⟨i, by simp [t, hi, aux_sym_8036]⟩
  have hm : t.max' ht ∈ t := t.max'_mem ht
  simp only [Algebra.smul_def] at hg
  have hc := congrArg (fun y : R⸨X⸩ => y.coeff (-((N + t.max' ht : ℕ) : ℤ))) hg
  simp only [HahnSeries.coeff_sum, key, HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single (t.max' ht), (hf _).1, mul_one] at hc
  · exact (Finset.mem_filter.1 hm).2 hc
  · intro j hj hjm
    by_cases h_step_9107 : g j = 0
    · simp [h_step_9107]
    · have h_step_15035 : j ∈ t := Finset.mem_filter.2 ⟨hj, h_step_9107⟩
      have hlt : j < t.max' ht := lt_of_le_of_ne (t.le_max' j h_step_15035) hjm
      rw [(hf j).2 _ (by push_cast; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_filter.1 hm).1 h


theorem aux_lem_16055 : auxDef_613 := by
  intro cells aux_sym_3452 h_step_36514 pm δ L _ G X hpos
  obtain ⟨hG, aux_sym_4595, h_step_16576, h_step_54353, hX1, ρ, h_step_42392⟩ := id hpos
  have hmem : ∀ y, y ∈ aux_decl_46 X ↔ AuxNs19 X y := ((aux_sym_3452 δ L G hG).2 _ X ρ h_step_42392).1
  have hc : ∀ i, (X i).coeff 0 = (![0, 1, 0] : Fin 3 → L) i := fun i => (h_step_42392.2.1 i).1
  have hreg : ∀ y, y ∈ aux_decl_46 X ↔
      (∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H := fun y => by
    rw [hmem, aux_iff_lem_7 X y (by simpa using hc 0) (by simpa using hc 1) (by simpa using hc 2)]
  have h_step_3695 : X 0 ≠ 0 := by
    rw [h_step_54353]; exact HahnSeries.single_ne_zero one_ne_zero
  have hψ : ∀ k, X k ≠ 0 → aeval (fun i => X i * (X k)⁻¹) G = 0 := fun k hk => by
    have := aeval_eq_of_mvpoly_lem_114 hG (X k)⁻¹ X
    simp only [mul_comm _ (X k)⁻¹] at this ⊢
    rw [this, h_step_42392.1, mul_zero]
  have hnorm : ∀ k, X k ≠ 0 → IsAlgClosed L →
      IsIntegrallyClosed (Algebra.adjoin L (Set.range fun i => X i * (X k)⁻¹)) := fun k hk _ =>
    of_mvpoly_aeval_lem_9 _ k G (mul_inv_cancel₀ hk) (hψ k hk)
      (mvpoly_ne_zero_lem_16 hG aux_sym_4595 k)
  have aux_sym_8846 : ∀ y, X 2 = 0 →
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H :=
    fun y h => ⟨1, 0, isHomogeneous_zero _ _ _, by simp [h]⟩
  by_cases h2 : X 2 = 0
  · have heq : aux_decl_46 X = Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) := by
      ext y; rw [hreg, aux_iff_lem_39 X 0 h_step_3695]; exact ⟨fun h => h.1, fun h => ⟨h, aux_sym_8846 y h2⟩⟩
    refine ⟨fun hL => heq ▸ hnorm 0 h_step_3695 hL, (X 0)⁻¹, inv_ne_zero h_step_3695, fun i => ?_⟩
    rw [heq, aux_iff_lem_39 X 0 h_step_3695]
    exact ⟨1, MvPolynomial.X i, isHomogeneous_X _ _, by field_simp [h_step_3695]; simp⟩
  · have hle₁ : aux_decl_46 X ≤ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) := fun y hy => by
      rw [hreg] at hy; rw [aux_iff_lem_39 X 0 h_step_3695]; exact hy.1
    have hle₂ : aux_decl_46 X ≤ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) := fun y hy => by
      rw [hreg] at hy; rw [aux_iff_lem_39 X 2 h2]; exact hy.2
    have hinf : ∀ y, y ∈ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) →
        y ∈ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) → y ∈ aux_decl_46 X := fun y h₁ h₂ => by
      rw [aux_iff_lem_39 X 0 h_step_3695] at h₁; rw [aux_iff_lem_39 X 2 h2] at h₂; exact (hreg y).2 ⟨h₁, h₂⟩
    refine ⟨fun hL => ?_, ?_⟩
    · have := hnorm 0 h_step_3695 hL
      have := hnorm 2 h2 hL
      exact of_subalgebra_lem_52 _ _ _ hle₁ hle₂ fun y hy => hinf y hy.1 hy.2
    · obtain ⟨D, hD, h_step_36303⟩ := pm δ L G X hpos
      have h_step_542 : (fun i => (X i).map (RingHom.id L)) = X := by
        funext i; ext n; simp [HahnSeries.map_coeff]
      have h_step_37667 : D.map (RingHom.id L) = D := by
        cases D; simp only [AuxNs3968.AuxStruct209.map, AuxNs3968.AuxStruct209.mk.injEq, true_and]; funext j; ext n; simp [HahnSeries.map_coeff]
      have h_step_35653 : D.ring = aux_decl_46 X := by
        have := h_step_36303 L (RingHom.id L); rwa [h_step_37667, h_step_542] at this
      have hmonic := (cells.aux_sym_10313.aux_sym_9134 L (aux_sym_2928 δ) D hD).2.1
      have aux_sym_9871 : ∀ j, D.f (2 * aux_sym_2928 δ + j) ∈ aux_decl_46 X := fun j => by
        rw [← h_step_35653]; exact Algebra.subset_adjoin ⟨_, rfl⟩
      obtain ⟨c, hc0, h_step_31711⟩ := ne_zero_of_mvpoly_lin_indep_lem δ G X hG h_step_16576 h_step_42392.1 h_step_3695 (by rw [hX1]) h2
        (fun j => D.f (2 * aux_sym_2928 δ + j))
        (laurent_lin_indep_lem (2 * aux_sym_2928 δ) _ fun j => hmonic _ (Nat.le_add_right _ _))
        (fun j => hle₁ (aux_sym_9871 j)) (fun j => hle₂ (aux_sym_9871 j))
      exact ⟨c, hc0, fun i => hinf _ (h_step_31711 i).1 (h_step_31711 i).2⟩


end aux_sym_5167.aux_sym_7962.AuxNs1513
