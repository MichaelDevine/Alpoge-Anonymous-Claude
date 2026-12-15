module
public import Proofs.ArtinGalois.ArtinGaloisNs2570ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2570IdealPrimeMem
public import Proofs.CoreArithmetic.ArtinGaloisNs2570CoreArithmeticEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Nat

namespace ArtinGaloisNs2570

theorem val_iff_lem_10 {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : IsAbovePlace w w') (c : L) :
    w'.valuation L' (algebraMap L L' c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [← not_lt, ← not_lt, (w'.valuation L').one_lt_val_iff ((map_ne_zero _).2 hc),
    (w.valuation L).one_lt_val_iff hc, ← map_inv₀]
  exact not_congr (h c⁻¹)

theorem artin_galois_prop_of_prime_spectrum_lem_4 {L L₂ L₃ : Type} [Field L] [NumberField L] [Field L₂] [NumberField L₂]
    [Field L₃] [NumberField L₃] (f : L →+* L₂) (f' : L₂ →+* L₃) {w : HeightOneSpectrum (𝓞 L)}
    {w₂ : HeightOneSpectrum (𝓞 L₂)} {w₃ : HeightOneSpectrum (𝓞 L₃)}
    (h : @IsAbovePlace L L₂ _ _ _ _ f.toAlgebra w w₂)
    (h' : @IsAbovePlace L₂ L₃ _ _ _ _ f'.toAlgebra w₂ w₃) :
    @IsAbovePlace L L₃ _ _ _ _ (f'.comp f).toAlgebra w w₃ :=
  fun c => (h' (f c)).trans (h c)

theorem artin_galois_mem_lem_1300 {K : Type} [Field K] (V : Subring K) (hV : ∀ x : K, x ∈ V ∨ x⁻¹ ∈ V)
    {S : Set K} (hS : S ⊆ V) {y : K} (hy : IsIntegral (Algebra.adjoin ℤ S) y) : y ∈ V := by
  let V' : ValuationSubring K := { V with mem_or_inv_mem' := hV }
  have hle : (Algebra.adjoin ℤ S).toSubring ≤ V'.toSubring := fun s hs =>
    Algebra.adjoin_le (S := subalgebraOfSubring V) hS hs
  obtain ⟨p, hp, hpy⟩ := hy
  have hyV : IsIntegral V' y :=
    ⟨p.map (Subring.inclusion hle), hp.map _, by rw [Polynomial.eval₂_map]; exact hpy⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyV
  exact core_arithmetic_eq_lem_15176 ▸ v.2

variable {g M : ℕ} (hM : 0 < M) {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)

theorem artin_galois_eq_lem_6962 :
    IntermediateField.adjoin L (Set.range (IsDiffMatrixMatrixEventuallyPred hM ρ)) = ⊤ := by
  apply IntermediateField.lift_injective (mvpolyPolyDef_804 hM ρ)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem schemes_curves_eq_of_mvpoly_poly_lem_14 (hρ : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0) :
    IsDiffMatrixMatrixEventuallyPred hM ρ (IsMatrixLinearLtPred38 hM) = 1 :=
  Subtype.ext (div_self hρ)

theorem padic_val_dvd_of_prime_lem {l δ : ℕ} (hl : l.Prime) (hδ : l ≤ δ) (g : ℕ) :
    (l ^ (2 * padicValNat l δ ! + 4)) ^ g ∣ δ ! ^ (6 * g) := by
  haveI := Fact.mk hl
  have core_arithmetic_eq_lem_15176 : 1 ≤ padicValNat l δ ! :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero δ) (Nat.dvd_factorial hl.pos hδ)
  have h₁ : (l ^ (2 * padicValNat l δ ! + 4)) ^ g ∣ l ^ (padicValNat l δ ! * (6 * g)) := by
    rw [← pow_mul]
    exact pow_dvd_pow l (by nlinarith)
  have h₂ : l ^ (padicValNat l δ ! * (6 * g)) ∣ δ ! ^ (6 * g) := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd pow_padicValNat_dvd _
  exact h₁.trans h₂

end ArtinGaloisNs2570

open ArtinGaloisNs2570 in
theorem artin_galois_eq_lem_2168 (h_le_hyp_5486 : IsArtinGaloisMemPred56) : ArtinGaloisNs2570 := by
  have h_step_hyp_4060 := artin_galois_eq_lem_3522
  have h_le_hyp_1434 := artin_galois_eq_lem_4266
  intro h_step_hyp_45946 hUp h_step_hyp_36928 h_step_hyp_60278 g M hM L _ _ F _ _ ρ δ hρ IsPolyCoeffNatDegLePred6 halg ⟨x, hx⟩ w
  obtain ⟨L₂, _, _, _, K₂, _, _, _, _, _, _, w₂, a, hw₂, htop, ha, hx₀, hind, hint⟩ :=
    h_step_hyp_45946 L (mvpolyPolyDef_804 hM ρ) g (CoreArithmeticNs3768 g M) (IsDiffMatrixMatrixEventuallyPred hM ρ) (IsMatrixLinearLtPred38 hM) x w
      (artin_galois_eq_lem_6962 hM ρ) (schemes_curves_eq_of_mvpoly_poly_lem_14 hM ρ hρ) hx
  obtain ⟨hfin, hle⟩ := IsPolyCoeffNatDegLePred6 L₂ K₂ a htop hind
  have : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  have hsq : (algebraMap L₂ K₂).comp (algebraMap L L₂) =
      (algebraMap (mvpolyPolyDef_804 hM ρ) K₂).comp (algebraMap L (mvpolyPolyDef_804 hM ρ)) := by
    rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have hreg := h_step_hyp_4060 L (mvpolyPolyDef_804 hM ρ) L₂ K₂ (algebraMap _ K₂) halg hsq htop
  obtain ⟨l, hl, h_log_height_eq_hyp_10⟩ := ideal_prime_mem_of_prime_spectrum_lem w₂
  obtain ⟨r, hr0, hr, hD⟩ : ∃ r : ℕ, r ≠ 0 ∧ r ^ g ∣ δ ! ^ (6 * g) ∧ ¬IsPrimeSpectrumPropPred28 K₂ w₂
      (fun L₃ K₃ _ _ _ _ _ w₃ => ¬∃ (u₀ : Fin g → L₃) (O : Subalgebra (𝓞 L₃) K₃),
        (∀ i, w₃.valuation L₃ (u₀ i) ≤ 1) ∧ IsChart w₃ O fun i =>
          (algebraMap K₂ K₃ (mvpolyPolyDef_894 hM ρ (a i.succ) / mvpolyPolyDef_894 hM ρ (a 0)) -
            algebraMap L₃ K₃ (u₀ i)) / (r : K₃)) := by
    rcases lt_or_ge δ l with hδ | hδ
    · exact ⟨1, one_ne_zero, by simp, h_step_hyp_36928 L₂ K₂ g δ l w₂ _ hl h_log_height_eq_hyp_10 hδ hreg hind hfin hle⟩
    · exact ⟨_, pow_ne_zero _ hl.ne_zero, padic_val_dvd_of_prime_lem hl hδ g,
        h_step_hyp_60278 L₂ K₂ g δ l w₂ _ hl h_log_height_eq_hyp_10 trivial hreg hind hfin hle⟩
  by_contra hgoal
  apply hD
  intro L₃ K₃ _ _ _ _ _ _ w₃ hcomp h_step_hyp_28640 hP
  obtain ⟨u₀, O, h_ne_zero_hyp_810, hO⟩ := hP
  apply hgoal
  letI : Algebra L L₃ := ((algebraMap L₂ L₃).comp (algebraMap L L₂)).toAlgebra
  have hw₃ : IsAbovePlace w w₃ := artin_galois_prop_of_prime_spectrum_lem_4 (algebraMap L L₂) (algebraMap L₂ L₃) hw₂ h_step_hyp_28640
  obtain ⟨L₁, _, _, a₁, hL₁⟩ := h_le_hyp_1434 L L₃ w w₃ hw₃
  refine ⟨L₁, inferInstance, inferInstance, a₁, ?_⟩
  intro L' K' _ _ _ _ _ b h_eq_hyp_3254 j hj w' hw'
  have h_step_hyp_15650 : j = b.comp a₁ := RingHom.ext fun t =>
    (algebraMap L' K').injective (RingHom.congr_fun (hj.trans h_eq_hyp_3254.1) t)
  subst h_step_hyp_15650
  obtain ⟨β, hβ, h_mem_hyp_2432⟩ := hL₁ L' b w' hw'
  have : FiniteDimensional L L₃ := Module.Finite.of_restrictScalars_finite ℚ L L₃
  have hpq : (algebraMap L₃ K₃).comp (algebraMap L L₃) =
      ((algebraMap K₂ K₃).comp (algebraMap (mvpolyPolyDef_804 hM ρ) K₂)).comp
        (algebraMap L (mvpolyPolyDef_804 hM ρ)) := by
    ext t
    have h1 := RingHom.congr_fun hcomp.1 (algebraMap L L₂ t)
    have h2 := RingHom.congr_fun hsq t
    simp only [RingHom.comp_apply] at h1 h2 ⊢
    show algebraMap L₃ K₃ (algebraMap L₂ L₃ (algebraMap L L₂ t)) = _
    rw [← h1, h2]
  have hT₀ : ∀ e : L₂, algebraMap L₂ K₂ e ∈ (Subfield.closure (Set.range (algebraMap L₃ K₃) ∪
      Set.range ((algebraMap K₂ K₃).comp (algebraMap (mvpolyPolyDef_804 hM ρ) K₂)))).comap
        (algebraMap K₂ K₃) := fun e => by
    rw [Subfield.mem_comap, ← RingHom.comp_apply, hcomp.1, RingHom.comp_apply]
    exact Subfield.subset_closure (Or.inl ⟨_, rfl⟩)
  have hgen : IntermediateField.adjoin L₂ (Set.range (algebraMap (mvpolyPolyDef_804 hM ρ) K₂)) ≤
      Subfield.toIntermediateField _ hT₀ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨θ, rfl⟩
    exact Subfield.subset_closure (Or.inr ⟨θ, rfl⟩)
  have h_mem_hyp_2968 : Subfield.closure (Set.range (algebraMap L₃ K₃) ∪
      Set.range ((algebraMap K₂ K₃).comp (algebraMap (mvpolyPolyDef_804 hM ρ) K₂))) = ⊤ := by
    rw [eq_top_iff, ← hcomp.2.2, Subfield.closure_le]
    rintro _ (⟨t, rfl⟩ | ⟨y, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨t, rfl⟩)
    · exact hgen (by rw [htop]; trivial)
  obtain ⟨κ, h_log_hyp_244, h_step_hyp_31548, h_step_hyp_52656⟩ := h_le_hyp_5486 L (mvpolyPolyDef_804 hM ρ) L₃ K₃ L' K' (algebraMap L₃ K₃)
    ((algebraMap K₂ K₃).comp (algebraMap _ K₂)) (b.comp a₁) (algebraMap L' K') (algebraMap _ K') β
    halg hpq h_mem_hyp_2968 h_eq_hyp_3254 hβ
    (by letI := β.toAlgebra; exact Module.Finite.of_restrictScalars_finite ℚ L₃ L')
  letI : Algebra L₃ L' := β.toAlgebra
  letI : Algebra K₃ K' := κ.toAlgebra
  obtain ⟨O', h_eq_hyp_4800, h_step_hyp_1184⟩ := hUp L₃ K₃ g w₃ O _ hO L' K' w' h_step_hyp_52656 h_mem_hyp_2432
  have matrixLinearDef_1242 : ∀ j, (mvpolyPolyDef_894 hM ρ (fun c => β (algebraMap L₂ L₃ (a j c))) : K') =
      κ (algebraMap K₂ K₃ (mvpolyPolyDef_894 hM ρ (a j))) := by
    intro j
    simp only [mvpolyPolyDef_894, map_sum, map_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    · have h1 := RingHom.congr_fun h_step_hyp_31548 (algebraMap L₂ L₃ (a j c))
      have h2 := RingHom.congr_fun hcomp.1 (a j c)
      simp only [RingHom.comp_apply] at h1 h2
      rw [h2, h1]
    · exact (RingHom.congr_fun h_log_hyp_244 (IsDiffMatrixMatrixEventuallyPred hM ρ c)).symm
  have : CharZero K₃ := charZero_of_injective_algebraMap (algebraMap L₃ K₃).injective
  have hV : ∀ y : K₂, y ∈ O.toSubring.comap (algebraMap K₂ K₃) ∨
      y⁻¹ ∈ O.toSubring.comap (algebraMap K₂ K₃) := fun y => by
    simp only [Subring.mem_comap, map_inv₀]
    exact hO.smooth.1 _
  have h_mem_hyp_4116 : {t | ∃ e : L₂, w₂.valuation L₂ e ≤ 1 ∧ t = algebraMap L₂ K₂ e} ∪
      Set.range (fun j : Fin g => mvpolyPolyDef_894 hM ρ (a j.succ) / mvpolyPolyDef_894 hM ρ (a 0)) ⊆
        O.toSubring.comap (algebraMap K₂ K₃) := by
    rintro _ (⟨e, he, rfl⟩ | ⟨i, rfl⟩)
    · show algebraMap K₂ K₃ (algebraMap L₂ K₂ e) ∈ O
      rw [← RingHom.comp_apply, hcomp.1, RingHom.comp_apply]
      exact (hO.above _).2 ((val_iff_lem_10 h_step_hyp_28640 e).2 he)
    · show algebraMap K₂ K₃ (mvpolyPolyDef_894 hM ρ (a i.succ) / mvpolyPolyDef_894 hM ρ (a 0)) ∈ O
      have hr' : (r : K₃) ≠ 0 := Nat.cast_ne_zero.2 hr0
      rw [show algebraMap K₂ K₃ (mvpolyPolyDef_894 hM ρ (a i.succ) / mvpolyPolyDef_894 hM ρ (a 0)) =
        (r : K₃) * ((algebraMap K₂ K₃ (mvpolyPolyDef_894 hM ρ (a i.succ) / mvpolyPolyDef_894 hM ρ (a 0)) -
          algebraMap L₃ K₃ (u₀ i)) / r) + algebraMap L₃ K₃ (u₀ i) by field_simp; ring]
      exact O.add_mem (O.mul_mem (natCast_mem O r) (hO.mem i)) ((hO.above _).2 (h_ne_zero_hyp_810 i))
  have h_step_hyp_55358 : ∀ c, algebraMap K₂ K₃ (algebraMap (mvpolyPolyDef_804 hM ρ) K₂ (IsDiffMatrixMatrixEventuallyPred hM ρ c) /
      mvpolyPolyDef_894 hM ρ (a 0)) ∈ O := fun c => artin_galois_mem_lem_1300 _ hV h_mem_hyp_4116 (hint c)
  refine ⟨fun j c => β (algebraMap L₂ L₃ (a j c)), fun i => β (u₀ i), r, O', hr,
    fun j c => (val_iff_lem_10 h_mem_hyp_2432 _).2 ((val_iff_lem_10 h_step_hyp_28640 _).2 (ha j c)), ?_, ?_, ?_⟩
  · rw [matrixLinearDef_1242]
    exact (map_ne_zero κ).2 ((map_ne_zero _).2 hx₀)
  · intro c
    rw [← (RingHom.congr_fun h_log_hyp_244 (IsDiffMatrixMatrixEventuallyPred hM ρ c) :), matrixLinearDef_1242]
    show κ _ / κ _ ∈ O'
    rw [← map_div₀]
    refine h_step_hyp_1184 _ ?_
    rw [RingHom.comp_apply, ← map_div₀]
    exact h_step_hyp_55358 c
  · convert h_eq_hyp_4800 using 1
    funext i
    have h_step_hyp_1802 : algebraMap L' K' (β (u₀ i)) = κ (algebraMap L₃ K₃ (u₀ i)) :=
      (RingHom.congr_fun h_step_hyp_31548 (u₀ i)).symm
    simp only [Function.comp_apply, matrixLinearDef_1242]
    rw [h_step_hyp_1802]
    show _ = κ _
    rw [map_div₀ κ, map_sub κ, map_div₀ (algebraMap K₂ K₃), map_div₀ κ, map_natCast]

public theorem artin_galois_eq_lem_9652 : ArtinGaloisNs2570 :=
  artin_galois_eq_lem_2168 ArtinGaloisNs2570.core_arithmetic_eq_lem_7082

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164
