module
public import Proofs.IntermediateField.IntermediateFieldFinrankLinIndep
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldMem4
public import Proofs.General.AuxLemmas101

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Nat

namespace AuxNs5624

theorem aux_iff_lem_41 {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : IsAbovePlaceInternal w w') (c : L) :
    w'.valuation L' (algebraMap L L' c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [← not_lt, ← not_lt, (w'.valuation L').one_lt_val_iff ((map_ne_zero _).2 hc),
    (w.valuation L).one_lt_val_iff hc, ← map_inv₀]
  exact not_congr (h c⁻¹)

theorem of_number_field_ring_hom_lem_9 {L L₂ L₃ : Type} [Field L] [NumberField L] [Field L₂] [NumberField L₂]
    [Field L₃] [NumberField L₃] (f : L →+* L₂) (f' : L₂ →+* L₃) {w : HeightOneSpectrum (𝓞 L)}
    {w₂ : HeightOneSpectrum (𝓞 L₂)} {w₃ : HeightOneSpectrum (𝓞 L₃)}
    (h : @IsAbovePlaceInternal L L₂ _ _ _ _ f.toAlgebra w w₂)
    (h' : @IsAbovePlaceInternal L₂ L₃ _ _ _ _ f'.toAlgebra w₂ w₃) :
    @IsAbovePlaceInternal L L₃ _ _ _ _ (f'.comp f).toAlgebra w w₃ :=
  fun c => (h' (f c)).trans (h c)

theorem aux_sym_10156 {K : Type} [Field K] (V : Subring K) (hV : ∀ x : K, x ∈ V ∨ x⁻¹ ∈ V)
    {S : Set K} (hS : S ⊆ V) {y : K} (hy : IsIntegral (Algebra.adjoin ℤ S) y) : y ∈ V := by
  let V' : ValuationSubring K := { V with mem_or_inv_mem' := hV }
  have hle : (Algebra.adjoin ℤ S).toSubring ≤ V'.toSubring := fun s hs =>
    Algebra.adjoin_le (S := subalgebraOfSubring V) hS hs
  obtain ⟨p, hp, hpy⟩ := hy
  have hyV : IsIntegral V' y :=
    ⟨p.map (Subring.inclusion hle), hp.map _, by rw [Polynomial.eval₂_map]; exact hpy⟩
  obtain ⟨v, aux_sym_6589⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyV
  exact aux_sym_6589 ▸ v.2

variable {g M : ℕ} (hM : 0 < M) {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)

theorem intermediate_field_eq_lem_27 :
    IntermediateField.adjoin L (Set.range (auxDef_13540 hM ρ)) = ⊤ := by
  apply IntermediateField.lift_injective (intermediateFieldMvpolyAlgHomDef_5 hM ρ)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem aux_eq_lem_744 (hρ : ρ (X (aux_sym_5276 hM)) ≠ 0) :
    auxDef_13540 hM ρ (aux_sym_5276 hM) = 1 :=
  Subtype.ext (div_self hρ)

theorem of_prime_lem_112 {l δ : ℕ} (hl : l.Prime) (hδ : l ≤ δ) (g : ℕ) :
    (l ^ (2 * padicValNat l δ ! + 4)) ^ g ∣ δ ! ^ (6 * g) := by
  haveI := Fact.mk hl
  have aux_sym_6589 : 1 ≤ padicValNat l δ ! :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero δ) (Nat.dvd_factorial hl.pos hδ)
  have h₁ : (l ^ (2 * padicValNat l δ ! + 4)) ^ g ∣ l ^ (padicValNat l δ ! * (6 * g)) := by
    rw [← pow_mul]
    exact pow_dvd_pow l (by nlinarith)
  have h₂ : l ^ (padicValNat l δ ! * (6 * g)) ∣ δ ! ^ (6 * g) := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd pow_padicValNat_dvd _
  exact h₁.trans h₂

end AuxNs5624

open AuxNs5624 in
theorem aux_lem_6930 (h_step_19766 : ringHomAlgHomSubfieldDef) : AuxNs5624 := by
  have h_step_3579 := aux_lem_11469
  have h_step_5293 := aux_lem_13855
  intro h_step_40563 hUp h_step_32598 h_step_53344 g M hM L _ _ F _ _ ρ δ hρ aux_sym_8921 halg ⟨x, hx⟩ w
  obtain ⟨L₂, _, _, _, K₂, _, _, _, _, _, _, w₂, a, hw₂, htop, ha, hx₀, hind, hint⟩ :=
    h_step_40563 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g (aux_sym_10374 g M) (auxDef_13540 hM ρ) (aux_sym_5276 hM) x w
      (intermediate_field_eq_lem_27 hM ρ) (aux_eq_lem_744 hM ρ hρ) hx
  obtain ⟨hfin, hle⟩ := aux_sym_8921 L₂ K₂ a htop hind
  have : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  have hsq : (algebraMap L₂ K₂).comp (algebraMap L L₂) =
      (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K₂).comp (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) := by
    rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have hreg := h_step_3579 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) L₂ K₂ (algebraMap _ K₂) halg hsq htop
  obtain ⟨l, hl, h_step_45958⟩ := prime_mem_of_number_field_lem w₂
  obtain ⟨r, hr0, hr, hD⟩ : ∃ r : ℕ, r ≠ 0 ∧ r ^ g ∣ δ ! ^ (6 * g) ∧ ¬numberFieldAlgHomDef_15 K₂ w₂
      (fun L₃ K₃ _ _ _ _ _ w₃ => ¬∃ (u₀ : Fin g → L₃) (O : Subalgebra (𝓞 L₃) K₃),
        (∀ i, w₃.valuation L₃ (u₀ i) ≤ 1) ∧ AuxStruct170 w₃ O fun i =>
          (algebraMap K₂ K₃ (mvpolyAlgHomSumDef hM ρ (a i.succ) / mvpolyAlgHomSumDef hM ρ (a 0)) -
            algebraMap L₃ K₃ (u₀ i)) / (r : K₃)) := by
    rcases lt_or_ge δ l with hδ | hδ
    · exact ⟨1, one_ne_zero, by simp, h_step_32598 L₂ K₂ g δ l w₂ _ hl h_step_45958 hδ hreg hind hfin hle⟩
    · exact ⟨_, pow_ne_zero _ hl.ne_zero, of_prime_lem_112 hl hδ g,
        h_step_53344 L₂ K₂ g δ l w₂ _ hl h_step_45958 trivial hreg hind hfin hle⟩
  by_contra hgoal
  apply hD
  intro L₃ K₃ _ _ _ _ _ _ w₃ hcomp h_step_25307 hP
  obtain ⟨u₀, O, h_step_22970, hO⟩ := hP
  apply hgoal
  letI : Algebra L L₃ := ((algebraMap L₂ L₃).comp (algebraMap L L₂)).toAlgebra
  have hw₃ : IsAbovePlaceInternal w w₃ := of_number_field_ring_hom_lem_9 (algebraMap L L₂) (algebraMap L₂ L₃) hw₂ h_step_25307
  obtain ⟨L₁, _, _, a₁, hL₁⟩ := h_step_5293 L L₃ w w₃ hw₃
  refine ⟨L₁, inferInstance, inferInstance, a₁, ?_⟩
  intro L' K' _ _ _ _ _ b h_step_18538 j hj w' hw'
  have h_step_13812 : j = b.comp a₁ := RingHom.ext fun t =>
    (algebraMap L' K').injective (RingHom.congr_fun (hj.trans h_step_18538.1) t)
  subst h_step_13812
  obtain ⟨β, hβ, h_step_31464⟩ := hL₁ L' b w' hw'
  have : FiniteDimensional L L₃ := Module.Finite.of_restrictScalars_finite ℚ L L₃
  have hpq : (algebraMap L₃ K₃).comp (algebraMap L L₃) =
      ((algebraMap K₂ K₃).comp (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K₂)).comp
        (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) := by
    ext t
    have h1 := RingHom.congr_fun hcomp.1 (algebraMap L L₂ t)
    have h2 := RingHom.congr_fun hsq t
    simp only [RingHom.comp_apply] at h1 h2 ⊢
    show algebraMap L₃ K₃ (algebraMap L₂ L₃ (algebraMap L L₂ t)) = _
    rw [← h1, h2]
  have hT₀ : ∀ e : L₂, algebraMap L₂ K₂ e ∈ (Subfield.closure (Set.range (algebraMap L₃ K₃) ∪
      Set.range ((algebraMap K₂ K₃).comp (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K₂)))).comap
        (algebraMap K₂ K₃) := fun e => by
    rw [Subfield.mem_comap, ← RingHom.comp_apply, hcomp.1, RingHom.comp_apply]
    exact Subfield.subset_closure (Or.inl ⟨_, rfl⟩)
  have hgen : IntermediateField.adjoin L₂ (Set.range (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K₂)) ≤
      Subfield.toIntermediateField _ hT₀ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨θ, rfl⟩
    exact Subfield.subset_closure (Or.inr ⟨θ, rfl⟩)
  have h_step_38448 : Subfield.closure (Set.range (algebraMap L₃ K₃) ∪
      Set.range ((algebraMap K₂ K₃).comp (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K₂))) = ⊤ := by
    rw [eq_top_iff, ← hcomp.2.2, Subfield.closure_le]
    rintro _ (⟨t, rfl⟩ | ⟨y, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨t, rfl⟩)
    · exact hgen (by rw [htop]; trivial)
  obtain ⟨κ, h_step_25404, h_step_27824, h_step_46623⟩ := h_step_19766 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) L₃ K₃ L' K' (algebraMap L₃ K₃)
    ((algebraMap K₂ K₃).comp (algebraMap _ K₂)) (b.comp a₁) (algebraMap L' K') (algebraMap _ K') β
    halg hpq h_step_38448 h_step_18538 hβ
    (by letI := β.toAlgebra; exact Module.Finite.of_restrictScalars_finite ℚ L₃ L')
  letI : Algebra L₃ L' := β.toAlgebra
  letI : Algebra K₃ K' := κ.toAlgebra
  obtain ⟨O', h_step_27837, h_step_1008⟩ := hUp L₃ K₃ g w₃ O _ hO L' K' w' h_step_46623 h_step_31464
  have aux_sym_8385 : ∀ j, (mvpolyAlgHomSumDef hM ρ (fun c => β (algebraMap L₂ L₃ (a j c))) : K') =
      κ (algebraMap K₂ K₃ (mvpolyAlgHomSumDef hM ρ (a j))) := by
    intro j
    simp only [mvpolyAlgHomSumDef, map_sum, map_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    · have h1 := RingHom.congr_fun h_step_27824 (algebraMap L₂ L₃ (a j c))
      have h2 := RingHom.congr_fun hcomp.1 (a j c)
      simp only [RingHom.comp_apply] at h1 h2
      rw [h2, h1]
    · exact (RingHom.congr_fun h_step_25404 (auxDef_13540 hM ρ c)).symm
  have : CharZero K₃ := charZero_of_injective_algebraMap (algebraMap L₃ K₃).injective
  have hV : ∀ y : K₂, y ∈ O.toSubring.comap (algebraMap K₂ K₃) ∨
      y⁻¹ ∈ O.toSubring.comap (algebraMap K₂ K₃) := fun y => by
    simp only [Subring.mem_comap, map_inv₀]
    exact hO.smooth.1 _
  have h_step_52900 : {t | ∃ e : L₂, w₂.valuation L₂ e ≤ 1 ∧ t = algebraMap L₂ K₂ e} ∪
      Set.range (fun j : Fin g => mvpolyAlgHomSumDef hM ρ (a j.succ) / mvpolyAlgHomSumDef hM ρ (a 0)) ⊆
        O.toSubring.comap (algebraMap K₂ K₃) := by
    rintro _ (⟨e, he, rfl⟩ | ⟨i, rfl⟩)
    · show algebraMap K₂ K₃ (algebraMap L₂ K₂ e) ∈ O
      rw [← RingHom.comp_apply, hcomp.1, RingHom.comp_apply]
      exact (hO.above _).2 ((aux_iff_lem_41 h_step_25307 e).2 he)
    · show algebraMap K₂ K₃ (mvpolyAlgHomSumDef hM ρ (a i.succ) / mvpolyAlgHomSumDef hM ρ (a 0)) ∈ O
      have hr' : (r : K₃) ≠ 0 := Nat.cast_ne_zero.2 hr0
      rw [show algebraMap K₂ K₃ (mvpolyAlgHomSumDef hM ρ (a i.succ) / mvpolyAlgHomSumDef hM ρ (a 0)) =
        (r : K₃) * ((algebraMap K₂ K₃ (mvpolyAlgHomSumDef hM ρ (a i.succ) / mvpolyAlgHomSumDef hM ρ (a 0)) -
          algebraMap L₃ K₃ (u₀ i)) / r) + algebraMap L₃ K₃ (u₀ i) by field_simp; ring]
      exact O.add_mem (O.mul_mem (natCast_mem O r) (hO.mem i)) ((hO.above _).2 (h_step_22970 i))
  have h_step_49015 : ∀ c, algebraMap K₂ K₃ (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K₂ (auxDef_13540 hM ρ c) /
      mvpolyAlgHomSumDef hM ρ (a 0)) ∈ O := fun c => aux_sym_10156 _ hV h_step_52900 (hint c)
  refine ⟨fun j c => β (algebraMap L₂ L₃ (a j c)), fun i => β (u₀ i), r, O', hr,
    fun j c => (aux_iff_lem_41 h_step_31464 _).2 ((aux_iff_lem_41 h_step_25307 _).2 (ha j c)), ?_, ?_, ?_⟩
  · rw [aux_sym_8385]
    exact (map_ne_zero κ).2 ((map_ne_zero _).2 hx₀)
  · intro c
    rw [← (RingHom.congr_fun h_step_25404 (auxDef_13540 hM ρ c) :), aux_sym_8385]
    show κ _ / κ _ ∈ O'
    rw [← map_div₀]
    refine h_step_1008 _ ?_
    rw [RingHom.comp_apply, ← map_div₀]
    exact h_step_49015 c
  · convert h_step_27837 using 1
    funext i
    have h_step_1564 : algebraMap L' K' (β (u₀ i)) = κ (algebraMap L₃ K₃ (u₀ i)) :=
      (RingHom.congr_fun h_step_27824 (u₀ i)).symm
    simp only [Function.comp_apply, aux_sym_8385]
    rw [h_step_1564]
    show _ = κ _
    rw [map_div₀ κ, map_sub κ, map_div₀ (algebraMap K₂ K₃), map_div₀ κ, map_natCast]

public theorem aux_lem_30395 : AuxNs5624 :=
  aux_lem_6930 AuxNs5624.aux_lem_9090

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945
