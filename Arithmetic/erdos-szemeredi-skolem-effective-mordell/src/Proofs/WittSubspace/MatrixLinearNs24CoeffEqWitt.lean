module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPolyStruct84

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem coeff_eq_of_witt_lem_24 {t : WittVector p S}
    (ht : t.coeff 0 = 1) (n : ℕ) (w : WittVector p S) : (t ^ n * w).coeff 0 = w.coeff 0 := by
  rw [WittVector.mul_coeff_zero, ← WittVector.constantCoeff_apply, map_pow,
    WittVector.constantCoeff_apply, ht, one_pow, one_mul]

private theorem coeff_eq_of_witt_lem_28 [CharP S p] (hW : IsWittPrimeCoeffEqPred)
    {t : WittVector p S} (ht : t.coeff 0 = 1) (w : WittVector p S) :
    (t * w).coeff 1 = w.coeff 1 + t.coeff 1 * w.coeff 0 ^ p := by
  have h := (hW p S).map_mul t w
  simp only [WittVector.constantCoeff_apply, ht, one_pow, one_mul] at h
  rw [h]
  ring

theorem witt_subspace_eq_lem_3238 : IsWittSubspaceEqPred1016 := by
  intro hW matrix_eq_zero_lem_168 hL hS 𝒞
  obtain ⟨c, hc⟩ := hL 𝒞
  refine ⟨c, fun p _ k _ _ _ J 𝒮 𝒜 w ⟨ρ⟩ hg h_step_hyp_44462 D _ x hx hxJ => ?_⟩
  have matrix_linear_exists_lem_288 : ∀ j, ∃ (x' : 𝒮.Red →ₐ[k] k) (f : 𝒮.Frame),
      (∀ l, x' (ρ.mvpoly_poly_fld (X l)) = (x j l).coeff 0) ∧ 𝒜.Regular2 (x' : 𝒮.Red →+* k) ∧
        x' (𝒮.red (𝒮.jacobian f)) ≠ 0 := by
    intro j
    obtain ⟨hI, α, hα⟩ := hx j
    obtain ⟨x', -, -, hX, hG, -⟩ := matrix_eq_zero_lem_168 p k 𝒞 J 𝒮 𝒜 ρ k (x j) hI (hxJ j)
    obtain ⟨hreg, f, hf⟩ := ρ.regular x' α (by rw [hG]; exact hα.ne_zero)
    exact ⟨x', f, hX, hreg, hf⟩
  choose x' f hX hreg h_step_hyp_5298 using matrix_linear_exists_lem_288
  obtain ⟨P, hP, h_step_hyp_14566⟩ := hS p k 𝒮 𝒜 D (fun _ => k) x'
    (fun j i => (x j (.inl (ρ.convexMeasureDef_638 (f j) i))).coeff 1) f hreg h_step_hyp_5298
  have hcoeff : ∀ f (I : 𝒮.Coord →₀ ℕ), (P f).coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ (P f).coeff I ∈ 𝒮.grade d := by
    intro f I
    refine (hP.coeff_mem f I).imp_right fun ⟨d, hd, hmem⟩ => ⟨d, ?_, hmem⟩
    rw [h_step_hyp_44462] at hd
    exact_mod_cast hd
  choose Q h_eq_hyp_6266 h_step_hyp_24324 h_step_hyp_40658 h_step_hyp_4854 using fun f => hc p k J 𝒮 𝒜 ρ f w (P f) (hcoeff f)
  have core_arithmetic_prop_lem_2620 : ∀ f, Function.extend ρ.index Q 0 (ρ.index f) = Q f :=
    ρ.index.injective.extend_apply Q 0
  have hout : ∀ φ, φ ∉ Set.range ρ.index → Function.extend ρ.index Q 0 φ = 0 :=
    fun φ h => Function.extend_apply' _ _ _ h
  refine ⟨Function.extend ρ.index Q 0, fun φ => ?_, fun j => ⟨ρ.index (f j), ?_⟩, ?_⟩
  · by_cases h : φ ∈ Set.range ρ.index
    · obtain ⟨f, rfl⟩ := h
      rw [core_arithmetic_prop_lem_2620]
      exact ⟨h_eq_hyp_6266 f, h_step_hyp_24324 f, (h_step_hyp_40658 f).trans (hP.totalDegree_le f)⟩
    · rw [hout φ h]
      exact ⟨isWeightedHomogeneous_zero _ _ _, by rw [totalDegree_zero]; exact Nat.zero_le _,
        by rw [weightedTotalDegree_zero]; exact bot_le⟩
  · rw [core_arithmetic_prop_lem_2620, h_step_hyp_4854 (f j) k (x j) (x' j) (hX j)]
    exact h_step_hyp_14566 j
  intro A _ _ y hy h_step_hyp_6362
  obtain ⟨hI, α, hα⟩ := hy
  obtain ⟨xA, δ, hδ, hX', hG, h_le_hyp_576⟩ := matrix_eq_zero_lem_168 p k 𝒞 J 𝒮 𝒜 ρ A y hI h_step_hyp_6362
  have hcov := ρ.covers A xA α (by simp only [AlgHom.coe_toRingHom, hG]; exact hα)
  have zmodDef_48 : ∀ f, 𝒮.value_2 xA δ f (P f) = ev k _ y (Q f) := by
    intro f
    rw [h_step_hyp_4854 f A y xA hX', MatrixLinearNs708.value_2]
    congr 1
    funext i
    rw [ρ.frame_eq, h_le_hyp_576, aeval_X]
  have witt_subspace_eq_zero_lem_174 : ∀ φ, φ ∉ Set.range ρ.index → (aeval y (𝒞.W φ)).coeff 0 ^ (p * 𝒮.dim) = 0 := by
    intro φ h
    rw [← hG, ρ.prop_fld_1686, ρ.prop_fld_908 φ h, map_zero]
    exact zero_pow (Nat.mul_pos (Fact.out : p.Prime).pos hg).ne'
  refine ⟨fun φ φ' => ?_, fun φ t ht => ?_⟩
  · by_cases h : φ ∈ Set.range ρ.index
    · by_cases h' : φ' ∈ Set.range ρ.index
      · obtain ⟨f, rfl⟩ := h
        obtain ⟨f', rfl⟩ := h'
        have := hP.cross A xA δ hcov hδ f f'
        rw [zmodDef_48, zmodDef_48, ρ.deriv_eq_lem_320, ρ.deriv_eq_lem_320] at this
        simp only [AlgHom.coe_toRingHom, hG] at this
        rw [core_arithmetic_prop_lem_2620, core_arithmetic_prop_lem_2620]
        exact this
      · rw [hout φ' h', map_zero, mul_zero, witt_subspace_eq_zero_lem_174 φ' h', zero_mul]
    · rw [hout φ h, map_zero, mul_zero, witt_subspace_eq_zero_lem_174 φ h, zero_mul]
  · by_cases h : φ ∈ Set.range ρ.index
    · obtain ⟨f, rfl⟩ := h
      have h_step_hyp_32896 : ∀ l, xA (ρ.mvpoly_poly_fld (X l)) = (t ^ 𝒞.mvpolyPolyIdealDef l * y l).coeff 0 := fun l => by
        rw [coeff_eq_of_witt_lem_24 ht, hX']
      rw [core_arithmetic_prop_lem_2620, h_step_hyp_4854 f A _ xA h_step_hyp_32896, h_step_hyp_4854 f A y xA hX']
      rcases subsingleton_or_nontrivial A with hA | hA
      · exact Subsingleton.elim _ _
      have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
      refine Eq.trans ?_ (hP.translate f A xA (fun i => (y (.inl (ρ.convexMeasureDef_638 f i))).coeff 1)
        (t.coeff 1))
      congr 1
      funext i
      simp only [Cone.mvpolyPolyIdealDef, Sum.elim_inl, pow_one, coeff_eq_of_witt_lem_28 hW ht,
        AlgHom.coe_toRingHom, ρ.frame_eq, hG, aeval_X]
    · rw [hout φ h, map_zero, map_zero]

end Arithmetic2.AbelianHeights.MatrixLinearNs24
