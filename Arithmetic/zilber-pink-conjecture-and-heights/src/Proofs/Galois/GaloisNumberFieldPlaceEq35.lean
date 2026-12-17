import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq25
import Proofs.Galois.GaloisNumberFieldPlaceEq37
import Proofs.Galois.GaloisNumberFieldPlaceEq30
import Proofs.Galois.GaloisNumberFieldPlaceEq44

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem complex_eq_of_galois_number_field_lem_2 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) (hp0 : p ≠ ⊥) (n : ℕ) :
    idealComplexProdDef_2 K L ψ (p ^ n) = (ψ (aux_decl_111 K L p) : ℂ) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, eq_of_complex_lem_1106]
  | succ n ih =>
    have hpn : p ^ n ≠ ⊥ := pow_ne_zero n hp0
    rw [pow_succ, eq_of_ideal_complex_lem_7 ψ hpn hp0, ih, eq_of_ideal_complex_lem_6 ψ hp hp0, pow_succ]

private theorem place_ideal_eq_of_number_field_lem_2 {K E : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] (P : Ideal (𝓞 E)) [P.IsMaximal] :
    Ideal.relNorm (𝓞 K) P = (P.under (𝓞 K)) ^ P.inertiaDeg (𝓞 K) := by
  have : PerfectField (FractionRing (𝓞 K)) := inferInstance
  exact Ideal.relNorm_eq_pow_of_isMaximal P (P.under (𝓞 K))

private theorem ideal_eq_of_galois_number_field_lem_8 {K E L L' : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] [IsGalois E L']
    (hab : ∀ a b : Gal(L'/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ) {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : ζ ^ Q = 1) (P : Ideal (𝓞 E)) (h_step_1237 : P.IsMaximal) (hPQ : ((Q : ℕ) : 𝓞 E) ∉ P)
    (h_step_5122 : ¬ idealDef_114 K L' (P.under (𝓞 K))) :
    ∃ g : Gal(L'/E), idealComplexProdDef_2 K L ψ (Ideal.relNorm (𝓞 K) P) =
      ψ ((g.restrictScalars K).restrictNormal L) ∧ g • ζ = ζ ^ Ideal.absNorm P := by
  set p := P.under (𝓞 K) with h_step_12248
  have aux_sym_6094 : p.IsMaximal := Ideal.IsMaximal.under (𝓞 K) P
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField aux_sym_6094 (RingOfIntegers.not_isField K)
  obtain ⟨P', h_step_48261, h_step_7620⟩ : ∃ P' : Ideal (𝓞 L'), P'.IsMaximal ∧ P'.LiesOver P :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral P
  have h_step_34646 : P'.under (𝓞 E) = P := (Ideal.LiesOver.over (P := P') (p := P)).symm
  have h_step_20390 : P'.under (𝓞 K) = p := by rw [h_step_12248, ← h_step_34646, Ideal.under_under]
  have h_step_21303 : P'.inertia Gal(L'/K) = ⊥ := eq_of_galois_number_field_lem_9 h_step_5122 P' h_step_20390
  have h_step_36106 : ¬ idealDef_114 E L' P := by
    rintro ⟨aux_sym_9284, h_step_20069, h_step_2976, h_step_17208⟩
    apply h_step_17208
    have := h_step_20069
    have hK : aux_sym_9284.inertia Gal(L'/K) = ⊥ :=
      eq_of_galois_number_field_lem_9 h_step_5122 aux_sym_9284 (by rw [h_step_12248, ← h_step_2976, Ideal.under_under])
    rw [eq_bot_iff]
    intro σ hσ
    have h1 : σ.restrictScalars K ∈ aux_sym_9284.inertia Gal(L'/K) := by
      rw [Ideal.mem_inertia] at hσ ⊢
      exact hσ
    rw [hK, Subgroup.mem_bot] at h1
    rw [Subgroup.mem_bot]
    exact AlgEquiv.restrictScalars_injective K (h1.trans rfl)
  have h_step_45776 : ∀ a b : Gal(L'/E), a * b = b * a := fun a b =>
    AlgEquiv.restrictScalars_injective K (hab (a.restrictScalars K) (b.restrictScalars K))
  set g := aux_decl_111 E L' P with h_step_45057
  have hg : IsArithFrobAt (𝓞 E) g P' := of_galois_number_field_lem h_step_45776 h_step_1237 h_step_36106 P' h_step_34646
  set F := aux_decl_111 K L' p with h_step_29193
  have hF : IsArithFrobAt (𝓞 K) F P' := of_galois_number_field_lem hab aux_sym_6094 h_step_5122 P' h_step_20390
  have aux_sym_3576 : g.restrictScalars K = F ^ P.inertiaDeg (𝓞 K) := by
    have h := place_mem_of_galois_number_field_lem_2 (K := K) P' g hg F hF
    rw [h_step_21303, Subgroup.mem_bot, h_step_34646, mul_inv_eq_one] at h
    exact h
  set P'' := P'.under (𝓞 L) with h_step_23703
  have h_step_31051 : P''.under (𝓞 K) = p := by rw [Ideal.under_under, h_step_20390]
  have aux_sym_2575 : IsArithFrobAt (𝓞 K) (F.restrictNormal L) P'' :=
    of_galois_number_field_lem_24 P' F hF
  have h_step_30451 : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    obtain ⟨a', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) L' a
    obtain ⟨b', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) L' b
    rw [← map_mul, ← map_mul, hab]
  have h_step_16702 : P''.inertia Gal(L/K) = ⊥ := by
    rw [AuxNs4586.iff_of_ideal_lem_28]
    have h1 : P'.ramificationIdx (𝓞 K) = 1 := AuxNs4586.iff_of_ideal_lem_28.mp h_step_21303
    have h2 := Ideal.ramificationIdx_tower (R := 𝓞 K) (q := P'') (r := P')
    rw [h1] at h2
    exact Nat.eq_one_of_mul_eq_one_right h2.symm
  have h_step_8782 : aux_decl_111 K L p = F.restrictNormal L := by
    rw [← h_step_31051]
    exact eq_of_galois_number_field_lem h_step_30451 P'' h_step_16702 _ aux_sym_2575
  refine ⟨g, ?_, ?_⟩
  · rw [place_ideal_eq_of_number_field_lem_2 P, complex_eq_of_galois_number_field_lem_2 ψ aux_sym_6094 hp0, h_step_8782, aux_sym_3576]
    have h3 : (F ^ P.inertiaDeg (𝓞 K)).restrictNormal L =
        (F.restrictNormal L) ^ P.inertiaDeg (𝓞 K) :=
      map_pow (AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L) F _
    rw [h3, map_pow, Units.val_pow_eq_pow_val]
  · have h_step_49421 : ((Q : ℕ) : 𝓞 L') ∉ P' := by
      intro h
      apply hPQ
      rw [← h_step_34646, Ideal.under, Ideal.mem_comap, map_natCast]
      exact h
    rw [ideal_eq_of_galois_number_field_lem g P' hg hζ h_step_49421, h_step_34646]

theorem ideal_eq_of_galois_number_field_lem_2 {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] [IsGalois E L']
    (hab : ∀ a b : Gal(L'/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ) {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : ζ ^ Q = 1) {J : Ideal (𝓞 E)} (aux_sym_5952 : J ≠ ⊥)
    (h_step_23533 : IsCoprime J (Ideal.span {(Q : 𝓞 E)}))
    (h_step_701 : ∀ P : Ideal (𝓞 E), P.IsMaximal → J ≤ P → ¬ idealDef_114 K L' (P.under (𝓞 K))) :
    ∃ g : Gal(L'/E), idealComplexProdDef_2 K L ψ (Ideal.relNorm (𝓞 K) J) =
      ψ ((g.restrictScalars K).restrictNormal L) ∧ g • ζ = ζ ^ Ideal.absNorm J := by
  revert aux_sym_5952 h_step_23533 h_step_701
  refine UniqueFactorizationMonoid.induction_on_prime J ?_ ?_ ?_
  · intro aux_sym_5952
    exact absurd Ideal.zero_eq_bot aux_sym_5952
  · intro x hx _ _ _
    rw [Ideal.isUnit_iff.mp hx]
    refine ⟨1, ?_, ?_⟩
    · rw [Ideal.relNorm_top, eq_of_complex_lem_1106]
      have h1 : ((1 : Gal(L'/E)).restrictScalars K).restrictNormal L = 1 :=
        map_one ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp
          (AlgEquiv.restrictScalarsHom (S := E) (A := L') K))
      rw [h1, map_one, Units.val_one]
    · rw [← Ideal.one_eq_top, map_one, pow_one, one_smul]
  · intro B P hB hP ih aux_sym_5952 h_step_23533 h_step_701
    have hP0 : P ≠ ⊥ := hP.ne_zero
    have h_step_1237 : P.IsMaximal := ((Ideal.prime_iff_isPrime hP0).mp hP).isMaximal hP0
    have hB0 : B ≠ ⊥ := hB
    have hPQ' : IsCoprime P (Ideal.span {(Q : 𝓞 E)}) := h_step_23533.of_mul_left_left
    have h_step_50631 : IsCoprime B (Ideal.span {(Q : 𝓞 E)}) := h_step_23533.of_mul_left_right
    have hPQ : ((Q : ℕ) : 𝓞 E) ∉ P := by
      intro h
      have h3 : P ⊔ Ideal.span {(Q : 𝓞 E)} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hPQ'
      exact h_step_1237.ne_top (top_le_iff.mp
        (h3 ▸ sup_le le_rfl ((Ideal.span_singleton_le_iff_mem P).mpr h)))
    have h_step_47623 : ¬ idealDef_114 K L' (P.under (𝓞 K)) := h_step_701 P h_step_1237 Ideal.mul_le_left
    have h_step_22658 : ∀ R : Ideal (𝓞 E), R.IsMaximal → B ≤ R →
        ¬ idealDef_114 K L' (R.under (𝓞 K)) :=
      fun R hR h_step_49886 => h_step_701 R hR (le_trans Ideal.mul_le_right h_step_49886)
    obtain ⟨g1, h1, h_step_48525⟩ := ideal_eq_of_galois_number_field_lem_8 hab ψ hζ P h_step_1237 hPQ h_step_47623
    obtain ⟨g2, h2, h2'⟩ := ih hB0 h_step_50631 h_step_22658
    refine ⟨g1 * g2, ?_, ?_⟩
    · have h_step_38524 : Ideal.relNorm (𝓞 K) P ≠ ⊥ := fun h => hP0 (Ideal.relNorm_eq_bot_iff.mp h)
      have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := fun h => hB0 (Ideal.relNorm_eq_bot_iff.mp h)
      rw [map_mul, eq_of_ideal_complex_lem_7 ψ h_step_38524 hnB, h1, h2]
      have h4 : ((g1 * g2).restrictScalars K).restrictNormal L =
          (g1.restrictScalars K).restrictNormal L * (g2.restrictScalars K).restrictNormal L :=
        map_mul ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp
          (AlgEquiv.restrictScalarsHom (S := E) (A := L') K)) g1 g2
      rw [h4, map_mul, Units.val_mul]
    · rw [mul_smul, h2', smul_pow', h_step_48525, map_mul, pow_mul]

end

end AuxNs3766

end AuxNs288
