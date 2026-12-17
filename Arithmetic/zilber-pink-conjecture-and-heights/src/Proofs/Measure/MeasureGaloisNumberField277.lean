module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs16
public import Proofs.Measure.MeasureGaloisNumberField285
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
public import Proofs.Measure.MeasureGaloisNumberField289
public import Proofs.Galois.GaloisNumberFieldDistEqZero6
public import Proofs.Measure.MeasureFilterDist22
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureLinIndepZmodEq3
public import Proofs.General.NnrealEq10
public import Proofs.Measure.MeasureIntegralGalois19

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs634.MeasureGaloisNs5

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_finset_lem_50 {K : Type} [Field K] {W : AuxStruct53 K} {Ξ h_step_14826 : W.M.F} (h_step_53136 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (u i)) : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (aux_sym_4518 s u) := by
  apply aux_sym_6440.aux_sym_9799.aux_lem_31647 h_step_53136
  have h₁ := sum_lem_175 Ξ s u
  have h₂ := sum_lem_175 h_step_14826 s u
  have h₀ : ∑ i ∈ s, (aux_sym_6129 Ξ (u i) + aux_sym_6129 h_step_14826 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [aux_sym_876 Ξ, aux_sym_876 h_step_14826]; exact aux_sym_6440.aux_sym_9799.aux_sym_187 h_step_53136 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [aux_sym_876 (aux_sym_4518 s u) Ξ, aux_sym_876 (aux_sym_4518 s u) h_step_14826]
  linarith

theorem sum_eq_of_finset_lem_4 {K : Type} [Field K] {W : AuxStruct53 K} {Ξ h_step_14826 : W.M.F} (h_step_53136 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (u i)) :
    aux_sym_6129 Ξ (aux_sym_4518 s u) = ∑ i ∈ s, aux_sym_6129 Ξ (u i) := by
  have h₁ := sum_lem_175 Ξ s u
  have h₂ := sum_lem_175 h_step_14826 s u
  have h₀ : ∑ i ∈ s, (aux_sym_6129 Ξ (u i) + aux_sym_6129 h_step_14826 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [aux_sym_876 Ξ, aux_sym_876 h_step_14826]; exact aux_sym_6440.aux_sym_9799.aux_sym_187 h_step_53136 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  have hb : aux_sym_6129 (aux_sym_4518 s u) Ξ + aux_sym_6129 (aux_sym_4518 s u) h_step_14826 = 0 := aux_sym_6440.aux_sym_9799.aux_sym_187 h_step_53136 (of_finset_lem_50 h_step_53136 s h)
  rw [aux_sym_876 (aux_sym_4518 s u) Ξ, aux_sym_876 (aux_sym_4518 s u) h_step_14826] at hb
  linarith

theorem eq_of_alg_hom_nnreal_lem_6 (w : AuxNs1686 L) {sc : AuxStruct286} {ν : Type} [Fintype ν] [DecidableEq ν] {aux_sym_4014 : ν → ℕ}
    [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ} (Λ : w.AuxStruct302 sc ν aux_sym_4014 a o)
    {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} (hU : ∀ γ, AuxNs2909 (X γ)) (z : ν) {B : aux_sym_788} (hB : B.Is (X z))
    (hoff : B.auxDef_7216 (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :
    aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (Λ.aux_sym_283 X) ∧ aux_sym_6129 (B.aux_sym_191 w.W) (Λ.aux_sym_283 X) = aux_sym_6129 (B.aux_sym_191 w.W) (Λ.part z (X z)) := by
  classical
  haveI : w.W.IsDense := w.aux_lem_6289
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (B.top w.W) (B.aux_sym_191 w.W) := aux_lem_32829 w.toAuxStruct6 B
  have aux_sym_11019 : ∀ γ, aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (Λ.part γ (X γ)) ∧
      (γ ≠ z → aux_sym_6129 (B.aux_sym_191 w.W) (Λ.part γ (X γ)) = 0) := by
    intro γ
    by_cases hγ : γ = z
    · subst hγ
      exact ⟨aux_lem_13546 w.toAuxStruct6 B (AuxNs2796.aux_lem_19688 hB (Λ.fix _ _ (hU _))), fun h => absurd rfl h⟩
    · have hfix : aux_sym_1256.aux_sym_34 (fun o (γ' : {γ // γ ≠ z}) => X γ'.1 o) (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h ⟨γ, hγ⟩
      have hk := aux_lem_24048 w.toAuxStruct6 B (Λ.aux_sym_3123 _ _ (hU _)) (hfix.aux_sym_90 hoff)
      exact ⟨hk.1, fun _ => hk.2.2⟩
  have hk : aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (Λ.aux_sym_283 X) := of_finset_lem_50 h_step_19063 _ fun γ _ => (aux_sym_11019 γ).1
  refine ⟨hk, ?_⟩
  have hip := sum_eq_of_finset_lem_4 (aux_sym_6440.aux_sym_9799.symm h_step_19063) Finset.univ (u := fun γ => Λ.part γ (X γ))
    fun γ _ => aux_sym_6440.AuxNs5301.symm (aux_sym_11019 γ).1
  simp only [AuxNs1686.AuxStruct302.aux_sym_283]
  rw [hip, Finset.sum_eq_single z (fun γ _ hγ => (aux_sym_11019 γ).2 hγ) (fun h => absurd (Finset.mem_univ z) h)]

theorem aux_lem_28424 (w : AuxNs1686 L) (p : aux_sym_360 L) {Γ : Type} {Z : aux_sym_1797 → Γ} {B : aux_sym_788} (hB : B.Is Z) {y : w.W.M.F}
    (hk : aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) y) :
    aux_sym_6440.AuxNs5301 (w.auxDef_6224 p (B.top w.W)) (w.auxDef_6224 p (B.aux_sym_191 w.W)) (w.auxDef_6224 p y) ∧
      aux_sym_6129 (w.auxDef_6224 p y) (w.auxDef_6224 p (B.aux_sym_191 w.W)) = aux_sym_6129 y (B.aux_sym_191 w.W) := by
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (B.top w.W) (B.aux_sym_191 w.W) := aux_lem_32829 w.toAuxStruct6 B
  have htop : aux_sym_9505 w.W Z = B.top w.W := by
    simp only [aux_sym_9505, aux_sym_788.top]
    rw [show Setoid.ker Z = B.aux_sym_353 from hB]
  have hpu : AuxNs6591 w.toAuxStruct6 (B.top w.W) := htop ▸ aux_lem_23461 (h := w.toAuxStruct6) (aux_sym_788.Is.aux_decl_367 hB)
  have hr := of_nnreal_lem_53 w.toAuxStruct6 p B 1
  simp only [one_smul] at hr
  refine ⟨(aux_eq_lem_16120 w.toAuxStruct6 p hpu (aux_lem_8548 B) h_step_19063 h_step_19063 hk hr).1, ?_⟩
  exact (aux_eq_lem_16120 w.toAuxStruct6 p (aux_lem_8548 B) hpu (aux_sym_6440.aux_sym_9799.symm h_step_19063) (aux_sym_6440.aux_sym_9799.symm h_step_19063) (aux_sym_6440.AuxNs5301.symm hk)
    (aux_sym_6440.aux_sym_9799.symm hr)).2.1

theorem aux_ne_lem_262 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    {X : ∀ γ, aux_sym_1797 → Γ γ} (hX : AuxNs2909 (fun o γ => X γ o)) (z : ν) :
    ∃ B : aux_sym_788, B.Is (X z) ∧ B.auxDef_7216 (fun o (γ : {γ // γ ≠ z}) => X γ.1 o) := by
  have hu : AuxNs2909 (aux_sym_352 (X z) (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :=
    aux_sym_1069.aux_lem_17925 hX (Equiv.piSplitAt z Γ)
  obtain ⟨h_step_36518, -, h_step_50880⟩ := aux_sym_3104.mp hu
  exact AuxNs2909.aux_lem_17258 h_step_36518 h_step_50880

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs634.MeasureGaloisNs5

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs634

variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ} {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172}
  {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi'} {h_step_44466 : L ≃ₐ[ℚ] L} (aux_sym_5701 : AuxNs634 I h_step_44466)

theorem aux_sym_10701 : ∃ B aux_sym_6369 aux_sym_2822 : aux_sym_788, (B.Is fun o => (aux_sym_5701.D.aux_sym_7877.X o, aux_sym_5701.D.aux_sym_7877.T₀ o, aux_sym_5701.D.Y o)) ∧ aux_sym_6369.Is aux_sym_5701.D.aux_sym_7877.X ∧
    aux_sym_2822.Is aux_sym_5701.D.Y ∧
    -aux_sym_5427 ^ (-145 : ℤ) ≤ aux_sym_6129 (w.auxDef_6224 p aux_sym_5701.u') (w.auxDef_6224 p (aux_sym_6369.aux_sym_191 w.W)) ∧
    -(aux_sym_5701.D.aux_sym_1612 + aux_sym_5427 ^ (-145 : ℤ)) ≤ aux_sym_6129 (w.auxDef_6224 p (aux_sym_5701.aux_decl_342 aux_sym_5701.D.c₀)) (w.auxDef_6224 p (aux_sym_2822.aux_sym_191 w.W)) ∧
    aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (B.top w.W)) (w.auxDef_6224 p (B.aux_sym_191 w.W)) ∧
    aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (aux_sym_6369.top w.W)) (w.auxDef_6224 p (aux_sym_6369.aux_sym_191 w.W)) ∧
    aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (aux_sym_2822.top w.W)) (w.auxDef_6224 p (aux_sym_2822.aux_sym_191 w.W)) ∧
    aux_sym_6440.AuxNs5301 (w.auxDef_6224 p (aux_sym_2822.top w.W)) (w.auxDef_6224 p (aux_sym_2822.aux_sym_191 w.W)) (w.auxDef_6224 p aux_sym_5701.u') ∧
    aux_sym_6440.AuxNs5301 (w.auxDef_6224 p (aux_sym_6369.top w.W)) (w.auxDef_6224 p (aux_sym_6369.aux_sym_191 w.W)) (w.auxDef_6224 p (aux_sym_5701.aux_decl_342 aux_sym_5701.D.c₀)) := by
  classical
  obtain ⟨-, -, hX, hT₀, -, hUy, -, ha⟩ := aux_sym_5701.hD
  have hY : aux_sym_5701.D.Y = X y := hUy
  have hU : ∀ γ, AuxNs2909 (X γ) := (aux_iff_lem_1763.1 I.aux_sym_4795).1
  have aux_sym_9572 : (1 : ℝ) ≤ aux_sym_5427 := by linarith [K.fld_1559]
  have aux_sym_4786 : (0 : ℝ) ≤ aux_sym_5427 := by linarith
  obtain ⟨B, hB⟩ := AuxNs2909.aux_exists_lem_448 I.aux_sym_4795
  obtain ⟨aux_sym_6369, hBX, h_step_34770⟩ := MeasureGaloisNs5.aux_ne_lem_262 I.aux_sym_4795 x
  obtain ⟨aux_sym_2822, aux_sym_2192, h_step_42564⟩ := MeasureGaloisNs5.aux_ne_lem_262 I.aux_sym_4795 y
  have hBt : B.Is fun o => (aux_sym_5701.D.aux_sym_7877.X o, aux_sym_5701.D.aux_sym_7877.T₀ o, aux_sym_5701.D.Y o) := by
    rw [hY, hX, hT₀]
    show Setoid.ker _ = B.aux_sym_353
    rw [← show Setoid.ker (fun o γ => X γ o) = B.aux_sym_353 from hB]
    ext o o'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      have h1 : X x o = X x o' := congrArg (fun t => t.1) h
      have h2 : ∀ γ : aux_sym_1782 x y, X γ.1 o = X γ.1 o' := fun γ => congrFun (congrArg (fun t => t.2.1) h) γ
      have h3 : X y o = X y o' := congrArg (fun t => t.2.2) h
      funext γ
      by_cases hγx : γ = x
      · subst hγx; exact h1
      · by_cases h_step_32959 : γ = y
        · subst h_step_32959; exact h3
        · exact h2 ⟨γ, hγx, h_step_32959⟩
    · intro h
      rw [Prod.mk.injEq]
      refine ⟨congrFun h x, ?_⟩
      exact Prod.ext (funext fun γ => congrFun h γ.1) (congrFun h y)
  have hxr : x ∉ Set.range (Function.update pos α₀ y) := by
    rintro ⟨α, hα⟩
    by_cases h : α = α₀
    · subst h; rw [Function.update_self] at hα; exact I.hxy hα.symm
    · rw [Function.update_of_ne h] at hα
      exact h (I.aux_sym_6711 (hα.trans I.fld_1122.symm))
  have hu' : aux_sym_5701.u' = aux_sym_5701.aux_sym_5352.aux_sym_283 X := rfl
  obtain ⟨h_step_34757, h_step_16994⟩ := MeasureGaloisNs5.eq_of_alg_hom_nnreal_lem_6 w aux_sym_5701.aux_sym_5352 hU x hBX h_step_34770
  obtain ⟨h_step_10014, -⟩ := MeasureGaloisNs5.eq_of_alg_hom_nnreal_lem_6 w aux_sym_5701.aux_sym_5352 hU y aux_sym_2192 h_step_42564
  obtain ⟨h_step_11003, -⟩ := MeasureGaloisNs5.eq_of_alg_hom_nnreal_lem_6 w Λ hU x hBX h_step_34770
  obtain ⟨h_step_16334, h_step_53159⟩ := MeasureGaloisNs5.eq_of_alg_hom_nnreal_lem_6 w Λ hU y aux_sym_2192 h_step_42564
  have h_step_27524 := MeasureGaloisNs5.aux_lem_28424 w p hBX h_step_34757
  have h_step_53484 := MeasureGaloisNs5.aux_lem_28424 w p aux_sym_2192 h_step_10014
  have h_step_27298 := MeasureGaloisNs5.aux_lem_28424 w p hBX h_step_11003
  have h_step_49670 := MeasureGaloisNs5.aux_lem_28424 w p aux_sym_2192 h_step_16334
  have h_step_19063 : ∀ B' : aux_sym_788, aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (B'.top w.W)) (w.auxDef_6224 p (B'.aux_sym_191 w.W)) := fun B' => by
    have hr := of_nnreal_lem_53 w.toAuxStruct6 p B' 1
    simp only [one_smul] at hr
    exact hr
  have h_step_33009 : aux_sym_3172 ≤ aux_sym_5427 ^ (-145 : ℤ) := by
    have h1 : (sc.T ^ 5)⁻¹ = aux_sym_5427 ^ (-150 : ℤ) := by
      rw [K.T_eq, ← pow_mul, zpow_neg]
      norm_cast
    have h2 : aux_sym_5427 ^ (-150 : ℤ) ≤ aux_sym_5427 ^ (-145 : ℤ) := zpow_le_zpow_right₀ aux_sym_9572 (by norm_num)
    linarith [I.fld_2660]
  have h_step_14260 : aux_sym_2804 (aux_sym_2822.top w.W) ^ 2 ≤ sc.T ^ 2 := by
    have htop : aux_sym_9505 w.W (X y) = aux_sym_2822.top w.W := by
      simp only [aux_sym_9505, aux_sym_788.top]
      rw [show Setoid.ker (X y) = aux_sym_2822.aux_sym_353 from aux_sym_2192]
    rw [← htop, aux_eq_lem_12804 (W := w.W) (hU y).1, (hU y).H]
    have hcard : (Fintype.card (aux_sym_8728 w.D (aux_sym_4014 y)) : ℝ) = (aux_sym_4014 y : ℝ) ^ Fintype.card w.D := by
      simp [aux_sym_8728, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := I.fld_1929.2.2.2
    have h_step_14821 : aux_sym_5427 ≤ aux_sym_5427 ^ (30 * 2) := le_self_pow₀ aux_sym_9572 (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith
  have h_step_50965 : aux_sym_5701.D.aux_sym_1612 = AuxNs1686.algHomNnrealSumDef sc a y := by
    simp only [aux_sym_2505.aux_sym_1612, AuxNs1686.algHomNnrealSumDef, ha]
    rfl
  have hx0 : aux_sym_5701.aux_sym_5352.part x (X x) = 0 := by rw [aux_sym_5701.fld_1730 x hxr]; rfl
  refine ⟨B, aux_sym_6369, aux_sym_2822, hBt, hX ▸ hBX, hY ▸ aux_sym_2192, ?_, ?_, h_step_19063 B, h_step_19063 aux_sym_6369, h_step_19063 aux_sym_2822, ?_, ?_⟩
  · rw [hu', h_step_27524.2, aux_sym_876, h_step_16994, hx0, aux_eq_zero_lem_235]
    exact neg_nonpos.2 (zpow_nonneg aux_sym_4786 _)
  · rw [aux_sym_5701.aux_eq_lem_455, h_step_49670.2, aux_sym_876, h_step_53159, aux_sym_876, h_step_50965]
    have := Λ.neg_le y (X y) (hU y) aux_sym_2822 h_step_14260
    linarith
  · rw [hu']; exact h_step_53484.1
  · rw [aux_sym_5701.aux_eq_lem_455]; exact h_step_27298.1

end AuxNs634

end aux_sym_9833.Field.AuxNs305.AuxNs6869
