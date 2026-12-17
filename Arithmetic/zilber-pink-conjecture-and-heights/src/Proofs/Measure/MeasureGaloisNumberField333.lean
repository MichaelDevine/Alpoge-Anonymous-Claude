module
public import Proofs.Measure.MeasureGaloisNumberField285
public import Proofs.Measure.MeasureGaloisNumberField277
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

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.aux_sym_10159.AuxNs3431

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

theorem eq_of_alg_hom_nnreal_lem_2 (sc : AuxStruct286) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (aux_sym_744 : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : AuxNs1686.algHomNnrealSumDef sc (AuxNs1686.algHomNnrealDef_2 pos σ aux_sym_744) γ = integralNnrealFinsetDef_3 sc.n (Function.extend pos aux_sym_744 0 γ) := by
  unfold AuxNs1686.algHomNnrealSumDef
  rw [Finset.sum_eq_single σ]
  · simp [AuxNs1686.algHomNnrealDef_2]
  · intro τ' _ h
    simp [AuxNs1686.algHomNnrealDef_2, h, integralNnrealFinsetDef_3]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem aux_injective_lem_81 {κ ν : Type} [DecidableEq κ] {pos : κ → ν} (hpos : Function.Injective pos) (α₀ : κ)
    {y : ν} (hy : y ∉ Set.range pos) : Function.Injective (Function.update pos α₀ y) := by
  intro a b h
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨b, h.symm⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨a, h⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact hpos h

theorem aux_le_lem_1428 {aux_sym_5427 T : ℝ} (hT : T = aux_sym_5427 ^ 30) (aux_sym_9572 : 1 ≤ aux_sym_5427) : (T ^ 5)⁻¹ ≤ aux_sym_5427 ^ (-145 : ℤ) := by
  have h1 : (T ^ 5)⁻¹ = aux_sym_5427 ^ (-150 : ℤ) := by
    rw [hT, ← pow_mul, zpow_neg]
    norm_cast
  rw [h1]
  exact zpow_le_zpow_right₀ aux_sym_9572 (by norm_num)

end aux_sym_9833.Field.AuxNs305.AuxNs6869.aux_sym_10159.AuxNs3431

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace aux_sym_10159

variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ} {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172}
  {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi'} {h_step_44466 : L ≃ₐ[ℚ] L} (aux_sym_5701 : AuxNs634 I h_step_44466)

theorem AuxNs3431.aux_le_lem_3736 (z : ν) (hz : K.AuxNs421 (aux_sym_4014 z)) (h_step_28804 : AuxNs2909 (X z)) {B : aux_sym_788} (hB : B.Is (X z)) :
    aux_sym_9505 (w.A.res p.1.P) (X z) = w.auxDef_6224 p (B.top w.W) ∧ aux_sym_2804 (B.top w.W) ^ 2 ≤ sc.T ^ 2 := by
  have aux_sym_9572 : (1 : ℝ) ≤ aux_sym_5427 := by linarith [K.fld_1559]
  have htop : aux_sym_9505 w.W (X z) = B.top w.W := by
    simp only [aux_sym_9505, aux_sym_788.top]
    rw [show Setoid.ker (X z) = B.aux_sym_353 from hB]
  refine ⟨?_, ?_⟩
  · rw [← htop]
    exact (aux_eq_lem_6944 w.toAuxStruct6 p (aux_sym_788.Is.aux_decl_367 hB)).symm
  · rw [← htop, aux_eq_lem_12804 (W := w.W) h_step_28804.1, h_step_28804.H]
    have hcard : (Fintype.card (aux_sym_8728 w.D (aux_sym_4014 z)) : ℝ) = (aux_sym_4014 z : ℝ) ^ Fintype.card w.D := by
      simp [aux_sym_8728, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := hz.2.2.2
    have h_step_14821 : aux_sym_5427 ≤ aux_sym_5427 ^ (30 * 2) := le_self_pow₀ aux_sym_9572 (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith

theorem aux_le_lem_7492 : aux_sym_6129 (w.auxDef_6224 p (aux_sym_5701.aux_decl_342 aux_sym_5701.D.c₀)) (aux_sym_5701.D.aux_sym_7528 aux_sym_5701.D.aux_sym_7877.X) ≤ aux_sym_5701.D.sumDef_92 + aux_sym_5427 ^ (-145 : ℤ) := by
  classical
  have hX : aux_sym_5701.D.aux_sym_7877.X = X x := aux_sym_5701.hD.2.2.1
  have hU : ∀ γ, AuxNs2909 (X γ) := (aux_iff_lem_1763.1 I.aux_sym_4795).1
  have aux_sym_9572 : (1 : ℝ) ≤ aux_sym_5427 := by linarith [K.fld_1559]
  obtain ⟨aux_sym_6369, hBX, h_step_34770⟩ := AuxNs3431.aux_ne_lem_262 I.aux_sym_4795 x
  obtain ⟨kX, iX⟩ := AuxNs3431.eq_of_alg_hom_nnreal_lem_6 w Λ hU x hBX h_step_34770
  have aux_sym_2140 := AuxNs3431.aux_lem_28424 w p hBX kX
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (aux_sym_6369.top w.W)) (w.auxDef_6224 p (aux_sym_6369.aux_sym_191 w.W)) := by
    have hr := of_nnreal_lem_53 w.toAuxStruct6 p aux_sym_6369 1
    simp only [one_smul] at hr
    exact hr
  obtain ⟨h_step_9688, h_step_14260⟩ := AuxNs3431.aux_le_lem_3736 (K := K) x I.fld_646 (hU x) hBX
  have h_step_39083 : aux_sym_5701.D.aux_sym_7528 aux_sym_5701.D.aux_sym_7877.X = w.auxDef_6224 p (aux_sym_6369.top w.W) := by
    show aux_sym_9505 (w.A.res p.1.P) aux_sym_5701.D.aux_sym_7877.X = _
    rw [hX]
    exact h_step_9688
  have hm : aux_sym_5701.D.sumDef_92 = AuxNs1686.algHomNnrealSumDef sc a x := by
    simp only [aux_sym_2505.sumDef_92]
    exact AuxNs2624.sum_eq_lem_720 aux_sym_5701.hD
  have h_step_33009 : aux_sym_3172 ≤ aux_sym_5427 ^ (-145 : ℤ) := I.fld_2660.trans (AuxNs3431.aux_le_lem_1428 K.T_eq aux_sym_9572)
  have aux_sym_5649 : aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X)) (w.auxDef_6224 p (aux_sym_6369.top w.W)) + aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X)) (w.auxDef_6224 p (aux_sym_6369.aux_sym_191 w.W))
      = 0 := aux_sym_6440.aux_sym_9799.aux_sym_187 h_step_19063 aux_sym_2140.1
  have hneg := Λ.neg_le x (X x) (hU x) aux_sym_6369 h_step_14260
  have e1 : aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X)) (w.auxDef_6224 p (aux_sym_6369.aux_sym_191 w.W)) = aux_sym_6129 (Λ.part x (X x)) (aux_sym_6369.aux_sym_191 w.W) := by
    rw [aux_sym_2140.2, aux_sym_876, iX, aux_sym_876]
  rw [h_step_39083, aux_sym_5701.aux_eq_lem_455, hm]
  linarith

theorem aux_le_lem_7550 : aux_sym_6129 (w.auxDef_6224 p aux_sym_5701.u') (aux_sym_5701.D.aux_sym_7528 aux_sym_5701.D.Y) ≤ aux_sym_5701.E.sumDef_92 + aux_sym_5427 ^ (-145 : ℤ) := by
  classical
  have hY : aux_sym_5701.D.Y = X y := aux_sym_5701.hD.2.2.2.2.2.1
  have hU : ∀ γ, AuxNs2909 (X γ) := (aux_iff_lem_1763.1 I.aux_sym_4795).1
  have aux_sym_9572 : (1 : ℝ) ≤ aux_sym_5427 := by linarith [K.fld_1559]
  obtain ⟨aux_sym_2822, aux_sym_2192, h_step_42564⟩ := AuxNs3431.aux_ne_lem_262 I.aux_sym_4795 y
  obtain ⟨kY, iY⟩ := AuxNs3431.eq_of_alg_hom_nnreal_lem_6 w aux_sym_5701.aux_sym_5352 hU y aux_sym_2192 h_step_42564
  have aux_sym_10653 := AuxNs3431.aux_lem_28424 w p aux_sym_2192 kY
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (aux_sym_2822.top w.W)) (w.auxDef_6224 p (aux_sym_2822.aux_sym_191 w.W)) := by
    have hr := of_nnreal_lem_53 w.toAuxStruct6 p aux_sym_2822 1
    simp only [one_smul] at hr
    exact hr
  obtain ⟨h_step_9688, h_step_14260⟩ := AuxNs3431.aux_le_lem_3736 (K := K) y I.fld_1929 (hU y) aux_sym_2192
  have h_step_39083 : aux_sym_5701.D.aux_sym_7528 aux_sym_5701.D.Y = w.auxDef_6224 p (aux_sym_2822.top w.W) := by
    show aux_sym_9505 (w.A.res p.1.P) aux_sym_5701.D.Y = _
    rw [hY]
    exact h_step_9688
  have hinj := AuxNs3431.aux_injective_lem_81 I.aux_sym_6711 α₀ I.fld_915
  have aux_sym_9549 := hinj.extend_apply (algHomNnrealDef_3 K) 0 α₀
  rw [Function.update_self] at aux_sym_9549
  have h_step_28654 : AuxNs1686.algHomNnrealSumDef sc (AuxNs1686.algHomNnrealDef_2 (Function.update pos α₀ y) σ (algHomNnrealDef_3 K)) y =
      integralNnrealFinsetDef_3 sc.n (algHomNnrealDef_3 K α₀) := by
    rw [AuxNs3431.eq_of_alg_hom_nnreal_lem_2, aux_sym_9549]
  have hE : aux_sym_5701.E.sumDef_92 = integralNnrealFinsetDef_3 sc.n (algHomNnrealDef_3 K α₀) := by
    simp only [aux_sym_2505.sumDef_92]
    rw [AuxNs2624.sum_eq_lem_720 aux_sym_5701.hE, AuxNs3431.eq_of_alg_hom_nnreal_lem_2, ← I.fld_1122, I.aux_sym_6711.extend_apply]
  have h_step_29386 : (sc.T ^ 5)⁻¹ ≤ aux_sym_5427 ^ (-145 : ℤ) := AuxNs3431.aux_le_lem_1428 K.T_eq aux_sym_9572
  have hu' : aux_sym_5701.u' = aux_sym_5701.aux_sym_5352.aux_sym_283 X := rfl
  have aux_sym_5649 : aux_sym_6129 (w.auxDef_6224 p (aux_sym_5701.aux_sym_5352.aux_sym_283 X)) (w.auxDef_6224 p (aux_sym_2822.top w.W)) +
      aux_sym_6129 (w.auxDef_6224 p (aux_sym_5701.aux_sym_5352.aux_sym_283 X)) (w.auxDef_6224 p (aux_sym_2822.aux_sym_191 w.W)) = 0 := aux_sym_6440.aux_sym_9799.aux_sym_187 h_step_19063 aux_sym_10653.1
  have hneg := aux_sym_5701.aux_sym_5352.neg_le y (X y) (hU y) aux_sym_2822 h_step_14260
  rw [h_step_28654] at hneg
  have e1 : aux_sym_6129 (w.auxDef_6224 p (aux_sym_5701.aux_sym_5352.aux_sym_283 X)) (w.auxDef_6224 p (aux_sym_2822.aux_sym_191 w.W)) = aux_sym_6129 (aux_sym_5701.aux_sym_5352.part y (X y)) (aux_sym_2822.aux_sym_191 w.W) := by
    rw [aux_sym_10653.2, aux_sym_876, iY, aux_sym_876]
  rw [h_step_39083, hu', hE]
  linarith

end aux_sym_10159

end aux_sym_9833.Field.AuxNs305.AuxNs6869
