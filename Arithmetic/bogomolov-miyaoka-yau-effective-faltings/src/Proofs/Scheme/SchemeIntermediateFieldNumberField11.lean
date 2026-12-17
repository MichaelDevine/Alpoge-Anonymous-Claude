import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace AuxNs5815

theorem of_derivation_lem_286 {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
    (D : Derivation k L L) (y : L) (h : D y = 1) : Transcendental k y := by
  intro halg
  have hirr := minpoly.irreducible halg.isIntegral
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k y
    (IsAlgClosed.degree_eq_one_of_irreducible k hirr)
  rw [← hc, Derivation.map_algebraMap] at h
  exact zero_ne_one h

end AuxNs5815

theorem AuxNs5815 : auxDef_10111 := by
  intro cl sk h_step_26114
  intro E K₁ _ _ _ _ hff K _ _ _ _ _ _ _ _ X d hadj hx hd F _ _ n C σ m φ t hm ht hC h_step_42243
  intro Y q p i hY hi hp
  have : IsAlgClosed aux_sym_7787 := AuxNs699.fld_78 (k := aux_sym_7787) (F := K)
  obtain ⟨t', ht'⟩ := hC _ hY
  have hYX : Y.D = Y.D X.x • X.D := cl.fld_949 aux_sym_7787 K X.D Y.D X.x X.hD
  have hdt : d t = 1 := by
    apply (algebraMap K₁ K).injective
    rw [← hd, ht, X.hD, map_one]
  have h1 : Y.D X.x * algebraMap K₁ K (d t') = 1 := by
    have := congrArg (fun D : Derivation aux_sym_7787 K K => D Y.x) hYX
    simp only [Derivation.smul_apply, smul_eq_mul] at this
    rw [← hd, ht', ← this, Y.hD]
  have h_step_49194 : d t' ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at h1
    exact zero_ne_one h1
  set ψ : K₁ := (d t')⁻¹ with hψ
  have h_step_22824 : algebraMap K₁ K ψ = Y.D X.x := by
    rw [hψ, map_inv₀]
    exact (eq_inv_of_mul_eq_one_left h1).symm
  have hd' : ∀ a, Y.D (algebraMap K₁ K a) = algebraMap K₁ K ((ψ • d) a) := by
    intro a
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, h_step_22824, ← hd]
    conv_lhs => rw [hYX]
    rfl
  have h_step_6022 : Y.x ∈ Set.range (algebraMap K₁ K) := ⟨t', ht'⟩
  have aux_sym_6778 : Transcendental E t' := by
    have h := AuxNs5815.of_derivation_lem_286 Y.D Y.x Y.hD
    rw [← ht'] at h
    exact (transcendental_algebraMap_iff (algebraMap K₁ K).injective).mp
      (Transcendental.of_tower_top E (L := aux_sym_7787) h)
  have hp' : Polynomial.aeval (IntermediateField.AdjoinSimple.gen aux_sym_7787 Y.x) p =
      Algebra.trace aux_sym_7787⟮Y.x⟯ K
        ((algebraMap K₁ K (φ * ψ ^ m) * Polynomial.aeval Y.x q ^ m) ^ i) := by
    rw [hp]
    congr 2
    rw [RingHom.map_mul, RingHom.map_pow, h_step_22824]
    ring
  have hT := h_step_26114 E K₁ hff K Y (ψ • d) hadj h_step_6022 hd' σ m i (φ * ψ ^ m) t' q p hm hi ht' hp'
  have hD : KaehlerDifferential.D E K₁ t = ψ • KaehlerDifferential.D E K₁ t' := by
    obtain ⟨-, ⟨s, hs⟩, hbij⟩ := sk.aux_sym_4098 E K₁ hff.1
    obtain ⟨a, ha⟩ := (hbij s hs).2 (KaehlerDifferential.D E K₁ t)
    obtain ⟨b, hb⟩ := (hbij s hs).2 (KaehlerDifferential.D E K₁ t')
    beta_reduce at ha hb
    have aux_sym_10896 := congrArg d.liftKaehlerDifferential ha
    have aux_sym_8738 := congrArg d.liftKaehlerDifferential hb
    simp only [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] at aux_sym_10896 aux_sym_8738
    have aux_sym_989 : b ≠ 0 := by intro h0; rw [h0, zero_mul] at aux_sym_8738; exact h_step_49194 aux_sym_8738.symm
    have h_step_46666 : a = (d s)⁻¹ :=
      eq_inv_of_mul_eq_one_left (aux_sym_10896.trans hdt)
    rw [← ha, ← hb, smul_smul]
    congr 1
    rw [h_step_46666, hψ, ← aux_sym_8738, mul_inv, mul_comm b⁻¹, mul_assoc, inv_mul_cancel₀ aux_sym_989, mul_one]
  have h_step_366 := sk.fld_349 E K₁ hff (σ.comp (algebraMap E aux_sym_7787)) m t' t φ ψ (by omega) aux_sym_6778 hD
  rw [h_step_366] at h_step_42243
  exact hT.trans h_step_42243

end aux_sym_5167.AuxNs6225.Scheme
