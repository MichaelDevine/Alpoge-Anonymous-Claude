module
public import Proofs.ArtinGalois.LocArtinGaloisNs950
public import Proofs.WittSubspace.LocEqCoprime4

@[expose] public section

noncomputable section
open NumberField IsDedekindDomain Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.Loc

theorem Arithmetic2.WittSubspaceWeightNs10.Loc.val_le_lem_180 : Arithmetic2.WittSubspaceWeightNs10.Loc.PadicValStruct := by
  unfold Arithmetic2.WittSubspaceWeightNs10.Loc.PadicValStruct Arithmetic2.WittSubspaceWeightNs10.Loc.ArtinGaloisNs3068
  intro L _ _ w q V x hw hV hint
  have h1 : w.valuation L ((V : L) * x) ≤ 1 := by
    have e : (V : L) * x = algebraMap (𝓞 L) L (⟨(V : L) * x, hint⟩ : 𝓞 L) := rfl
    rw [e]
    exact w.valuation_le_one _
  rw [map_mul, padic_val_val_eq_lem_8 hw hV.ne'] at h1
  have ha : w.valuation L (q : L) ^ padicValNat q V ≠ 0 :=
    pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero))
  calc w.valuation L x
      = (w.valuation L (q : L) ^ padicValNat q V)⁻¹ *
          (w.valuation L (q : L) ^ padicValNat q V * w.valuation L x) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ ≤ (w.valuation L (q : L) ^ padicValNat q V)⁻¹ * 1 := by gcongr
    _ = w.valuation L ((q : L) ^ (-(padicValNat q V : ℤ))) := by
        rw [mul_one, map_zpow₀, zpow_neg, zpow_natCast]
