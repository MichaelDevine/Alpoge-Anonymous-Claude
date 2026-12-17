module
public import Proofs.MvPolynomial.MvpolyPolyCard4
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe16
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe23
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly122
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEqZero10
public import Proofs.MvPolynomial.MvpolyFinsetOption2
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly127
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly122
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomLe5
public import Proofs.MvPolynomial.MvpolyPolyIdealInjective
public import Proofs.Polynomial.PolyRingHomAlgHomEq3
public import Proofs.MvPolynomial.MvpolyComplexNormEq
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe3
public import Proofs.Derivation.DerivationMvpolyIdealEq4
public import Proofs.Derivation.DerivationMvpolyFinset3
public import Proofs.MvPolynomial.MvpolyPolyMatrix125
public import Proofs.NumberField.NumberFieldMvpolyPoly83
public import Proofs.MvPolynomial.MvpolyMatrixDet160
public import Proofs.Galois.GaloisIntermediateFieldPoly4
public import Proofs.Matrix.MatrixFinsetSum9
public import Proofs.Derivation.DerivationMatrixFinset
public import Proofs.Matrix.MatrixFinsetSum10
public import Proofs.MvPolynomial.MvpolyPolyLe
public import Proofs.NumberField.NumberFieldAlgHomFinsetEq
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq19

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs239
open aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs6472

def AuxNs4698 (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, (∀ b, G₀ b ≤ G b) → P G

def auxDef_1087 : ℕ → ℕ := auxDef_9738 IntermediateFieldDerivationNs35.auxDef_532 auxDef_4738

def auxDef_9245 (field exchange coords : ℕ → ℕ) (b : ℕ) : ℕ :=
  field b + exchange b + auxDef_6040 coords b + auxDef_1087 b + IntermediateFieldMvpolyNs19.auxDef_5779 IntermediateFieldDerivationNs35.auxDef_532 auxDef_1087 b

def auxDef_2302 (aux_sym_7831 height data extra : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (aux_sym_7831 i + auxDef_3428 i + height i + data i + extra i + 100 * (i + 1) ^ 5)

theorem aux_lem_19636 : mvpolyCoeffDef_16 := aux_lem_21471 aux_lem_19055

theorem aux_lem_16790 : polyTraceFinrankDef := aux_lem_22430 aux_lem_7820 aux_lem_19636

theorem aux_lem_6908 : AuxNs6562 IntermediateFieldDerivationNs35.auxDef_532 := by
  intro X b s K _ 𝒟 hX hs hK
  refine ⟨fun f hf => ⟨IntermediateFieldDerivationNs35.aux_lem_25119 hX hf, fun i => ?_⟩, fun v aux_sym_6589 => ?_, fun ι _ v P hι aux_sym_6589 hP => ?_⟩
  · exact IntermediateFieldMvpolyNs3.aux_lem_16190 aux_lem_7820 hX
      (IntermediateFieldDerivationNs35.of_finrank_lem_9 aux_lem_7820 aux_lem_28497 aux_lem_16790 aux_lem_17414 hX 𝒟 i hs hK hf)
      (by unfold IntermediateFieldDerivationNs35.auxDef_532; omega)
  · exact IntermediateFieldMvpolyNs3.aux_lem_16190 aux_lem_7820 hX
      (IntermediateFieldDerivationNs35.det_of_finrank_lem aux_lem_7820 aux_lem_28497 aux_lem_16790 aux_lem_17414 hX 𝒟 hs hK v aux_sym_6589)
      (by unfold IntermediateFieldDerivationNs35.auxDef_532; omega)
  · exact IntermediateFieldMvpolyNs3.aux_lem_16190 aux_lem_7820 hX (IntermediateFieldDerivationNs35.aeval_of_mvpoly_card_lem_2 aux_lem_7820 hX v P hι aux_sym_6589 hP)
      (by unfold IntermediateFieldDerivationNs35.auxDef_532; omega)

theorem aux_lem_1409 : mvpolyOptionAevalDef_2 auxDef_4738 := fun d b =>
  ⟨mvpolyFinsetOptionDef_4 b, mvpolyFinsetOptionDef_4 b ^ d.factorial, aux_lem_6174 b, aux_lem_8353 b, fun K _ ζ x =>
    ⟨option_aeval_lem ζ x b, by rw [map_pow, option_aeval_lem]; rfl⟩⟩

theorem aux_lem_2268 : AuxNs4698 auxDef_1087 complexDef_369 := by
  intro G hG X b₀ b s d t c 𝔽 hX hb₀ hs hd a
  have mono : Monotone auxDef_4738 := fun _ _ h =>
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.factorial_le h) 3)
  obtain ⟨h₁, h₂⟩ := of_complex_lem_461 aux_lem_7820 aux_lem_15165 aux_lem_6908 aux_lem_1409 mono
    𝔽 hX hb₀ hs hd a
  exact ⟨IntermediateFieldMvpolyNs3.aux_lem_16190 aux_lem_7820 hX (aux_lem_25909 hX h₂) (hG b),
    IntermediateFieldMvpolyNs3.aux_lem_16190 aux_lem_7820 hX (aux_lem_25909 hX h₁) (hG b)⟩

theorem aux_lem_11893 : AuxNs4698 (IntermediateFieldMvpolyNs19.auxDef_5779 IntermediateFieldDerivationNs35.auxDef_532 auxDef_1087) complexFinsetDef_11 := by
  intro G hG X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  obtain ⟨h₀, h₁⟩ := IntermediateFieldMvpolyNs19.ne_zero_of_complex_finset_lem_4 aux_lem_28497 aux_lem_7820 aux_lem_6908
    (aux_lem_2268 _ fun _ => le_rfl) X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  exact ⟨h₀, IntermediateFieldMvpolyNs3.aux_lem_16190 aux_lem_7820 hX h₁ (hG b)⟩

theorem aux_lem_23743 {field exchange coords : ℕ → ℕ} (hF : AuxNs4698 field numberFieldFinrankDef_95)
    (hE : AuxNs4698 exchange mvpolyOptionDef_21) (hC : polyAevalDef_3 coords) :
    AuxNs4698 (auxDef_8008 (auxDef_9245 field exchange coords)) galoisNumberFieldMatrixDef := fun _ hG =>
  aux_lem_24936 aux_lem_7820 aux_lem_28497 (hF _ fun b => by unfold auxDef_9245; omega) aux_lem_15165
    (aux_lem_23843 _ aux_lem_17414 (hE _ fun b => by unfold auxDef_9245; omega))
    (aux_lem_2920 aux_lem_7820 aux_sym_4325 aux_lem_19636 aux_lem_16790 hC fun b => by unfold auxDef_9245; omega)
    (aux_lem_2268 _ fun b => by unfold auxDef_9245; omega)
    (aux_lem_11893 _ fun b => by unfold auxDef_9245; omega) aux_lem_3861 (aux_lem_7183 aux_lem_9111)
    (aux_lem_10598 aux_lem_17414 aux_lem_24631 aux_lem_6730 aux_lem_10614) hG

theorem aux_lem_14194 : AuxNs4698 auxDef_3428 numberFieldFinrankLogDef_69 := by
  intro G hG X b d F _ _ x₀ hd hX hb S
  refine (log_lt_of_number_field_finrank_lem X b d F x₀ hd hX hb S).trans_le ?_
  have aux_sym_5417 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) aux_sym_5417

theorem aux_lem_25307 {aux_sym_10288 aux_sym_7831 height data : ℕ → ℕ} {aux_sym_7575 : ℕ → ℕ → ℕ} (hV : AuxNs3934 aux_sym_10288 aux_sym_7575)
    (hD : AuxNs4698 aux_sym_7831 AuxNs3049) (hH : AuxNs4698 height numberFieldFinrankLogDef_93) (hA : AuxNs4698 data galoisNumberFieldMatrixDef) (hP : AuxNs4039)
    (d n : ℕ) :
    aux_sym_4157.SharpInequalityAtInternal d (1 / (n + 1)) (auxDef_10187 (auxDef_2302 aux_sym_7831 height data fun b => aux_sym_10288 (auxDef_7229 b))
      (fun b m => 2 * auxDef_7485 auxDef_7229 aux_sym_7575 b m) d n) := by
  have hle : ∀ b, aux_sym_7831 b + auxDef_3428 b + height b + data b + aux_sym_10288 (auxDef_7229 b) + 100 * (b + 1) ^ 5 ≤
      auxDef_2302 aux_sym_7831 height data (fun b => aux_sym_10288 (auxDef_7229 b)) b := fun b =>
    Finset.single_le_sum (f := fun i => aux_sym_7831 i + auxDef_3428 i + height i + data i + aux_sym_10288 (auxDef_7229 i) +
      100 * (i + 1) ^ 5) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ b)
  have hmono : Monotone (auxDef_2302 aux_sym_7831 height data fun b => aux_sym_10288 (auxDef_7229 b)) := fun _ _ h =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))
  have hsum : ∀ b, aux_sym_7831 b + auxDef_3428 b + height b + data b + aux_sym_10288 (auxDef_7229 b) ≤
      auxDef_2302 aux_sym_7831 height data (fun b => aux_sym_10288 (auxDef_7229 b)) b := fun b => (Nat.le_add_right _ _).trans (hle b)
  exact aux_lem_30701 hV aux_lem_8846 aux_lem_25128 hmono (fun b => (Nat.le_add_left _ _).trans (hle b))
    (fun b => (Nat.le_add_left _ _).trans (hsum b)) (hD _ fun b => le_trans (by omega) (hsum b))
    (aux_lem_14194 _ fun b => le_trans (by omega) (hsum b)) (hH _ fun b => le_trans (by omega) (hsum b))
    (hA _ fun b => le_trans (by omega) (hsum b)) hP aux_lem_19205 aux_lem_31361 d n

end aux_sym_5167.aux_sym_10678.AuxNs239
