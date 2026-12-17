import Mathlib
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Finset.FinsetCardSum87
import Proofs.General.CardEq5
import Proofs.General.CardEq2
import Proofs.Galois.GaloisNumberFieldPlace42
import Proofs.NumberField.NumberFieldPlaceFinsetEq4
import Proofs.Galois.GaloisNumberFieldIdealLt
import Proofs.Galois.GaloisNumberFieldSubmodule3
import Proofs.Galois.GaloisNumberFieldSubmodule2

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open AuxNs288.AuxNs3766.AuxNs3193

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma aux_eq_lem_7649 {B : Type*} [AddCommGroup B] (ψ : AddMonoid.End B)
    (H : AddSubgroup B) (h : ∀ x ∈ H, ψ x ∈ H) (n : ℕ) (a : H) :
    (((AuxNs288.AuxNs3766.AuxNs5869.AuxNs220.auxDef_1666 ψ H h) ^ n) a : B) = (ψ ^ n) a := by
  induction n generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    show (((AuxNs288.AuxNs3766.AuxNs5869.AuxNs220.auxDef_1666 ψ H h) ^ m)
      (AuxNs288.AuxNs3766.AuxNs5869.AuxNs220.auxDef_1666 ψ H h a) : B) = (ψ ^ m) (ψ a)
    rw [ih]
    rfl

theorem subgroup_eq_of_ideal_i_inf_lem (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (W : Subgroup Mˣ)
    (h_step_25684 : ∀ w ∈ W, Units.map (σ : M →* M) w ∈ W)
    (h_step_30850 : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → W ≤ idealSubgroupDef M Q 0)
    (h_step_15942 : ∃ k : ℕ,
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), idealSubgroupDef M Q k) ≤ W) :
    auxDef_12612 (auxDef_4181 (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => h_step_25684 w hw))
        (orderOf σ) ∧
      cardDef_7 (auxDef_4181 (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => h_step_25684 w hw))
        (orderOf σ) = ((orderOf σ / idealCardDef K M p : ℕ) : ℚ) := by
  obtain ⟨π, hπ, h_step_24119, aux_sym_6778, hfin, h_step_25605, h_step_1674⟩ := AuxNs6527.ideal_comap_lt_of_subgroup_lem σ hσ p hp
  obtain ⟨φ, h_step_22458, h_step_8811, h_step_27194⟩ := AuxNs6527.ideal_iff_of_comap_lem σ p hp π hπ
  obtain ⟨k, hk⟩ := h_step_15942
  set n := orderOf σ with h_step_51294
  have hn : 0 < n := orderOf_pos σ
  set h_step_30385 : Mˣ ⧸ W →* Mˣ ⧸ W := QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => h_step_25684 w hw
    with h_step_6524
  have h_step_13573 : W ≤ φ.ker := by
    intro w hw
    rw [MonoidHom.mem_ker, h_step_8811]
    intro Q
    exact h_step_30850 Q.1 Q.2.1 Q.2.2 hw
  set L : Mˣ ⧸ W →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    QuotientGroup.lift W φ h_step_13573 with hL
  let aux_sym_9892 : Additive (Mˣ ⧸ W) →+ ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    { toFun := fun x => Multiplicative.toAdd (L (Additive.toMul x))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hgB : ∀ x : Mˣ, aux_sym_9892 (Additive.ofMul (QuotientGroup.mk x)) = Multiplicative.toAdd (φ x) := by
    intro x
    rfl
  have h_step_31218 : ∀ x : Mˣ, auxDef_4181 h_step_30385 (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (σ : M →* M) x)) := fun x => rfl
  have h_step_25556 : ∀ (m : ℕ) (x : Mˣ), ((auxDef_4181 h_step_30385) ^ m) (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (((σ ^ m : Gal(M/K)) : M →* M)) x)) := by
    intro m
    induction m with
    | zero =>
      intro x
      have : Units.map (((σ ^ 0 : Gal(M/K)) : M →* M)) x = x := by
        ext
        simp
      rw [this]
      rfl
    | succ m ih =>
      intro x
      rw [pow_succ]
      show ((auxDef_4181 h_step_30385) ^ m) (auxDef_4181 h_step_30385 (Additive.ofMul (QuotientGroup.mk x))) = _
      rw [h_step_31218, ih]
      congr 2
  have hB : (auxDef_4181 h_step_30385) ^ n = 1 := by
    ext b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show ((auxDef_4181 h_step_30385) ^ n) (Additive.ofMul (QuotientGroup.mk x)) = Additive.ofMul (QuotientGroup.mk x)
      rw [h_step_25556]
      congr 2
      ext
      simp [h_step_51294, pow_orderOf_eq_one]
  have h_step_27942 : ∀ b, aux_sym_9892 (auxDef_4181 h_step_30385 b) = AuxNs288.AuxNs3766.AuxNs5869.AuxNs220.auxDef_2812 π (aux_sym_9892 b) := by
    intro b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show aux_sym_9892 (auxDef_4181 h_step_30385 (Additive.ofMul (QuotientGroup.mk x))) =
        AuxNs288.AuxNs3766.AuxNs5869.AuxNs220.auxDef_2812 π (aux_sym_9892 (Additive.ofMul (QuotientGroup.mk x)))
      rw [h_step_31218, hgB, hgB, h_step_27194]
      rfl
  set A : AddSubgroup (Additive (Mˣ ⧸ W)) := aux_sym_9892.ker with h_step_49589
  have h_step_6495 : ∀ a ∈ A, auxDef_4181 h_step_30385 a ∈ A := by
    intro a ha
    rw [AddMonoidHom.mem_ker] at ha ⊢
    rw [h_step_27942, ha, map_zero]
  set σA := AuxNs288.AuxNs3766.AuxNs5869.AuxNs220.auxDef_1666 (auxDef_4181 h_step_30385) A h_step_6495 with h_step_27709
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun a => Subtype.ext ?_
    have h := aux_eq_lem_7649 (auxDef_4181 h_step_30385) A h_step_6495 n a
    rw [hB] at h
    exact h
  have h_step_30808 : Finite A := by
    have := AuxNs6527.ideal_i_inf_eq_lem (K := K) (M := M) p hp k
    let U := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), idealSubgroupDef M Q 0
    let V := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), idealSubgroupDef M Q k
    let aux_sym_2052 : U →* Mˣ ⧸ W := (QuotientGroup.mk' W).comp U.subtype
    have hV : V.subgroupOf U ≤ aux_sym_2052.ker := by
      intro u hu
      rw [Subgroup.mem_subgroupOf] at hu
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff _).mpr (hk hu)
    let aux_sym_11010 := QuotientGroup.lift (V.subgroupOf U) aux_sym_2052 hV
    have hrange : (Additive.ofMul '' Set.range aux_sym_11010).Finite := (Set.finite_range aux_sym_11010).image _
    have hsub : (A : Set (Additive (Mˣ ⧸ W))) ⊆ Additive.ofMul '' Set.range aux_sym_11010 := by
      intro a ha
      induction a using QuotientGroup.induction_on with
      | H x =>
        have h0 : aux_sym_9892 (Additive.ofMul (QuotientGroup.mk x)) = 0 := AddMonoidHom.mem_ker.mp ha
        rw [hgB] at h0
        have h1 : φ x = 1 := h0
        have hx : x ∈ U := by
          rw [Subgroup.mem_iInf]
          intro Q
          rw [Subgroup.mem_iInf]
          intro hQ
          exact (h_step_8811 x).mp h1 ⟨Q, hQ⟩
        exact ⟨QuotientGroup.mk x, ⟨QuotientGroup.mk ⟨x, hx⟩, rfl⟩, rfl⟩
    exact (hrange.subset hsub).to_subtype
  have := h_step_30808
  have := hfin
  have aux_sym_8036 : Nonempty {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    (Nat.card_pos_iff.mp h_step_25605).1
  have h_step_2914 := AuxNs288.AuxNs3766.AuxNs3193.aux_eq_lem_8756 σA n hA
  have h_step_3546 := AuxNs288.AuxNs3766.AuxNs5869.AuxNs220.card_prod_eq_lem_5 π n hn h_step_24119 (fun _ => ())
    (fun _ => rfl) (fun _ => ⟨aux_sym_8036.some, rfl⟩) (fun x y _ => aux_sym_6778 x y)
  have hgsurj : Function.Surjective aux_sym_9892 := by
    intro v
    obtain ⟨x, hx⟩ := h_step_22458 (Multiplicative.ofAdd v)
    exact ⟨Additive.ofMul (QuotientGroup.mk x), by rw [hgB, hx]; rfl⟩
  have h_step_49974 : Function.Exact A.subtype aux_sym_9892 := by
    intro y
    constructor
    · intro h
      exact ⟨⟨y, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.2
  have hex := (AuxNs288.AuxNs3766.AuxNs3193.aux_eq_lem_7582 σA (auxDef_4181 h_step_30385) (AuxNs288.AuxNs3766.AuxNs5869.AuxNs220.auxDef_2812 π)
    n A.subtype aux_sym_9892 Subtype.val_injective hgsurj h_step_49974 (fun a => rfl) h_step_27942 hA hB h_step_3546.1).1
    h_step_2914.1 h_step_3546.2.1
  refine ⟨hex.1, ?_⟩
  rw [hex.2, h_step_2914.2, h_step_3546.2.2, one_mul, Fintype.prod_unique]
  have hc : Nat.card {x : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} //
      (fun _ => ()) x = (default : Unit)} = idealCardDef K M p :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))
  rw [hc, Nat.cast_div h_step_1674 (by exact_mod_cast h_step_25605.ne')]

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
