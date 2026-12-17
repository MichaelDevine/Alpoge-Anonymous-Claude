import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Finset.FinsetCardSum87
import Proofs.Galois.GaloisNumberFieldPlace42
import Proofs.Galois.GaloisNumberFieldPlaceIff7
import Proofs.General.CardEq2
import Proofs.General.CardComapIff
import Proofs.Finset.FinsetSumProdNonempty
import Proofs.NumberField.NumberFieldPlaceFinsetEq4
import Proofs.Galois.GaloisNumberFieldPlaceEq47
import Proofs.Galois.GaloisNumberFieldPlaceEq27
import Proofs.NumberField.NumberFieldPlaceFinrank71

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace AuxNs220

open NumberField NumberField.InfinitePlace AuxNs3193

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma aux_eq_lem_301 {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((auxDef_1666 φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc (((auxDef_1666 φ H h) ^ (k + 1)) x : A)
        = (((auxDef_1666 φ H h) ^ k) (auxDef_1666 φ H h x) : A) := by rw [pow_succ]; rfl
      _ = (φ ^ k) (φ x) := ih _
      _ = (φ ^ (k + 1)) x := by rw [pow_succ]; rfl

private lemma aux_eq_lem_9384 (σ : Gal(M/K)) (k : ℕ) (x : Additive (algHomSubgroupDef_4 M)) :
    ((((((subgroupDef_48 (auxDef_8069 K M σ) (algHomSubgroupDef_4 M) (aux_mem_lem_2122 σ)) ^ k) x).toMul :
      algHomSubgroupDef_4 M) : Mˣ) : M) = (σ ^ k) (((x.toMul : algHomSubgroupDef_4 M) : Mˣ) : M) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc ((((((subgroupDef_48 (auxDef_8069 K M σ) (algHomSubgroupDef_4 M) (aux_mem_lem_2122 σ)) ^ (k + 1)) x).toMul :
          algHomSubgroupDef_4 M) : Mˣ) : M)
        = ((((((subgroupDef_48 (auxDef_8069 K M σ) (algHomSubgroupDef_4 M) (aux_mem_lem_2122 σ)) ^ k)
            (subgroupDef_48 (auxDef_8069 K M σ) (algHomSubgroupDef_4 M) (aux_mem_lem_2122 σ) x)).toMul :
            algHomSubgroupDef_4 M) : Mˣ) : M) := by rw [pow_succ]; rfl
      _ = (σ ^ k) (σ (((x.toMul : algHomSubgroupDef_4 M) : Mˣ) : M)) := ih _
      _ = (σ ^ (k + 1)) (((x.toMul : algHomSubgroupDef_4 M) : Mˣ) : M) := by rw [pow_succ]; rfl

theorem finrank_card_eq_of_subgroup_lem (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    auxDef_12612 (subgroupDef_48 (auxDef_8069 K M σ) (algHomSubgroupDef_4 M) (aux_mem_lem_2122 σ)) (Module.finrank K M) ∧
      cardDef_7 (subgroupDef_48 (auxDef_8069 K M σ) (algHomSubgroupDef_4 M) (aux_mem_lem_2122 σ))
        (Module.finrank K M) = (2 ^ (placeAlgHomFinsetDef K M).card : ℚ) / Module.finrank K M := by
  classical
  set n := Module.finrank K M with h_step_51294
  set σA := subgroupDef_48 (auxDef_8069 K M σ) (algHomSubgroupDef_4 M) (aux_mem_lem_2122 σ) with h_step_27709
  set σS := auxDef_1666 (auxDef_2812 (placeDef_14 K M σ)) (finsetSumDef_39 (InfinitePlace M))
    (aux_mem_lem_1851 _) with h_step_23319
  have hn : σ ^ n = 1 := by
    rw [h_step_51294, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun x => ?_
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact (aux_eq_lem_9384 σ n x).trans (by rw [hn]; rfl)
  obtain ⟨ψ, h_step_3450, hψ⟩ := place_eq_zero_lem σ
  set T := AddCommGroup.torsion (Additive (algHomSubgroupDef_4 M)) with h_step_51921
  have hT : ∀ x ∈ T, σA x ∈ T := fun x hx => by
    exact AddMonoidHom.isOfFinAddOrder σA hx
  set h_step_48139 := auxDef_1666 σA T hT with h_step_52940
  have : Finite T := aux_lem_16792
  have h_step_17555 : h_step_48139 ^ n = 1 := by
    refine AddMonoidHom.ext fun t => Subtype.ext ?_
    exact (aux_eq_lem_301 σA T hT n t).trans (by rw [hA]; rfl)
  set h_step_27319 : AddMonoid.End (finsetSumDef_39 (InfinitePlace M) × T) := AddMonoidHom.prodMap σS h_step_48139 with h_step_43696
  set Φ : finsetSumDef_39 (InfinitePlace M) × T →+ Additive (algHomSubgroupDef_4 M) := ψ.coprod T.subtype with h_step_48962
  have hΦ : ∀ p, Φ (h_step_27319 p) = σA (Φ p) := by
    rintro ⟨f, t⟩
    show ψ (σS f) + ((h_step_48139 t : T) : Additive (algHomSubgroupDef_4 M)) = σA (ψ f + (t : Additive (algHomSubgroupDef_4 M)))
    rw [map_add, h_step_3450 f]
    rfl
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, t⟩ h
    have h' : ψ f + (t : Additive (algHomSubgroupDef_4 M)) = 0 := h
    have h1 : ψ f = -(t : Additive (algHomSubgroupDef_4 M)) := eq_neg_of_add_eq_zero_left h'
    have hf : f = 0 := hψ f (by
      rw [h1]
      have ht : IsOfFinAddOrder (t : Additive (algHomSubgroupDef_4 M)) := t.2
      exact ht.neg)
    subst hf
    rw [map_zero, zero_add] at h'
    exact Prod.ext rfl (Subtype.ext h')
  set H := Φ.range with h_step_13139
  have hH : ∀ x ∈ H, σA x ∈ H := by
    rintro _ ⟨p, rfl⟩
    exact ⟨h_step_27319 p, hΦ p⟩
  set h_step_23502 := auxDef_1666 σA H hH with h_step_13608
  have : H.FiniteIndex := by
    have := of_place_lem_2 ψ hψ
    refine AddSubgroup.finiteIndex_of_le (H := ψ.range ⊔ T) (sup_le ?_ ?_)
    · rintro _ ⟨f, rfl⟩
      exact ⟨(f, 0), by simp [h_step_48962]⟩
    · intro t ht
      exact ⟨(0, ⟨t, ht⟩), by simp [h_step_48962]⟩
  obtain ⟨h_step_51094, h_step_370⟩ := aux_iff_lem_559 σA n hA H h_step_23502 (fun _ => rfl)
  let e : (finsetSumDef_39 (InfinitePlace M) × T) ≃+ H := AddMonoidHom.ofInjective hinj
  have he : ∀ a, e (h_step_27319 a) = h_step_23502 (e a) := fun a => Subtype.ext (hΦ a)
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := aux_nonempty_lem_8 h_step_27319 h_step_23502 n e he
  obtain ⟨⟨p0⟩, ⟨p1⟩⟩ := aux_nonempty_lem_54 σS h_step_48139 h_step_27319 (fun _ => rfl) n
  obtain ⟨⟨aux_sym_4786, aux_sym_9572⟩, h_step_38262⟩ := aux_eq_lem_8756 h_step_48139 n h_step_17555
  obtain ⟨⟨hS0, hS1⟩, h_step_32101⟩ := place_finrank_of_subgroup_lem σ hσ
  let aux_sym_1305 : auxDef_6 h_step_23502 n ≃ auxDef_6 σS n × auxDef_6 h_step_48139 n := (e0.symm.trans p0).toEquiv
  let f1 : auxDef_12638 h_step_23502 n ≃ auxDef_12638 σS n × auxDef_12638 h_step_48139 n := (e1.symm.trans p1).toEquiv
  have hfH : auxDef_12612 h_step_23502 n := ⟨Finite.of_equiv _ aux_sym_1305.symm, Finite.of_equiv _ f1.symm⟩
  refine ⟨h_step_51094.mp hfH, ?_⟩
  rw [← h_step_370, ← h_step_32101]
  have c0 : Nat.card (auxDef_6 h_step_23502 n) = Nat.card (auxDef_6 σS n) * Nat.card (auxDef_6 h_step_48139 n) := by
    rw [Nat.card_congr aux_sym_1305, Nat.card_prod]
  have c1 : Nat.card (auxDef_12638 h_step_23502 n) = Nat.card (auxDef_12638 σS n) * Nat.card (auxDef_12638 h_step_48139 n) := by
    rw [Nat.card_congr f1, Nat.card_prod]
  have hd : (Nat.card (auxDef_12638 h_step_48139 n) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := auxDef_12638 h_step_48139 n)).ne'
  have hb : (Nat.card (auxDef_6 h_step_48139 n) : ℚ) = Nat.card (auxDef_12638 h_step_48139 n) := (div_eq_one_iff_eq hd).mp h_step_38262
  unfold cardDef_7
  rw [c0, c1]
  push_cast
  rw [hb]
  exact mul_div_mul_right _ _ hd

end AuxNs220

end AuxNs5869

end AuxNs3766

end AuxNs288
