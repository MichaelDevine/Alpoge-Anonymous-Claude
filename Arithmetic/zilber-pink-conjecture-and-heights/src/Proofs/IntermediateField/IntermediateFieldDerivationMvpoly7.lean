import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly23
import Proofs.General.AuxLemmas447
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealIff
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly69
import Proofs.Matrix.MatrixDetSubmodule5
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealNe
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleEq5
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786.C

open aux_sym_1422 aux_sym_2662 AuxNs1566 MvPolynomial
open AuxNs4326 (aux_sym_7125)

noncomputable section

def intermediateFieldComplexFinsetDef_2 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ), Countable K → ∀ (ι : Type) (δ : ℕ) (ξ : ι → ℂ), 1 ≤ δ →
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => ξ i) ∨ aux_sym_3505 K δ ξ S) → ∀ i a : ι,
      Transcendental K (ξ i) → ∀ N : ℕ, complexDef_349 N (ξ i) (ξ a) → N ≤ δ

def intermediateFieldDerivationComplexDef : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ)
    (J T1 I : Finset (Fin n)), K ≤ k → AuxNs11 k x J T1 I → 2 ≤ δ →
    ∃ (h_step_52365 : ℕ) (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin n → ℂ)
      (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n)) (ξ : Fin n → ℂ),
      h_step_52365 ≤ δ ^ ex n ∧ (∀ z, z ∈ C ↔ D z = 0) ∧ IsAlgClosed C ∧ (∀ c : K, (c : ℂ) ∈ C) ∧
      mvpolyFinsetAevalDef_13 K h_step_52365 δ ξ x ∧ ξ = auxDef_2825 Q R ∧ (∀ i, i ∉ J → D (t i) ≠ 0) ∧ (∀ i, Q i ^ 3 ≠ R i ^ 2) ∧
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) ∧
      (∀ i, i ∈ J → ξ i ∈ C) ∧
      ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)}

theorem aux_lem_24660 (rat : auxDef_4220) (log : auxDef_13449) (phi : auxDef_5472) : intermediateFieldComplexFinsetDef_2 :=
  fun K hK _ _ _ h1 c i a tr N h => @AuxNs3786.R.aux_sym_8717 rat log phi K hK _ _ _ h1 c i a tr N h

theorem of_intermediate_field_complex_lem_6 {K : IntermediateField ℚ ℂ} {n : ℕ} {d d' e : ℕ} {ξ x : Fin n → ℂ} (h : mvpolyFinsetAevalDef_13 K d e ξ x)
    (hd : d ≤ d') : mvpolyFinsetAevalDef_13 K d' e ξ x := by
  refine ⟨h.1, h.2.1, fun S => (h.2.2 S).imp id fun ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2.trans hd, h3, h4⟩⟩

theorem of_intermediate_field_complex_lem_8 {n : ℕ} {K k : IntermediateField ℚ ℂ} (h_step_15953 : K ≤ k) {x ξ : Fin n → ℂ} {d e : ℕ}
    (h : mvpolyFinsetAevalDef_13 K d e ξ x) {i : Fin n} (hi : ¬ IsAlgebraic k (x i)) : Transcendental K (ξ i) := by
  rintro ⟨p, hp0, hp⟩
  apply hi
  have h1 : aeval ξ (Polynomial.aeval (X i : MvPolynomial (Fin n) K) p) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
    exact hp
  have h2 := h.1 _ h1
  rw [← Polynomial.aeval_algHom_apply, aeval_X] at h2
  let φ : K →+* k := IntermediateField.inclusion h_step_15953
  exact aux_lem_18200 φ (fun _ => rfl) ⟨p, hp0, h2⟩

theorem mvpoly_aeval_ne_zero_of_intermediate_field_lem {C : IntermediateField ℚ ℂ} {u v : ℂ} (h : aux_sym_332 C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · refine ⟨X 0 - X 1, ?_, by simp [huv]⟩
    intro h0
    have h2 := congrArg (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then (1 : C) else 0)) h0
    simp at h2
  · by_contra hno
    push Not at hno
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro H hH
      by_contra h0
      exact hno H h0 hH
    have h1 : (AlgebraicIndependent.matroid C ℂ).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      have := hind.to_subtype_range
      have e : Set.range ![u, v] = {u, v} := by
        ext z
        simp [Matrix.range_cons, Set.mem_insert_iff, eq_comm]
        exact or_comm
      rw [e] at this
      exact this
    have h2 := h1.eRk_eq_encard
    rw [Set.encard_pair huv] at h2
    have h3 : aux_sym_332 C {u, v} = 2 := h2
    rw [h3] at h
    exact absurd h (by decide)

theorem le_of_ring_hom_alg_hom_lem_3 {L1 L2 : Type} [Field L1] [Field L2] [Algebra L1 ℂ] [Algebra L2 ℂ] (φ : L1 →+* L2)
    (hφ : ∀ c, algebraMap L2 ℂ (φ c) = algebraMap L1 ℂ c) (A : Set ℂ) : aux_sym_332 L2 A ≤ aux_sym_332 L1 A := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid L2 ℂ).exists_isBasis' A
  show (AlgebraicIndependent.matroid L2 ℂ).eRk A ≤ (AlgebraicIndependent.matroid L1 ℂ).eRk A
  rw [← hB.encard_eq_eRk]
  have h1 := hB.indep
  rw [AlgebraicIndependent.matroid_indep_iff] at h1
  have hind : (AlgebraicIndependent.matroid L1 ℂ).Indep B := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    unfold AlgebraicIndepOn at h1 ⊢
    rw [algebraicIndependent_iff] at h1 ⊢
    intro p hp
    have e : (algebraMap L2 ℂ).comp φ = algebraMap L1 ℂ := RingHom.ext hφ
    have h2 := h1 (MvPolynomial.map φ p) (by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, e, ← MvPolynomial.aeval_def]
      exact hp)
    exact MvPolynomial.map_injective φ φ.injective (by rw [h2, map_zero])
  exact hind.encard_le_eRk_of_subset hB.subset

theorem aux_lem_31553 {n : ℕ} {K C : IntermediateField ℚ ℂ} (hKC : ∀ c : K, (c : ℂ) ∈ C) {J T1 I S : Finset (Fin n)}
    (h_step_8570 : I ⊆ T1) (h_step_8908 : Disjoint S J) {t ξ : Fin n → ℂ} {w : Option (Fin n) → ℂ} {a : Fin n → Option (Fin n)}
    (hJC : ∀ i, i ∈ J → ξ i ∈ C)
    (aux_sym_7163 : ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)})
    (h : (S.card : ℕ∞) + 1 ≤ aux_sym_332 C (Set.range fun i : S => t i) + aux_sym_332 C (Set.range fun i : S => ξ i)) :
    S.card + aux_sym_7125 K (fun i : J => ξ i) + I.card ≤ T1.card + aux_sym_7125 K ξ := by
  classical
  let aux_sym_7879 : Finset (Option (Fin n)) := insert none ((T1 \ I).image some)
  have aux_sym_799 : aux_sym_332 C (Set.range fun i : S => t i) ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
    have hsub : ∀ z ∈ Set.range (fun i : S => t i),
        IsAlgebraic (IntermediateField.adjoin C (w '' (aux_sym_7879 : Set (Option (Fin n))))) z := by
      rintro _ ⟨i, rfl⟩
      have hi : (i : Fin n) ∉ J := fun h => Finset.disjoint_left.mp h_step_8908 i.2 h
      obtain ⟨ha, hti⟩ := aux_sym_7163 i hi
      have hw : w (a i) ∈ w '' (aux_sym_7879 : Set (Option (Fin n))) := by
        refine ⟨a i, ?_, rfl⟩
        cases hai : a i with
        | none => simp [aux_sym_7879]
        | some b => simpa [aux_sym_7879] using ha b hai
      have hmem : t i ∈ IntermediateField.adjoin C (w '' (aux_sym_7879 : Set (Option (Fin n)))) :=
        IntermediateField.adjoin.mono C _ _ (Set.singleton_subset_iff.mpr hw) hti
      exact isAlgebraic_algebraMap (R := IntermediateField.adjoin C (w '' (aux_sym_7879 : Set (Option (Fin n)))))
        (A := ℂ) ⟨t i, hmem⟩
    have h1 := aux_sym_2662.S.IntermediateFieldMvpolyNs13.aux_lem_24910 C ℂ _ _ hsub
    calc aux_sym_332 C (Set.range fun i : S => t i)
        ≤ aux_sym_332 C ((Set.range fun i : S => t i) ∪ w '' (aux_sym_7879 : Set (Option (Fin n)))) :=
          (AlgebraicIndependent.matroid C ℂ).eRk_mono Set.subset_union_left
      _ = aux_sym_332 C (w '' (aux_sym_7879 : Set (Option (Fin n)))) := h1
      _ ≤ (w '' (aux_sym_7879 : Set (Option (Fin n)))).encard := (AlgebraicIndependent.matroid C ℂ).eRk_le_encard _
      _ ≤ (aux_sym_7879 : Set (Option (Fin n))).encard := Set.encard_image_le _ _
      _ = (aux_sym_7879.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
        have h2 : aux_sym_7879.card ≤ (T1 \ I).card + 1 := by
          refine (Finset.card_insert_le _ _).trans ?_
          rw [Finset.card_image_of_injective _ (Option.some_injective _)]
        exact_mod_cast h2
  set A : Set ℂ := Set.range ξ with h_step_53407
  set B : Set ℂ := Set.range fun i : J => ξ i with h_step_18648
  have hBA : A ∪ B = A := Set.union_eq_left.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)
  have hc := aux_sym_2662.S.IntermediateFieldMvpolyNs13.aux_lem_31434 K ℂ A B
  rw [hBA] at hc
  have hsub : ∀ z ∈ IntermediateField.adjoin K B, z ∈ C := by
    intro z hz
    have h1 : (IntermediateField.adjoin K B).toSubfield ≤ C.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_le.mpr
      rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
      · exact hKC c
      · exact hJC j j.2
    exact h1 hz
  let φ : IntermediateField.adjoin K B →+* C :=
    { toFun := fun c => ⟨c, hsub c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h2 : aux_sym_332 C A ≤ aux_sym_332 (IntermediateField.adjoin K B) A := le_of_ring_hom_alg_hom_lem_3 φ (fun _ => rfl) A
  have h3 : aux_sym_332 C (Set.range fun i : S => ξ i) ≤ aux_sym_332 C A :=
    (AlgebraicIndependent.matroid C ℂ).eRk_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)
  have hξ : ((aux_sym_7125 K ξ : ℕ) : ℕ∞) = aux_sym_332 K A := AuxNs4326.aux_sym_7320.aux_eq_lem_7652 ξ
  have h_step_41913 : ((aux_sym_7125 K (fun i : J => ξ i) : ℕ) : ℕ∞) = aux_sym_332 K B := AuxNs4326.aux_sym_7320.aux_eq_lem_7652 _
  have key : ((S.card + 1 + aux_sym_7125 K (fun i : J => ξ i) : ℕ) : ℕ∞) ≤
      (((T1 \ I).card + 1 + aux_sym_7125 K ξ : ℕ) : ℕ∞) := by
    have e1 : ((S.card + 1 + aux_sym_7125 K (fun i : J => ξ i) : ℕ) : ℕ∞) = (S.card : ℕ∞) + 1 + aux_sym_332 K B := by
      push_cast
      rw [h_step_41913]
    have e2 : (((T1 \ I).card + 1 + aux_sym_7125 K ξ : ℕ) : ℕ∞) = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + aux_sym_332 K A := by
      push_cast
      rw [hξ]
    rw [e1, e2]
    calc (S.card : ℕ∞) + 1 + aux_sym_332 K B
        ≤ aux_sym_332 C (Set.range fun i : S => t i) + aux_sym_332 C (Set.range fun i : S => ξ i) + aux_sym_332 K B := add_le_add h le_rfl
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) + aux_sym_332 (IntermediateField.adjoin K B) A + aux_sym_332 K B :=
          add_le_add (add_le_add aux_sym_799 (h3.trans h2)) le_rfl
      _ = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + aux_sym_332 K A := by
          rw [hc]
          ring
  have aux_sym_4918 : S.card + 1 + aux_sym_7125 K (fun i : J => ξ i) ≤ (T1 \ I).card + 1 + aux_sym_7125 K ξ := by exact_mod_cast key
  have aux_sym_4289 : (T1 \ I).card = T1.card - I.card := Finset.card_sdiff_of_subset h_step_8570
  have hle : I.card ≤ T1.card := Finset.card_le_card h_step_8570
  omega

theorem aux_lem_30293 (hL : intermediateFieldComplexFinsetDef_2) (hW : intermediateFieldDerivationComplexDef) (aux_sym_8683 : auxDef_4220) : auxDef_2668 := by
  intro n δ K k x J T1 I h_step_15953 pos hδ
  classical
  have hKc : Countable K := by
    have := pos.aux_sym_4293
    exact Function.Injective.countable (f := fun c : K => (⟨c, h_step_15953 c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨h_step_52365, C, D, t, P, Q, R, w, a, ξ, h_step_29376, hCD, h_step_39810, hKC, h_step_26095, hξ, h_step_21322, hQR, h_step_36433, hJC, aux_sym_7163⟩ :=
    hW n δ K k x J T1 I h_step_15953 pos hδ
  have h_step_52031 : mvpolyFinsetAevalDef_13 K (δ ^ ex n) δ ξ x := of_intermediate_field_complex_lem_6 h_step_26095 h_step_29376
  refine ⟨ξ, h_step_52031, ?_, ?_⟩
  · intro i a' N hi h
    have hi' : ¬ IsAlgebraic k (x i) := fun h' => hi ((pos.mem i).mpr h')
    exact hL K hKc (Fin n) (δ ^ ex n) ξ (Nat.one_le_pow _ _ (by omega)) h_step_52031.2.2 i a'
      (of_intermediate_field_complex_lem_8 h_step_15953 h_step_52031 hi') N h
  · intro S h_step_8908 h_step_51652
    by_cases hS : S = ∅
    · subst hS
      have h1 : aux_sym_7125 K (fun i : J => ξ i) ≤ aux_sym_7125 K ξ :=
        AuxNs5688.aux_sym_3064.le_of_intermediate_field_lem_12 _ _ fun j => isAlgebraic_algebraMap (R := IntermediateField.adjoin K (Set.range ξ))
          (A := ℂ) ⟨ξ j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
      have h2 : I.card ≤ T1.card := Finset.card_le_card pos.sub
      simp only [Finset.card_empty]
      omega
    · have aux_sym_8036 : Nonempty S := by
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        exact ⟨⟨i, hi⟩⟩
      have h_step_15334 : ∀ i ∈ S, i ∉ J := fun i hi h_step_1603 => Finset.disjoint_left.mp h_step_8908 hi h_step_1603
      have hconst : ∀ f : ℂ, D f = 0 → ∃ c : C, algebraMap C ℂ c = f := fun f hf =>
        ⟨⟨f, (hCD f).mpr hf⟩, rfl⟩
      have hA := aux_sym_2662.aux_sym_214.aux_sym_6876 C ℂ D hconst S (fun i : S => t i) (fun i => P i) (fun i => Q i) (fun i => R i)
        (fun i => h_step_21322 i (h_step_15334 i i.2)) (fun i => hQR i) (fun i => h_step_36433 i)
      rcases hA with hrk | ⟨i, k', hik, aux_sym_4050, hx2⟩
      · apply aux_lem_31553 hKC pos.sub h_step_8908 hJC aux_sym_7163
        have e : (auxDef_2825 (fun i : S => Q i) (fun i : S => R i)) = fun i : S => ξ i := by
          funext i
          rw [hξ]
          rfl
        rw [e] at hrk
        simpa using hrk
      · exfalso
        obtain ⟨H, h_step_8519, hH⟩ := mvpoly_aeval_ne_zero_of_intermediate_field_lem aux_sym_4050
        obtain ⟨G, h_step_41509, hG⟩ := mvpoly_aeval_ne_zero_of_intermediate_field_lem hx2
        have hR := aux_sym_8683 C D ![t i, t k'] ![P i, P k'] ![Q i, Q k'] ![R i, R k'] H G
          (fun j => by
            fin_cases j
            · exact ⟨h_step_21322 i (h_step_15334 i i.2), hQR i, (h_step_36433 i).1, (h_step_36433 i).2.1, (h_step_36433 i).2.2⟩
            · exact ⟨h_step_21322 k' (h_step_15334 k' k'.2), hQR k', (h_step_36433 k').1, (h_step_36433 k').2.1, (h_step_36433 k').2.2⟩)
          h_step_8519 h_step_41509 (by simpa using hH) (by
            have e : auxDef_2825 ![Q i, Q k'] ![R i, R k'] = ![auxDef_2825 Q R i, auxDef_2825 Q R k'] := by
              funext j
              fin_cases j <;> rfl
            rw [e]
            exact hG)
        obtain ⟨N, -, hN⟩ := hR
        have e0 : auxDef_2825 ![Q i, Q k'] ![R i, R k'] 0 = ξ i := by rw [hξ]; rfl
        have e1 : auxDef_2825 ![Q i, Q k'] ![R i, R k'] 1 = ξ k' := by rw [hξ]; rfl
        rw [e0, e1] at hN
        exact h_step_51652 i i.2 k' k'.2 (fun h => hik (Subtype.ext h)) N hN

theorem aux_lem_17682 (hW : intermediateFieldDerivationComplexDef_3 → auxDef_13449 → intermediateFieldDerivationComplexDef) : intermediateFieldDerivationComplexDef_3 → auxDef_4220 → auxDef_13449 → auxDef_5472 → auxDef_2668 :=
  fun d r l p => aux_lem_30293 (aux_lem_24660 r l p) (hW d l) r

end

end AuxNs3786.C
