import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756
import Proofs.CoreArithmetic.CoreArithmeticNs116CoreArithmeticEqPart4
import Proofs.ArtinGalois.ArtinGaloisNs618ArtinGaloisIff
import Proofs.ArtinGalois.CoreArithmeticNs3310ArtinGalois1528
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180
import Proofs.ArtinGalois.MatrixLinearNs1854ArtinGaloisNe
import Proofs.ArtinGalois.ArtinGaloisNs894ArtinGaloisEq
import Proofs.ArtinGalois.CArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs1714ArtinGaloisLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714.C

open PolynomialRingsNs360 TensorLiouvilleNs66 MatrixLinearNs610 MvPolynomial
open PolynomialRingsNs1492 (mvpolyPolyIdealDef_142)

noncomputable section

def IsArtinGaloisLePred138 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ), Countable K → ∀ (ι : Type) (δ : ℕ) (ξ : ι → ℂ), 1 ≤ δ →
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => ξ i) ∨ PolynomialRingsNs756 K δ ξ S) → ∀ i a : ι,
      Transcendental K (ξ i) → ∀ N : ℕ, IsPolynomialRingsExistsPred266 N (ξ i) (ξ a) → N ≤ δ

def IsArtinGaloisIffPred2 : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ)
    (J T1 I : Finset (Fin n)), K ≤ k → MatrixLinearProductsNs k x J T1 I → 2 ≤ δ →
    ∃ (h_step_hyp_59176 : ℕ) (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin n → ℂ)
      (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n)) (ξ : Fin n → ℂ),
      h_step_hyp_59176 ≤ δ ^ ex n ∧ (∀ z, z ∈ C ↔ D z = 0) ∧ IsAlgClosed C ∧ (∀ c : K, (c : ℂ) ∈ C) ∧
      IsMvpolyPolyTotDegEqZeroPred4 K h_step_hyp_59176 δ ξ x ∧ ξ = mvpolyPolyDef_302 Q R ∧ (∀ i, i ∉ J → D (t i) ≠ 0) ∧ (∀ i, Q i ^ 3 ≠ R i ^ 2) ∧
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) ∧
      (∀ i, i ∈ J → ξ i ∈ C) ∧
      ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)}

theorem artin_galois_le_lem_2804 (rat : MvpolyPolyAnalyticStruct4) (log : IsPolynomialRingsEqPred1598) (phi : IsMvpolyPolyIffPred12) : IsArtinGaloisLePred138 :=
  fun K hK _ _ _ h1 c i a tr N h => @ArtinGaloisNs1714.R.artin_galois_le_lem_2984 rat log phi K hK _ _ _ h1 c i a tr N h

theorem artin_galois_prop_lem_976 {K : IntermediateField ℚ ℂ} {n : ℕ} {d d' e : ℕ} {ξ x : Fin n → ℂ} (h : IsMvpolyPolyTotDegEqZeroPred4 K d e ξ x)
    (hd : d ≤ d') : IsMvpolyPolyTotDegEqZeroPred4 K d' e ξ x := by
  refine ⟨h.1, h.2.1, fun S => (h.2.2 S).imp id fun ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2.trans hd, h3, h4⟩⟩

theorem artin_galois_prop_lem_1192 {n : ℕ} {K k : IntermediateField ℚ ℂ} (h_le_hyp_4358 : K ≤ k) {x ξ : Fin n → ℂ} {d e : ℕ}
    (h : IsMvpolyPolyTotDegEqZeroPred4 K d e ξ x) {i : Fin n} (hi : ¬ IsAlgebraic k (x i)) : Transcendental K (ξ i) := by
  rintro ⟨p, hp0, hp⟩
  apply hi
  have h1 : aeval ξ (Polynomial.aeval (X i : MvPolynomial (Fin n) K) p) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
    exact hp
  have h2 := h.1 _ h1
  rw [← Polynomial.aeval_algHom_apply, aeval_X] at h2
  let φ : K →+* k := IntermediateField.inclusion h_le_hyp_4358
  exact artin_galois_le_lem_2018 φ (fun _ => rfl) ⟨p, hp0, h2⟩

theorem mvpoly_poly_ne_zero_lem_10 {C : IntermediateField ℚ ℂ} {u v : ℂ} (h : artinGaloisDef_56 C {u, v} ≤ 1) :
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
    have h3 : artinGaloisDef_56 C {u, v} = 2 := h2
    rw [h3] at h
    exact absurd h (by decide)

theorem artin_galois_le_lem_1464 {L1 L2 : Type} [Field L1] [Field L2] [Algebra L1 ℂ] [Algebra L2 ℂ] (φ : L1 →+* L2)
    (hφ : ∀ c, algebraMap L2 ℂ (φ c) = algebraMap L1 ℂ c) (A : Set ℂ) : artinGaloisDef_56 L2 A ≤ artinGaloisDef_56 L1 A := by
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

theorem card_eq_of_disjoint_lem {n : ℕ} {K C : IntermediateField ℚ ℂ} (hKC : ∀ c : K, (c : ℂ) ∈ C) {J T1 I S : Finset (Fin n)}
    (h_subset_hyp_46 : I ⊆ T1) (h_disjoint_hyp_10 : Disjoint S J) {t ξ : Fin n → ℂ} {w : Option (Fin n) → ℂ} {a : Fin n → Option (Fin n)}
    (hJC : ∀ i, i ∈ J → ξ i ∈ C)
    (core_arithmetic_prop_lem_2528 : ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)})
    (h : (S.card : ℕ∞) + 1 ≤ artinGaloisDef_56 C (Set.range fun i : S => t i) + artinGaloisDef_56 C (Set.range fun i : S => ξ i)) :
    S.card + mvpolyPolyIdealDef_142 K (fun i : J => ξ i) + I.card ≤ T1.card + mvpolyPolyIdealDef_142 K ξ := by
  classical
  let CoreArithmeticNs2910 : Finset (Option (Fin n)) := insert none ((T1 \ I).image some)
  have core_arithmetic_eq_lem_1284 : artinGaloisDef_56 C (Set.range fun i : S => t i) ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
    have hsub : ∀ z ∈ Set.range (fun i : S => t i),
        IsAlgebraic (IntermediateField.adjoin C (w '' (CoreArithmeticNs2910 : Set (Option (Fin n))))) z := by
      rintro _ ⟨i, rfl⟩
      have hi : (i : Fin n) ∉ J := fun h => Finset.disjoint_left.mp h_disjoint_hyp_10 i.2 h
      obtain ⟨ha, hti⟩ := core_arithmetic_prop_lem_2528 i hi
      have hw : w (a i) ∈ w '' (CoreArithmeticNs2910 : Set (Option (Fin n))) := by
        refine ⟨a i, ?_, rfl⟩
        cases hai : a i with
        | none => simp [CoreArithmeticNs2910]
        | some b => simpa [CoreArithmeticNs2910] using ha b hai
      have hmem : t i ∈ IntermediateField.adjoin C (w '' (CoreArithmeticNs2910 : Set (Option (Fin n)))) :=
        IntermediateField.adjoin.mono C _ _ (Set.singleton_subset_iff.mpr hw) hti
      exact isAlgebraic_algebraMap (R := IntermediateField.adjoin C (w '' (CoreArithmeticNs2910 : Set (Option (Fin n)))))
        (A := ℂ) ⟨t i, hmem⟩
    have h1 := TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_subset_lem_48 C ℂ _ _ hsub
    calc artinGaloisDef_56 C (Set.range fun i : S => t i)
        ≤ artinGaloisDef_56 C ((Set.range fun i : S => t i) ∪ w '' (CoreArithmeticNs2910 : Set (Option (Fin n)))) :=
          (AlgebraicIndependent.matroid C ℂ).eRk_mono Set.subset_union_left
      _ = artinGaloisDef_56 C (w '' (CoreArithmeticNs2910 : Set (Option (Fin n)))) := h1
      _ ≤ (w '' (CoreArithmeticNs2910 : Set (Option (Fin n)))).encard := (AlgebraicIndependent.matroid C ℂ).eRk_le_encard _
      _ ≤ (CoreArithmeticNs2910 : Set (Option (Fin n))).encard := Set.encard_image_le _ _
      _ = (CoreArithmeticNs2910.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
        have h2 : CoreArithmeticNs2910.card ≤ (T1 \ I).card + 1 := by
          refine (Finset.card_insert_le _ _).trans ?_
          rw [Finset.card_image_of_injective _ (Option.some_injective _)]
        exact_mod_cast h2
  set A : Set ℂ := Set.range ξ with h_step_hyp_60346
  set B : Set ℂ := Set.range fun i : J => ξ i with h_step_hyp_21066
  have hBA : A ∪ B = A := Set.union_eq_left.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)
  have hc := TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_eq_lem_9940 K ℂ A B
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
  have h2 : artinGaloisDef_56 C A ≤ artinGaloisDef_56 (IntermediateField.adjoin K B) A := artin_galois_le_lem_1464 φ (fun _ => rfl) A
  have h3 : artinGaloisDef_56 C (Set.range fun i : S => ξ i) ≤ artinGaloisDef_56 C A :=
    (AlgebraicIndependent.matroid C ℂ).eRk_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)
  have hξ : ((mvpolyPolyIdealDef_142 K ξ : ℕ) : ℕ∞) = artinGaloisDef_56 K A := PolynomialRingsNs1492.MatrixLinearNs1854.artin_galois_eq_lem_4738 ξ
  have h_eq_hyp_7314 : ((mvpolyPolyIdealDef_142 K (fun i : J => ξ i) : ℕ) : ℕ∞) = artinGaloisDef_56 K B := PolynomialRingsNs1492.MatrixLinearNs1854.artin_galois_eq_lem_4738 _
  have key : ((S.card + 1 + mvpolyPolyIdealDef_142 K (fun i : J => ξ i) : ℕ) : ℕ∞) ≤
      (((T1 \ I).card + 1 + mvpolyPolyIdealDef_142 K ξ : ℕ) : ℕ∞) := by
    have e1 : ((S.card + 1 + mvpolyPolyIdealDef_142 K (fun i : J => ξ i) : ℕ) : ℕ∞) = (S.card : ℕ∞) + 1 + artinGaloisDef_56 K B := by
      push_cast
      rw [h_eq_hyp_7314]
    have e2 : (((T1 \ I).card + 1 + mvpolyPolyIdealDef_142 K ξ : ℕ) : ℕ∞) = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + artinGaloisDef_56 K A := by
      push_cast
      rw [hξ]
    rw [e1, e2]
    calc (S.card : ℕ∞) + 1 + artinGaloisDef_56 K B
        ≤ artinGaloisDef_56 C (Set.range fun i : S => t i) + artinGaloisDef_56 C (Set.range fun i : S => ξ i) + artinGaloisDef_56 K B := add_le_add h le_rfl
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) + artinGaloisDef_56 (IntermediateField.adjoin K B) A + artinGaloisDef_56 K B :=
          add_le_add (add_le_add core_arithmetic_eq_lem_1284 (h3.trans h2)) le_rfl
      _ = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + artinGaloisDef_56 K A := by
          rw [hc]
          ring
  have artin_galois_eq_lem_4406 : S.card + 1 + mvpolyPolyIdealDef_142 K (fun i : J => ξ i) ≤ (T1 \ I).card + 1 + mvpolyPolyIdealDef_142 K ξ := by exact_mod_cast key
  have artin_galois_eq_lem_3870 : (T1 \ I).card = T1.card - I.card := Finset.card_sdiff_of_subset h_subset_hyp_46
  have hle : I.card ≤ T1.card := Finset.card_le_card h_subset_hyp_46
  omega

theorem artin_galois_eq_lem_9608 (hL : IsArtinGaloisLePred138) (hW : IsArtinGaloisIffPred2) (log_height_finrank_le_lem_62 : MvpolyPolyAnalyticStruct4) : IsDisjointCardExistsPred := by
  intro n δ K k x J T1 I h_le_hyp_4358 pos hδ
  classical
  have hKc : Countable K := by
    have := pos.card_le_of_mvpoly_poly_lem_20
    exact Function.Injective.countable (f := fun c : K => (⟨c, h_le_hyp_4358 c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨h_step_hyp_59176, C, D, t, P, Q, R, w, a, ξ, h_step_hyp_33350, hCD, h_step_hyp_45086, hKC, h_step_hyp_29530, hξ, h_step_hyp_24056, hQR, h_step_hyp_41266, hJC, core_arithmetic_prop_lem_2528⟩ :=
    hW n δ K k x J T1 I h_le_hyp_4358 pos hδ
  have h_step_hyp_58782 : IsMvpolyPolyTotDegEqZeroPred4 K (δ ^ ex n) δ ξ x := artin_galois_prop_lem_976 h_step_hyp_29530 h_step_hyp_33350
  refine ⟨ξ, h_step_hyp_58782, ?_, ?_⟩
  · intro i a' N hi h
    have hi' : ¬ IsAlgebraic k (x i) := fun h' => hi ((pos.mem i).mpr h')
    exact hL K hKc (Fin n) (δ ^ ex n) ξ (Nat.one_le_pow _ _ (by omega)) h_step_hyp_58782.2.2 i a'
      (artin_galois_prop_lem_1192 h_le_hyp_4358 h_step_hyp_58782 hi') N h
  · intro S h_disjoint_hyp_10 h_nat_deg_hyp_74
    by_cases hS : S = ∅
    · subst hS
      have h1 : mvpolyPolyIdealDef_142 K (fun i : J => ξ i) ≤ mvpolyPolyIdealDef_142 K ξ :=
        AbelianHeightsNs494.ArtinGaloisNs894.artin_galois_le_lem_2846 _ _ fun j => isAlgebraic_algebraMap (R := IntermediateField.adjoin K (Set.range ξ))
          (A := ℂ) ⟨ξ j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
      have h2 : I.card ≤ T1.card := Finset.card_le_card pos.sub
      simp only [Finset.card_empty]
      omega
    · have coeff_ne_zero_of_val_lem : Nonempty S := by
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        exact ⟨⟨i, hi⟩⟩
      have h_mem_hyp_1250 : ∀ i ∈ S, i ∉ J := fun i hi h_step_hyp_1844 => Finset.disjoint_left.mp h_disjoint_hyp_10 hi h_step_hyp_1844
      have hconst : ∀ f : ℂ, D f = 0 → ∃ c : C, algebraMap C ℂ c = f := fun f hf =>
        ⟨⟨f, (hCD f).mpr hf⟩, rfl⟩
      have hA := TensorLiouvilleNs66.CoreArithmeticNs116.core_arithmetic_eq_lem_15910 C ℂ D hconst S (fun i : S => t i) (fun i => P i) (fun i => Q i) (fun i => R i)
        (fun i => h_step_hyp_24056 i (h_mem_hyp_1250 i i.2)) (fun i => hQR i) (fun i => h_step_hyp_41266 i)
      rcases hA with hrk | ⟨i, k', hik, polynomial_rings_eq_lem_2624, hx2⟩
      · apply card_eq_of_disjoint_lem hKC pos.sub h_disjoint_hyp_10 hJC core_arithmetic_prop_lem_2528
        have e : (mvpolyPolyDef_302 (fun i : S => Q i) (fun i : S => R i)) = fun i : S => ξ i := by
          funext i
          rw [hξ]
          rfl
        rw [e] at hrk
        simpa using hrk
      · exfalso
        obtain ⟨H, h_ne_zero_hyp_280, hH⟩ := mvpoly_poly_ne_zero_lem_10 polynomial_rings_eq_lem_2624
        obtain ⟨G, h_ne_zero_hyp_1506, hG⟩ := mvpoly_poly_ne_zero_lem_10 hx2
        have hR := log_height_finrank_le_lem_62 C D ![t i, t k'] ![P i, P k'] ![Q i, Q k'] ![R i, R k'] H G
          (fun j => by
            fin_cases j
            · exact ⟨h_step_hyp_24056 i (h_mem_hyp_1250 i i.2), hQR i, (h_step_hyp_41266 i).1, (h_step_hyp_41266 i).2.1, (h_step_hyp_41266 i).2.2⟩
            · exact ⟨h_step_hyp_24056 k' (h_mem_hyp_1250 k' k'.2), hQR k', (h_step_hyp_41266 k').1, (h_step_hyp_41266 k').2.1, (h_step_hyp_41266 k').2.2⟩)
          h_ne_zero_hyp_280 h_ne_zero_hyp_1506 (by simpa using hH) (by
            have e : mvpolyPolyDef_302 ![Q i, Q k'] ![R i, R k'] = ![mvpolyPolyDef_302 Q R i, mvpolyPolyDef_302 Q R k'] := by
              funext j
              fin_cases j <;> rfl
            rw [e]
            exact hG)
        obtain ⟨N, -, hN⟩ := hR
        have e0 : mvpolyPolyDef_302 ![Q i, Q k'] ![R i, R k'] 0 = ξ i := by rw [hξ]; rfl
        have e1 : mvpolyPolyDef_302 ![Q i, Q k'] ![R i, R k'] 1 = ξ k' := by rw [hξ]; rfl
        rw [e0, e1] at hN
        exact h_nat_deg_hyp_74 i i.2 k' k'.2 (fun h => hik (Subtype.ext h)) N hN

theorem artin_galois_eq_lem_5526 (hW : IsCardExistsPred80 → IsPolynomialRingsEqPred1598 → IsArtinGaloisIffPred2) : IsCardExistsPred80 → MvpolyPolyAnalyticStruct4 → IsPolynomialRingsEqPred1598 → IsMvpolyPolyIffPred12 → IsDisjointCardExistsPred :=
  fun d r l p => artin_galois_eq_lem_9608 (artin_galois_le_lem_2804 r l p) (hW d l) r

end

end ArtinGaloisNs1714.C
