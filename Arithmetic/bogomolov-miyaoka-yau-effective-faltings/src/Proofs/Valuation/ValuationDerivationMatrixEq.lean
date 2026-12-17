module

public import Proofs.NumberField.NumberFieldValuationDerivation2

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs416

open IsLocalRing

namespace AuxNs1464

theorem eq_of_derivation_ring_hom_lem_26 {A B ι κ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (d : ι → Derivation ℤ A A)
    (δ : ι → Derivation ℤ B B) (hδ : ∀ l a, δ l (φ a) = φ (d l a)) (c : κ → ι) (L : List κ) (h : A) :
    φ (listDef_78 d (L.map c) h) = listDef_78 (δ ∘ c) L (φ h) := by
  induction L with
  | nil => simp [listDef_78]
  | cons i L ih =>
    simp only [listDef_78, List.map_cons, List.foldr_cons, Function.comp_apply] at ih ⊢
    rw [← ih, hδ]

theorem eq_of_ring_hom_lem_25 {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (φ : A →+* B) (d : Fin n → Derivation ℤ A A)
    (δ : Fin n → Derivation ℤ B B) (hδ : ∀ l a, δ l (φ a) = φ (d l a)) (p : Fin n → A) :
    φ (aux_sym_211 d p) = aux_sym_211 δ fun i => φ (p i) := by
  simp only [aux_sym_211, RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

def auxDef_1021 {r n : ℕ} (l : Fin r ↪ Fin n) : Fin r ⊕ {i // i ∉ Set.range l} ≃ Fin n :=
  haveI := Classical.decPred (· ∈ Set.range l)
  (Equiv.sumCongr (Equiv.ofInjective l l.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range l))

@[simp] theorem aux_eq_lem_6209 {r n : ℕ} (l : Fin r ↪ Fin n) (m : Fin r) : auxDef_1021 l (Sum.inl m) = l m := by
  simp [auxDef_1021]

@[simp] theorem aux_eq_lem_11465 {r n : ℕ} (l : Fin r ↪ Fin n) (c : {i // i ∉ Set.range l}) :
    auxDef_1021 l (Sum.inr c) = c.1 := by
  simp [auxDef_1021]

theorem eq_of_derivation_lem_174 {B : Type} [CommRing B] {r n : ℕ} (l : Fin r ↪ Fin n) (δ : Fin n → Derivation ℤ B B)
    (u : Fin n → B) (g : Fin r → B) (hu : ∀ m, u (l m) = g m)
    (hw : ∀ i, i ∉ Set.range l → ∀ j, δ j (u i) = if i = j then 1 else 0) : aux_sym_211 δ u = aux_sym_211 (δ ∘ l) g := by
  unfold aux_sym_211
  rw [← Matrix.det_submatrix_equiv_self (auxDef_1021 l)]
  have h_step_8435 : (Matrix.of fun i j => δ j (u i)).submatrix (auxDef_1021 l) (auxDef_1021 l) =
      Matrix.fromBlocks (Matrix.of fun m m' => (δ ∘ l) m' (g m)) (Matrix.of fun m c => δ c.1 (g m)) 0 1 := by
    ext (s | s) (t | t)
    · simp [hu]
    · simp [hu]
    · have aux_sym_8036 : s.1 ≠ l t := fun h => s.2 ⟨t, h.symm⟩
      simp [hw s.1 s.2, aux_sym_8036]
    · simp [hw s.1 s.2, Matrix.one_apply, Subtype.ext_iff]
  rw [h_step_8435, Matrix.det_fromBlocks_zero₂₁]
  simp

end AuxNs1464

open AuxNs1464 in
theorem aux_lem_6011 : AuxNs1464 := by
  intro hB hS hC hV hP A K _ _ _ ρ O n d y p h hdom hy hp h_step_4656 h_step_9996 hN
  obtain ⟨R, _, _, _, _, aux_sym_10493, aux_sym_4595, hmax, r, z, hz, h_step_45794⟩ := hN
  let B := AdicCompletion (maximalIdeal R) R
  let _ : Algebra ℤ B := Ring.toIntAlgebra B
  let φ : A →+* B := algebraMap A B
  have hφ : ∀ a, φ a = algebraMap R B (algebraMap A R a) := fun a => IsScalarTower.algebraMap_apply A R B a
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → Derivation ℤ B B, ∀ l a, δ l (φ a) = φ (d l a) := by
    choose aux_sym_4526 h_step_50717 using fun l => hS A R (d l)
    choose h_step_11878 h_step_49986 using fun l => hC R (maximalIdeal R) (aux_sym_4526 l)
    exact ⟨h_step_11878, fun l a => by rw [hφ, hφ, ← h_step_50717]; exact h_step_49986 l _⟩
  have : Module.Flat A B := Module.Flat.trans A R B
  have : IsLocalHom φ := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have h1 : algebraMap A R a ∈ maximalIdeal R :=
      hmax ▸ Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 hna)
    rw [hφ] at ha
    exact (IsLocalRing.mem_maximalIdeal _).1 h1 (isUnit_of_map_unit _ _ ha)
  obtain ⟨F, _, O', ι, ρ', hcomm, h_step_38586, hcomap⟩ := hV A B K ρ O hdom
  have h_step_39170 : ∀ a, ρ' (φ a) = ι (ρ a) := fun a => RingHom.congr_fun hcomm a
  have h_step_26873 : Ideal.span (Set.range fun i => φ (p i)) = maximalIdeal B := by
    have h_step_9677 : Ideal.map φ (maximalIdeal A) = maximalIdeal B := by
      rw [AdicCompletion.maximalIdeal_eq_map, ← congrArg (Ideal.map (algebraMap R B)) hmax, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq]
    rw [← h_step_9677, ← hp, Ideal.map_span, ← Set.range_comp]
    rfl
  have hunit : IsUnit (aux_sym_211 δ fun i => φ (p i)) := by
    have := h_step_4656.map φ
    rwa [eq_of_ring_hom_lem_25 φ d δ hδ] at this
  obtain ⟨l, hl⟩ := hP B n r δ (fun i => φ (p i)) z h_step_26873 hunit hz
  let v := O'.valuation.comap ρ'
  have h_step_13463 : Associated (φ h) (∏ i, z i) := by rw [hφ]; exact h_step_45794
  have hv1 : ∀ a, v a ≤ 1 := fun a => (O'.valuation_le_one_iff _).2 (h_step_38586.1 a)
  have hz' : ∀ i, v (z i) ≠ 0 ∧ v (z i) < 1 := by
    intro i
    refine ⟨?_, h_step_38586.2 (z i) (hz.1 i)⟩
    obtain ⟨w, hw⟩ := h_step_13463
    have aux_sym_8200 : ρ' (∏ i, z i) ≠ 0 := by
      rw [← hw, map_mul, h_step_39170]
      exact mul_ne_zero ((map_ne_zero ι).2 h_step_9996) ((w.isUnit.map ρ').ne_zero)
    rw [map_prod, Finset.prod_ne_zero_iff] at aux_sym_8200
    exact (Valuation.ne_zero_iff O'.valuation).2 (aux_sym_8200 i (Finset.mem_univ i))
  obtain ⟨aux_sym_899, hlen, aux_sym_8036, hineq⟩ := hB B O'.ValueGroup v r (δ ∘ l) z (φ h) hv1 hz' hl h_step_13463
  let u : Fin n → A := fun i => Sum.elim (fun m => listDef_78 d ((aux_sym_899 m).map l) h) (fun c => y c.1)
    ((auxDef_1021 l).symm i)
  have hul : ∀ m, u (l m) = listDef_78 d ((aux_sym_899 m).map l) h := by
    intro m
    simp only [u, ← aux_eq_lem_6209 l m, Equiv.symm_apply_apply, Sum.elim_inl]
  have huc : ∀ c : {i // i ∉ Set.range l}, u c.1 = y c.1 := by
    intro c
    simp only [u, ← aux_eq_lem_11465 l c, Equiv.symm_apply_apply, Sum.elim_inr]
  have aux_sym_5952 : φ (aux_sym_211 d u) = aux_sym_211 (δ ∘ l) fun m => listDef_78 (δ ∘ l) (aux_sym_899 m) (φ h) := by
    rw [eq_of_ring_hom_lem_25 φ d δ hδ]
    refine eq_of_derivation_lem_174 l δ _ _ (fun m => by rw [hul, eq_of_derivation_ring_hom_lem_26 φ d δ hδ]) ?_
    intro i hi j
    rw [show i = (⟨i, hi⟩ : {i // i ∉ Set.range l}).1 from rfl, huc, hδ, hy]
    split_ifs <;> simp
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_embedding l
  refine ⟨u, fun i => ?_, fun h0 => aux_sym_8036 ?_, ?_⟩
  · rcases hs : (auxDef_1021 l).symm i with m | c
    · exact Or.inr ⟨(aux_sym_899 m).map l, by simpa using (hlen m).trans_le hrn, by simp [u, hs]⟩
    · exact Or.inl ⟨c.1, by simp [u, hs]⟩
  · change O'.valuation (ρ' _) = 0
    rw [← aux_sym_5952, h_step_39170, h0, map_zero, map_zero]
  · have hequiv : (O'.valuation.comap ι).IsEquiv O.valuation :=
      Valuation.isEquiv_of_val_le_one fun x => by
        rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
          ValuationSubring.valuation_le_one_iff, ← hcomap, ValuationSubring.mem_comap]
    rw [← map_prod O.valuation, ← map_prod ρ, ← map_mul O.valuation, ← map_mul ρ]
    refine (hequiv _ _).1 ?_
    simp only [Valuation.comap_apply, map_mul, ← h_step_39170, aux_sym_5952]
    change v (φ (∏ i, u i)) ≤ v (φ h) * v (aux_sym_211 (δ ∘ l) fun m => listDef_78 (δ ∘ l) (aux_sym_899 m) (φ h))
    rw [map_prod, map_prod, ← (auxDef_1021 l).prod_comp, Fintype.prod_sum_type]
    simp only [aux_eq_lem_6209, aux_eq_lem_11465, hul, huc, eq_of_derivation_ring_hom_lem_26 φ d δ hδ]
    calc _ ≤ ∏ m, v (listDef_78 (δ ∘ l) (aux_sym_899 m) (φ h)) :=
          mul_le_of_le_one_right' (Finset.prod_le_one fun c _ => hv1 _)
      _ ≤ _ := hineq

end aux_sym_5167.AuxNs416
