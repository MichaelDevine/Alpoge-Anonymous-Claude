module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation24
public import Proofs.NumberField.NumberFieldDerivationMvpoly27

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2660
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.AuxNs890

namespace AuxNs6116
open Polynomial

variable {K : Type} [Field K] [CharZero K]

theorem of_ring_hom_alg_hom_lem_41 {A B C E : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra A B] [Algebra C E] (φ : A ≃+* C) (ψ : B →+* E) (hψ : Function.Injective ψ)
    (h : (algebraMap C E).comp (φ : A →+* C) = ψ.comp (algebraMap A B)) {a : B} (ha : IsIntegral C (ψ a)) :
    IsIntegral A a := by
  obtain ⟨p, hp, hpa⟩ := ha
  refine ⟨p.map (φ.symm : C →+* A), hp.map _, hψ ?_⟩
  rw [map_zero, Polynomial.hom_eval₂, ← h, Polynomial.eval₂_map, RingHom.comp_assoc, RingEquiv.comp_symm, RingHom.comp_id]
  exact hpa

theorem intermediate_field_mem_of_derivation_lem_3 (D : Derivation ℚ K K) (K₁ : IntermediateField ℚ K) (S : Set K)
    (hS : ∀ g ∈ S, g ∈ K₁ ∧ D g ∈ K₁) : ∀ c ∈ IntermediateField.adjoin ℚ S, c ∈ K₁ ∧ D c ∈ K₁ := by
  intro c hc
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap q => exact ⟨K₁.algebraMap_mem q, by rw [D.map_algebraMap]; exact zero_mem _⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
  | inv x _ hx =>
    refine ⟨inv_mem hx.1, ?_⟩
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx.1) 2)) hx.2
  | mul x y _ _ hx hy =>
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)

theorem aux_sym_2550 (R : Subalgebra ℚ K) (T : Set K) (hT : ∀ y ∈ T, IsAlgebraic R y) :
    ∀ y ∈ IntermediateField.adjoin ℚ T, IsAlgebraic R y := by
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap q => rw [IsScalarTower.algebraMap_apply ℚ R K]; exact isAlgebraic_algebraMap _
  | add x y _ _ hx hy => exact hx.add hy
  | inv x _ hx => exact IsAlgebraic.inv_iff.mpr hx
  | mul x y _ _ hx hy => exact hx.mul hy

theorem aeval_mem_of_intermediate_field_derivation_lem (D : Derivation ℚ K K) (F K₁ : IntermediateField ℚ K) (hF : ∀ c ∈ F, c ∈ K₁ ∧ D c ∈ K₁)
    {b : K} (hb : b ∈ K₁) (p : F[X]) :
    aeval b p ∈ K₁ ∧ D (aeval b p) - aeval b (derivative p) * D b ∈ K₁ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    have e : D (aeval b (p + q)) - aeval b (derivative (p + q)) * D b =
        (D (aeval b p) - aeval b (derivative p) * D b) + (D (aeval b q) - aeval b (derivative q) * D b) := by
      simp only [map_add]; ring
    rw [e]
    exact add_mem hp.2 hq.2
  | monomial n c =>
    have hc := hF c c.2
    refine ⟨by rw [Polynomial.aeval_monomial]; exact mul_mem hc.1 (pow_mem hb n), ?_⟩
    have e : D (aeval b (monomial n c)) - aeval b (derivative (monomial n c)) * D b = b ^ n * D c := by
      rw [Polynomial.aeval_monomial, derivative_monomial, Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, IntermediateField.algebraMap_apply]
      ring
    rw [e]
    exact mul_mem (pow_mem hb n) hc.2

theorem mem_of_intermediate_field_derivation_lem_2 (D : Derivation ℚ K K) (F K₁ : IntermediateField ℚ K)
    (hF : ∀ c ∈ F, c ∈ K₁ ∧ D c ∈ K₁) {b : K} (hb : b ∈ K₁) (hint : IsIntegral F b) : D b ∈ K₁ := by
  have hu := (aeval_mem_of_intermediate_field_derivation_lem D F K₁ hF hb (derivative (minpoly F b))).1
  have h2 := (aeval_mem_of_intermediate_field_derivation_lem D F K₁ hF hb (minpoly F b)).2
  rw [minpoly.aeval, map_zero, zero_sub] at h2
  have aux_sym_8036 : aeval b (derivative (minpoly F b)) ≠ 0 :=
    (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval F b)
  have := mul_mem (inv_mem hu) (neg_mem h2)
  rwa [neg_neg, ← mul_assoc, inv_mul_cancel₀ aux_sym_8036, one_mul] at this

def intermediateFieldDerivationDef_3 (D : Derivation ℚ K K) (K₁ : IntermediateField ℚ K) (h : ∀ y ∈ K₁, D y ∈ K₁) :
    Derivation ℚ K₁ K₁ where
  toFun y := ⟨D y, h y y.2⟩
  map_add' a b := Subtype.ext (map_add D (a : K) (b : K))
  map_smul' c a := Subtype.ext (D.map_smul c (a : K))
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' a b := Subtype.ext (by simp [D.leibniz])

@[simp]
theorem eq_of_intermediate_field_derivation_lem_9 (D : Derivation ℚ K K) (K₁ : IntermediateField ℚ K) (h : ∀ y ∈ K₁, D y ∈ K₁) (y : K₁) :
    (intermediateFieldDerivationDef_3 D K₁ h y : K) = D y :=
  rfl

end AuxNs6116

open AuxNs6116 in
theorem aux_lem_18213 : auxDef_8312 := by
  intro h K _ _ R D H x N _ hfg h_step_3064 h_step_51876 h_step_8519 h_step_18469 hx h_step_39941
  classical
  obtain ⟨s, hs⟩ := hfg
  set t : Finset K := s ∪ s.image D ∪ {x}
  set K₁ := IntermediateField.adjoin ℚ (t : Set K)
  have ht : ∀ y ∈ (t : Set K), y ∈ K₁ := fun y hy => IntermediateField.subset_adjoin ℚ _ hy
  have hmem : ∀ y, y ∈ (t : Set K) ↔ (y ∈ s ∨ ∃ g ∈ s, D g = y) ∨ y = x := by
    intro y
    simp [t]
    exact or_comm
  have hsK : ∀ g ∈ (s : Set K), g ∈ K₁ ∧ D g ∈ K₁ := fun g hg =>
    ⟨ht g ((hmem g).mpr (Or.inl (Or.inl hg))), ht _ ((hmem _).mpr (Or.inl (Or.inr ⟨g, hg, rfl⟩)))⟩
  have h_step_2664 : ∀ g ∈ (s : Set K), g ∈ R := fun g hg => hs ▸ Algebra.subset_adjoin hg
  have hRK : ∀ r ∈ R, r ∈ K₁ := by
    intro r hr
    rw [← hs] at hr
    exact (Algebra.adjoin_le (S := K₁.toSubalgebra) (fun g hg => (hsK g hg).1)) hr
  set F := IntermediateField.adjoin ℚ (s : Set K)
  have hF := intermediate_field_mem_of_derivation_lem_3 D K₁ s hsK
  have h_step_47733 : R ≤ F.toSubalgebra := by
    rw [← hs]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ _)
  have halg : ∀ y ∈ K₁, IsAlgebraic R y := by
    refine aux_sym_2550 R _ fun y hy => ?_
    rcases (hmem y).mp hy with (hy | ⟨g, hg, rfl⟩) | rfl
    · exact isAlgebraic_algebraMap (⟨y, h_step_2664 y hy⟩ : R)
    · exact (h_step_3064 g (h_step_2664 g hg)).isAlgebraic
    · exact hx
  have hstab : ∀ y ∈ K₁, D y ∈ K₁ := fun y hy =>
    mem_of_intermediate_field_derivation_lem_2 D F K₁ hF hy
      (show IsAlgebraic F y from IsAlgebraic.tower_top_of_subalgebra_le h_step_47733 (halg y hy)).isIntegral
  set R₁ : Subalgebra ℚ K₁ := R.comap K₁.val with hR₁
  let D₁ := intermediateFieldDerivationDef_3 D K₁ hstab
  let φ₀ : R₁ →+* R :=
    { toFun := fun r => ⟨((r : K₁) : K), r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Bijective φ₀ :=
    ⟨fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun r : R => (r : K)) hab)),
      fun r => ⟨⟨⟨r, hRK r r.2⟩, r.2⟩, rfl⟩⟩
  let φ := RingEquiv.ofBijective φ₀ hφ
  have hcomp : (algebraMap R K).comp (φ : R₁ →+* R) = (K₁.val : K₁ →+* K).comp (algebraMap R₁ K₁) :=
    RingHom.ext fun _ => rfl
  have hinj : Function.Injective (K₁.val : K₁ →+* K) := Subtype.val_injective
  have hint : ∀ y : K₁, IsIntegral R (y : K) → IsIntegral R₁ y := fun y hy =>
    of_ring_hom_alg_hom_lem_41 φ (K₁.val : K₁ →+* K) hinj hcomp hy
  have h_step_41442 : (⊤ : IntermediateField ℚ K₁).FG := by
    refine IntermediateField.fg_def.mpr ⟨Subtype.val ⁻¹' (t : Set K),
      t.finite_toSet.preimage Subtype.val_injective.injOn, ?_⟩
    apply IntermediateField.map_injective K₁.val
    rw [IntermediateField.adjoin_map, IntermediateField.coe_val,
      Set.image_preimage_eq_of_subset (fun y hy => ⟨⟨y, ht y hy⟩, rfl⟩), ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
  have h_step_18297 : R₁.FG := by
    refine Subalgebra.fg_of_fg_map R₁ K₁.val Subtype.val_injective ?_
    rw [hR₁, Subalgebra.map_comap_eq, inf_eq_left.mpr fun r hr => ⟨⟨r, hRK r hr⟩, rfl⟩]
    exact ⟨s, hs⟩
  have h_step_41729 : ∀ y : K₁, IsAlgebraic R₁ y := fun y =>
    (isAlgebraic_ringHom_iff_of_comp_eq φ (K₁.val : K₁ →+* K) hinj hcomp).mp (halg y y.2)
  have hxK : x ∈ K₁ := ht x ((hmem x).mpr (Or.inr rfl))
  have hHK := hRK H h_step_51876
  have key := h K₁ R₁ D₁ ⟨H, hHK⟩ ⟨x, hxK⟩ N ⟨h_step_41442, h_step_41729⟩ h_step_18297
    (fun r hr => hint _ (by simpa [D₁] using h_step_3064 _ hr)) h_step_51876 (fun e => h_step_8519 (congrArg Subtype.val e))
    (hint _ (by simpa [D₁] using h_step_18469)) (h_step_41729 _) (hint _ (by simpa [D₁] using h_step_39941))
  simpa [D₁] using IsIntegral.map_of_comp_eq (φ : R₁ →+* R) (K₁.val : K₁ →+* K) hcomp key

end aux_sym_5167.AuxNs2660
