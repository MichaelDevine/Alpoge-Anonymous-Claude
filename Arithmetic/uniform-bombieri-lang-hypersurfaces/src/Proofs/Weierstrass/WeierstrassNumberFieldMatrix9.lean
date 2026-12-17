module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField16
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix10
public import Proofs.NumberField.NumberFieldMvpolyPoly74
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField5
public import Proofs.Weierstrass.WeierstrassRingHomAlgHomEqZero
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq20
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly78
public import Proofs.NumberField.NumberFieldMvpolyPoly73
public import Proofs.NumberField.NumberFieldMatrixDetEq11

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem aux_lem_29114 (hU : weierstrassComplexDef_31) (h_step_26352 : weierstrassComplexDef_6) (h_step_39657 : weierstrassNumberFieldZmodDef)
    (hF : weierstrassComplexDef_18) (aux_sym_812 : weierstrassNumberFieldMatrixDef_13) (h_step_52469 : complexDef_59)
    (h_step_19722 : mvpolyPolyRingHomDef) (h_step_43374 : matrixZmodDef_19) (h_step_40647 : zmodComplexDef_3) (h_step_7988 : zmodComplexDef_18)
    (aux_sym_5952 : complexDef_569) (h_step_3617 : auxDef_3268) (aux_sym_2643 : mvpolyIdealAlgHomDef_6) : aux_sym_3910 := by
  intro K _ _ W₁ W₂ σ₀ p _ hΔ₁ h_step_12010 hp
  obtain ⟨W, rfl, rfl⟩ : ∃ W : Fin 2 → WeierstrassCurve K, W 0 = W₁ ∧ W 1 = W₂ :=
    ⟨![W₁, W₂], rfl, rfl⟩
  have hW : ∀ i, (W i).Δ ≠ 0 := Fin.forall_fin_two.2 ⟨hΔ₁, h_step_12010⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨L, _, _, _, _, _, ι, rfl, ⟨ζ, hζ⟩, h_step_40667⟩ :=
    weierstrass_galois_eq_zero_of_prime_lem hU h_step_26352 h_step_39657 K W hW σ₀ p hp3
  have hV : ∀ i, ((W i).map (ι.comp (algebraMap K L))).Δ ≠ 0 := fun i => by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 (hW i)
  choose h_step_27211 aux_sym_4538 hc using fun (V : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) =>
    weierstrass_zmod_ne_zero_of_prime_lem_3 hU h_step_26352 V hV p
  choose e he using fun i : Fin 2 => zmod_eq_zero_of_weierstrass_ring_hom_lem (W i) ι p (aux_sym_4538 _ (hV i))
    (hc _ (hV i)).2.2.1 (hc _ (hV i)).2.2.2.1 (h_step_40667 i)
  let τ : Fin 2 → ℍ := fun i => ⟨(h_step_27211 _ (hV i)).ω₁ / (h_step_27211 _ (hV i)).ω₂, (hc _ (hV i)).2.1⟩
  have h_step_35904 : IsPrimitiveRoot ζ p := by
    have h1 : IsPrimitiveRoot (zmodComplexDef_20 p) p := by
      have h := ZMod.stdAddChar_coe (N := p) 1
      simp only [Int.cast_one, mul_one] at h
      rw [zmodComplexDef_20, h]
      exact Complex.isPrimitiveRoot_exp p (NeZero.ne p)
    rw [← hζ] at h1
    exact h1.of_map_of_injective ι.injective
  have hcyc : ∀ x ∈ aux_sym_540 p, x ∈ ι.fieldRange := by
    intro x hx
    have hle : aux_sym_540 p ≤ ι.fieldRange.toSubring :=
      Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨ζ, hζ⟩)
    exact hle hx
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, ζ, W,
    e, τ, rfl, rfl, h_step_35904, rfl, ?_, fun i => ⟨(he i).2.1, (he i).2.2⟩, ?_, ?_, ?_⟩
  · intro aux_sym_3145
    have key : ∀ (V V' : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) (hV' : V'.Δ ≠ 0), V = V' →
        h_step_27211 V hV = h_step_27211 V' hV' ∧ ∀ v, (aux_sym_4538 V hV v).xRep 0 = (aux_sym_4538 V' hV' v).xRep 0 := by
      rintro V _ hV hV' rfl
      exact ⟨rfl, fun _ => rfl⟩
    have hk := key _ _ (hV 0) (hV 1) (by rw [aux_sym_3145])
    refine ⟨UpperHalfPlane.ext ?_, fun v => ι.injective ?_⟩
    · change (h_step_27211 _ (hV 0)).ω₁ / (h_step_27211 _ (hV 0)).ω₂ = (h_step_27211 _ (hV 1)).ω₁ / (h_step_27211 _ (hV 1)).ω₂
      rw [hk.1]
    · rw [(he 0).1, (he 1).1]
      exact hk.2 v
  · intro i
    refine ⟨h_step_27211 _ (hV i), (hc _ (hV i)).1, rfl, fun v aux_sym_6589 => ?_⟩
    rw [(he i).1 v, (hc _ (hV i)).2.2.2.2 v aux_sym_6589, WeierstrassCurve.map_b₂]
    rfl
  · intro σ i M hM
    exact det_eq_of_weierstrass_galois_lem aux_sym_812 h_step_39657 (W i) (hW i) p hp3 (e i) ⟨(he i).2.1, (he i).2.2⟩ ζ
      h_step_35904 σ M hM
  · intro t N A r b β n m R hL ψ hψ
    have hj : ∀ i, aux_sym_10519 (τ i) = ι (algebraMap K L (aux_sym_4971 (W i))) := by
      intro i
      obtain ⟨h2, h3⟩ := (hc _ (hV i)).1
      have hd : (W i).Δ = ((W i).c₄ ^ 3 - (W i).c₆ ^ 2) / 1728 := by
        rw [eq_div_iff (by norm_num), mul_comm]
        exact (W i).c_relation
      rw [eq_of_complex_lem_93 h_step_3617 (h_step_27211 _ (hV i)) (τ i) rfl, h2, h3, WeierstrassCurve.map_c₄,
        WeierstrassCurve.map_c₆, aux_sym_4971, hd]
      simp only [RingHom.comp_apply, map_div₀, map_sub, map_pow, map_ofNat]
      ring
    have hw : ∀ i k (v : Fin 2 → ZMod p), v ≠ 0 → zmodComplexDef_17 k p v (τ i) ∈ ι.fieldRange := by
      intro i k v aux_sym_6589
      obtain ⟨h0, h1, h2⟩ := weierstrass_eq_of_zmod_complex_lem p (h_step_27211 _ (hV i)) (τ i) rfl v
      obtain ⟨hg2, hg3⟩ := (hc _ (hV i)).1
      obtain ⟨a, ha⟩ : ∃ a : L, 12 * (h_step_27211 _ (hV i)).g₂ = ι a :=
        ⟨algebraMap K L (W i).c₄, by rw [hg2, WeierstrassCurve.map_c₄, RingHom.comp_apply]; ring⟩
      obtain ⟨c, hc'⟩ : ∃ c : L, 216 * (h_step_27211 _ (hV i)).g₃ = ι c :=
        ⟨algebraMap K L (W i).c₆, by rw [hg3, WeierstrassCurve.map_c₆, RingHom.comp_apply]; ring⟩
      obtain ⟨x, hx⟩ : ∃ x : L,
          (h_step_27211 _ (hV i)).weierstrassP (zmodComplexDef_19 p (h_step_27211 _ (hV i)) v) = ι x := by
        refine ⟨(e i v).xRep 0 + algebraMap K L (W i).b₂ / 12, ?_⟩
        rw [map_add, map_div₀, map_ofNat, (he i).1 v, (hc _ (hV i)).2.2.2.2 v aux_sym_6589,
          WeierstrassCurve.map_b₂, RingHom.comp_apply]
        ring
      fin_cases k
      · change zmodComplexDef_17 0 p v (τ i) ∈ _
        rw [h0, ha, hc', hx]
        exact ⟨a * c * x / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
      · change zmodComplexDef_17 1 p v (τ i) ∈ _
        rw [h1, ha, hc', hx]
        exact ⟨a ^ 2 * x ^ 2 / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
      · change zmodComplexDef_17 2 p v (τ i) ∈ _
        rw [h2, ha, hc', hx]
        exact ⟨c * x ^ 3 / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
    have hb : ∀ i (k : Fin r), b k (τ i) ∈ ι.fieldRange := fun i k =>
      AuxNs1031.mem_of_matrix_ring_hom_lem_2 h_step_19722 h_step_52469 h_step_43374 h_step_40647 h_step_7988 aux_sym_5952 h_step_3617 hF ι hp hcyc (τ i)
        ⟨_, (hj i).symm⟩ (hw i) hL k
    have hR : R ψ (τ 0) (τ 1) ∈ ι.fieldRange := by
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
      rw [eq_div_of_mul_eq hn ((mul_comm _ _).trans (hL.tensor ψ (τ 0) (τ 1) hψ))]
      refine Subfield.div_mem _ (Subfield.sum_mem _ fun k _ => Subfield.sum_mem _ fun k' _ =>
        Subfield.mul_mem _ (Subfield.mul_mem _ (hcyc _ (m ψ k k').2) (hb 0 k)) (hb 1 k')) ?_
      exact ⟨n, map_natCast ι n⟩
    obtain ⟨ρ, hρ⟩ := hR
    let θ : aux_sym_540 p →+* L := (ι.rangeRestrictFieldEquiv.symm : ι.fieldRange →+* L).comp
      ((aux_sym_540 p).subtype.codRestrict ι.fieldRange fun x => hcyc x x.2)
    have hθ : ∀ x, ι (θ x) = x := fun x => ι.rangeRestrictFieldEquiv_apply_symm_apply _
    refine ⟨ρ, hρ, fun w => ?_, fun σ => ?_⟩
    · exact AuxNs1031.le_of_number_field_matrix_lem_3 aux_sym_2643 ι θ hθ hL (τ 0) (τ 1) _ _ (hj 0).symm (hj 1).symm
        ψ hψ ρ hρ w
    · exact AuxNs1031.matrix_det_eq_of_ring_hom_lem_2 h_step_19722 h_step_52469 aux_sym_5952 ι hcyc hL (τ 0) (τ 1) (fun k => ⟨hb 0 k, hb 1 k⟩)
        _ _ (hj 0).symm (hj 1).symm ψ hψ ρ hρ σ

end AuxNs3019
