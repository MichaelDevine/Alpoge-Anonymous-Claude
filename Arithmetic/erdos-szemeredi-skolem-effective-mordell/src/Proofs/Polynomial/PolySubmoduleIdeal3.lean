import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

section
open Polynomial

theorem of_poly_ring_hom_lem_27 {V K K' : Type} [CommRing V] [IsDomain V] [Field K] [Field K']
    (s : V →+* K) (hs : Function.Injective s) (hV : V[X]) (hm : hV.Monic) (hK : K[X])
    (aux_sym_5082 : hV.map s = hK) (i : AdjoinRoot hK ≃+* K') (g : V[X])
    (hg : g.eval₂ ((i : AdjoinRoot hK →+* K').comp ((AdjoinRoot.of hK).comp s))
      (i (AdjoinRoot.root hK)) = 0) : hV ∣ g := by
  have key : ∀ r : V[X], r.eval₂ ((i : AdjoinRoot hK →+* K').comp ((AdjoinRoot.of hK).comp s))
      (i (AdjoinRoot.root hK)) = i (AdjoinRoot.mk hK (r.map s)) := by
    intro r
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ r ((algebraMap K (AdjoinRoot hK)).comp s)
      (i : AdjoinRoot hK →+* K') (AdjoinRoot.root hK)).symm
  have aux_sym_6294 : i (AdjoinRoot.mk hK (hV.map s)) = 0 := by
    rw [aux_sym_5082, AdjoinRoot.mk_self, map_zero]
  have hr : i (AdjoinRoot.mk hK ((g %ₘ hV).map s)) = 0 := by
    rw [← key]
    have h2 := Polynomial.modByMonic_add_div g hV
    have h3 : g %ₘ hV = g - hV * (g /ₘ hV) := eq_sub_of_add_eq h2
    rw [h3, Polynomial.eval₂_sub, Polynomial.eval₂_mul, hg, key hV, aux_sym_6294, zero_mul, sub_zero]
  have hdvd : hK ∣ (g %ₘ hV).map s := by
    rw [← AdjoinRoot.mk_eq_zero]
    exact (map_eq_zero_iff i i.injective).mp hr
  have hlt : ((g %ₘ hV).map s).degree < hK.degree := by
    rw [← aux_sym_5082, Polynomial.degree_map_eq_of_injective hs, Polynomial.degree_map_eq_of_injective hs]
    exact Polynomial.degree_modByMonic_lt g hm
  have h0 : g %ₘ hV = 0 := by
    have := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hlt
    exact (Polynomial.map_eq_zero_iff hs).mp this
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hm).mp h0

theorem alg_hom_eq_lem_158 (hC : ringHomDef_60) (hE : polyRingHomAlgHomDef) (M : AuxNs400)
    (Γ : aux_sym_2892 M) (x : Γ.L) (hx : IsAlgebraic M.auxDef_206 x) : ∃ c : M.auxDef_206, algebraMap M.auxDef_206 Γ.L c = x := by
  by_contra aux_sym_8036
  simp only [not_exists] at aux_sym_8036
  have hint : IsIntegral M.auxDef_206 x := hx.isIntegral
  have hirr : Irreducible (minpoly M.auxDef_206 x) := minpoly.irreducible hint
  have h_step_16576 : (minpoly M.auxDef_206 x).Monic := minpoly.monic hint
  have hsep : (minpoly M.auxDef_206 x).Separable := PerfectField.separable_of_irreducible hirr
  have aux_sym_8921 : 2 ≤ (minpoly M.auxDef_206 x).natDegree := by
    have h1 : (minpoly M.auxDef_206 x).natDegree ≠ 1 := fun h => by
      obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h
      exact aux_sym_8036 c hc
    have h0 : 0 < (minpoly M.auxDef_206 x).natDegree := minpoly.natDegree_pos hint
    omega
  obtain ⟨h, hh, -, h_step_47644⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts _).2
      (Polynomial.map_surjective _ IsLocalRing.residue_surjective (minpoly M.auxDef_206 x))) h_step_16576
  obtain ⟨K', _, i, huniq⟩ := hE M Γ h h_step_47644 (by rw [hh]; exact hirr)
  have hcomp := (hC M.K Γ.L Γ.V Γ.ρ ⊤ Γ.aux_sym_1139).1
  let s : Γ.V →+* M.K := Γ.V.subtype
  let β : M.O →+* Γ.V := (algebraMap M.O M.K).codRestrict Γ.V Γ.base
  have h_step_9443 : s.comp β = algebraMap M.O M.K := RingHom.ext fun _ => rfl
  have h_step_44508 : Γ.ρ.comp β = (algebraMap M.auxDef_206 Γ.L).comp (IsLocalRing.residue M.O) :=
    RingHom.ext fun a => Γ.const a
  have h_step_6005 : (h.map β).Monic := h_step_47644.map β
  have aux_sym_5082 : (h.map β).map s = h.map (algebraMap M.O M.K) := by rw [Polynomial.map_map, h_step_9443]
  have h_step_8067 : (h.map β).map Γ.ρ = (minpoly M.auxDef_206 x).map (algebraMap M.auxDef_206 Γ.L) := by
    rw [Polynomial.map_map, h_step_44508, ← Polynomial.map_map, hh]
  let ev : Γ.V[X] →+* K' := Polynomial.eval₂RingHom
    ((i : AdjoinRoot (h.map (algebraMap M.O M.K)) →+* K').comp ((AdjoinRoot.of _).comp s))
    (i (AdjoinRoot.root _))
  have h_step_2719 : ∀ g ∈ RingHom.ker ev, h.map β ∣ g := fun g hg =>
    of_poly_ring_hom_lem_27 s Subtype.val_injective _ h_step_6005 _ aux_sym_5082 i g hg
  have aux_sym_398 : ∀ v : Γ.V, ev (C v) = i (AdjoinRoot.of _ v.1) := fun v => by
    show Polynomial.eval₂ _ _ (C v) = _
    rw [Polynomial.eval₂_C]
    rfl
  have aux_sym_5102 : ((minpoly M.auxDef_206 x).map (algebraMap M.auxDef_206 Γ.L)).IsRoot x := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  obtain ⟨q, hq⟩ : ∃ q,
      q = (minpoly M.auxDef_206 x).map (algebraMap M.auxDef_206 Γ.L) /ₘ (Polynomial.X - Polynomial.C x) :=
    ⟨_, rfl⟩
  have hpq : (Polynomial.X - Polynomial.C x) * q = (minpoly M.auxDef_206 x).map (algebraMap M.auxDef_206 Γ.L) := by
    rw [hq]; exact Polynomial.mul_divByMonic_eq_iff_isRoot.mpr aux_sym_5102
  have h_step_14307 : q.eval x ≠ 0 := by
    have h0 : Polynomial.eval₂ (algebraMap M.auxDef_206 Γ.L) x (minpoly M.auxDef_206 x) = 0 := by
      rw [← Polynomial.aeval_def]; exact minpoly.aeval M.auxDef_206 x
    have h1 := hsep.eval₂_derivative_ne_zero (algebraMap M.auxDef_206 Γ.L) h0
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, ← hpq] at h1
    simpa [Polynomial.derivative_mul] using h1
  have h_step_32603 : 1 ≤ q.natDegree := by
    rw [hq, Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C x),
      Polynomial.natDegree_map, Polynomial.natDegree_X_sub_C]
    omega
  let φ : Γ.V[X] →+* Γ.L[X] := Polynomial.mapRingHom Γ.ρ
  have h_step_41970 : ∀ v : Γ.V, Γ.ρ v = 0 → φ (C v) = 0 := fun v aux_sym_6589 => by
    simp [φ, aux_sym_6589]
  have h_step_3869 : ∀ g ∈ RingHom.ker ev, ∃ t, φ g = (minpoly M.auxDef_206 x).map (algebraMap M.auxDef_206 Γ.L) * t :=
    fun g hg => by
      obtain ⟨t, rfl⟩ := h_step_2719 g hg
      exact ⟨φ t, by rw [map_mul]; exact congrArg (· * φ t) h_step_8067⟩
  let J₁ : Ideal Γ.V[X] := RingHom.ker ((Polynomial.evalRingHom x).comp φ)
  let J₂ : Ideal Γ.V[X] := Ideal.comap φ (Ideal.span {q})
  have hW : ∀ J : Ideal Γ.V[X], RingHom.ker ev ≤ J → (1 : Γ.V[X]) ∉ J →
      (∀ v : Γ.V, Γ.ρ v = 0 → C v ∈ J) → ∃ W : ValuationSubring K',
        (∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) ∧ ∀ g ∈ J, ev g ∈ W.nonunits := by
    intro J aux_sym_5952 h1 h_step_23322
    have hI : Ideal.map ev.rangeRestrict J ≠ ⊤ := by
      intro htop
      apply h1
      have hc := Ideal.comap_map_of_surjective' ev.rangeRestrict ev.rangeRestrict_surjective J
      rw [htop, Ideal.comap_top, RingHom.ker_rangeRestrict, sup_eq_left.mpr aux_sym_5952] at hc
      rw [← hc]
      exact Submodule.mem_top
    obtain ⟨W, h_step_28865, h_step_2295⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    have hmem : ∀ g ∈ J, ev g ∈ W.nonunits := fun g hg =>
      h_step_2295 ⟨ev.rangeRestrict g, Ideal.mem_map_of_mem _ hg, rfl⟩
    refine ⟨W, fun f => ⟨fun hf => ?_, fun hf => ?_⟩, hmem⟩
    · by_contra h_step_6581
      have hn : f⁻¹ ∈ Γ.V.nonunits := Γ.V.inv_mem_nonunits_iff.mpr (Or.inr h_step_6581)
      have hinv : f⁻¹ ∈ Γ.V := Γ.V.mem_of_valuation_le_one _ (Γ.V.mem_nonunits_iff.mp hn).le
      have h_step_22640 : Γ.ρ ⟨f⁻¹, hinv⟩ = 0 := (hcomp _).mpr (Γ.V.mem_nonunits_iff.mp hn)
      have h2 := hmem _ (h_step_23322 _ h_step_22640)
      rw [aux_sym_398] at h2
      have aux_sym_706 : f ≠ 0 := fun h0 => h_step_6581 (h0 ▸ Γ.V.zero_mem)
      have hmul : i (AdjoinRoot.of _ f) * i (AdjoinRoot.of _ f⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ aux_sym_706, map_one, map_one]
      have hinv' : i (AdjoinRoot.of _ f⁻¹) = (i (AdjoinRoot.of _ f))⁻¹ :=
        eq_inv_of_mul_eq_one_right hmul
      rw [hinv', W.inv_mem_nonunits_iff] at h2
      rcases h2 with h2 | h2
      · rw [h2, zero_mul] at hmul
        exact zero_ne_one hmul
      · exact h2 hf
    · have h3 : ev (C ⟨f, hf⟩) ∈ W := h_step_28865 ⟨C ⟨f, hf⟩, rfl⟩
      rwa [aux_sym_398] at h3
  have hJ₁ : RingHom.ker ev ≤ J₁ := fun g hg => by
    obtain ⟨t, ht⟩ := h_step_3869 g hg
    show Polynomial.eval x (φ g) = 0
    rw [ht, Polynomial.eval_mul, aux_sym_5102.eq_zero, zero_mul]
  have h_step_18401 : RingHom.ker ev ≤ J₂ := fun g hg => by
    obtain ⟨t, ht⟩ := h_step_3869 g hg
    show φ g ∈ Ideal.span {q}
    rw [ht, Ideal.mem_span_singleton, ← hpq]
    exact ⟨(Polynomial.X - Polynomial.C x) * t, by ring⟩
  obtain ⟨b, hb⟩ := Polynomial.map_surjective Γ.ρ Γ.aux_sym_1139 (C (q.eval x)⁻¹ * q)
  have hb₂ : b ∈ J₂ := by
    show φ b ∈ Ideal.span {q}
    rw [Ideal.mem_span_singleton]
    exact Dvd.intro_left _ hb.symm
  have hb₁ : 1 - b ∈ J₁ := by
    show Polynomial.eval x (φ (1 - b)) = 0
    rw [map_sub, map_one]
    show Polynomial.eval x (1 - b.map Γ.ρ) = 0
    rw [hb, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      inv_mul_cancel₀ h_step_14307, sub_self]
  obtain ⟨W₁, hW₁, hn₁⟩ := hW J₁ hJ₁ (by
    show Polynomial.eval x (φ 1) ≠ 0
    rw [map_one, Polynomial.eval_one]
    exact one_ne_zero) (fun v aux_sym_6589 => by
      show Polynomial.eval x (φ (C v)) = 0
      rw [h_step_41970 v aux_sym_6589, Polynomial.eval_zero])
  obtain ⟨W₂, hW₂, hn₂⟩ := hW J₂ h_step_18401 (by
    show φ 1 ∉ Ideal.span {q}
    rw [map_one, Ideal.mem_span_singleton]
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hu)
    omega) (fun v aux_sym_6589 => by
      show φ (C v) ∈ Ideal.span {q}
      rw [h_step_41970 v aux_sym_6589]
      exact Ideal.zero_mem _)
  obtain rfl := huniq W₁ W₂ hW₁ hW₂
  have hsum := W₁.nonunits.add_mem (hn₁ _ hb₁) (hn₂ _ hb₂)
  rw [← map_add, sub_add_cancel, map_one, ValuationSubring.mem_nonunits_iff, map_one] at hsum
  exact lt_irrefl _ hsum

end

theorem aux_lem_22735 : auxDef_2807 := by
  intro hC hG hE M Γ
  exact ⟨(hG M Γ).2.1, fun x hx => alg_hom_eq_lem_158 hC hE M Γ x hx⟩

end aux_sym_5167.AuxNs2369
