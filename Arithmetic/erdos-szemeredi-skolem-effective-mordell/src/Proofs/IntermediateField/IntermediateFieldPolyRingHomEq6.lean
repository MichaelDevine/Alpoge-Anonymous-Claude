module
public import Proofs.IntermediateField.IntermediateFieldPolyLocalRing
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq13
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]

theorem poly_eq_lem_88 {F E : Type} [Field F] [Field E] [Algebra F E] {x y z : E}
    (hz : z ∈ Algebra.adjoin F {x, y}) : ∃ p : F[X][Y], aevalAeval x y p = z := by
  have hle : Algebra.adjoin F {x, y} ≤ (aevalAeval x y : F[X][Y] →ₐ[F] E).range := by
    rw [Algebra.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨C X, aevalAeval_X x y⟩, ⟨Y, aevalAeval_Y x y⟩⟩
  exact hle hz

theorem poly_ne_zero_lem_33 {F E : Type} [Field F] [Field E] [Algebra F E] {x y : E}
    (htop : adjoin F {x, y} = ⊤) (g : E) :
    ∃ p q : F[X][Y], aevalAeval x y q ≠ 0 ∧ g = aevalAeval x y p / aevalAeval x y q := by
  have hg : g ∈ adjoin F {x, y} := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 hg
  obtain ⟨p, rfl⟩ := poly_eq_lem_88 ha
  obtain ⟨q, rfl⟩ := poly_eq_lem_88 hb
  by_cases hq : aevalAeval x y q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨p, q, hq, rfl⟩

theorem eq_of_poly_ring_hom_lem_12 (V : ValuationSubring k) (r : V →+* aux_sym_1352) (hr : Function.Surjective r)
    (hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1) {G : V[X][Y]} {x y : L} {aux_sym_7898 yb : aux_sym_1288}
    (h : AuxNs2547 x y (G.map (mapRingHom (algebraMap V k))))
    (hb : AuxNs2547 aux_sym_7898 yb (G.map (mapRingHom r))) :
    ∃ R : AuxNs353 k L aux_sym_1352 aux_sym_1288, R.algHomComapDef_15 = V ∧ (∀ a : V, R.auxDef_8635 a = r a) ∧ y ∈ R.W ∧
      R.aux_sym_269 x = aux_sym_7898 ∧ R.aux_sym_269 y = yb ∧ R.AuxNs4300 x := by
  set f : V →+* k := algebraMap V k with hf
  have hinj : Function.Injective (mapRingHom f) :=
    map_injective f (show Function.Injective (fun a : V => (a : k)) from Subtype.val_injective)
  have h_step_40784 : G.Monic := monic_of_injective hinj h.monic
  have h_step_39180 : (G.map (mapRingHom f)).natDegree = G.natDegree := h_step_40784.natDegree_map _
  have h_step_33452 : (G.map (mapRingHom r)).natDegree = G.natDegree := h_step_40784.natDegree_map _
  let ev : V[X][Y] →+* L :=
    (aevalAeval x y : k[X][Y] →ₐ[k] L).toRingHom.comp (mapRingHom (mapRingHom f))
  let aux_sym_1359 : V[X][Y] →+* aux_sym_1288 :=
    (aevalAeval aux_sym_7898 yb : aux_sym_1352[X][Y] →ₐ[aux_sym_1352] aux_sym_1288).toRingHom.comp (mapRingHom (mapRingHom r))
  have aux_sym_398 : ∀ u, ev u = aevalAeval x y (u.map (mapRingHom f)) := fun _ => rfl
  have h_step_19907 : ∀ u, aux_sym_1359 u = aevalAeval aux_sym_7898 yb (u.map (mapRingHom r)) := fun _ => rfl
  have aux_sym_5181 : ∀ u, ev u = 0 → aux_sym_1359 u = 0 := by
    intro u hu
    have aux_sym_2075 := modByMonic_add_div u G
    have aux_sym_3024 : (u %ₘ G).map (mapRingHom f) = 0 := by
      apply h.eq_zero_of_poly_lem_7
      · rw [degree_map_eq_of_injective hinj, h_step_39180]
        exact (degree_modByMonic_lt _ h_step_40784).trans_eq (degree_eq_natDegree h_step_40784.ne_zero)
      · have h1 := congrArg ev aux_sym_2075
        rw [map_add, map_mul, hu, aux_sym_398 G, h.aeval_eq_zero, zero_mul, add_zero] at h1
        rw [← aux_sym_398]
        exact h1
    rw [Polynomial.map_eq_zero_iff hinj] at aux_sym_3024
    rw [← aux_sym_2075, aux_sym_3024, zero_add, map_mul, h_step_19907 G, hb.aeval_eq_zero, zero_mul]
  let A : Subring L := ev.range
  have hsurj : Function.Surjective ev.rangeRestrict := RingHom.rangeRestrict_surjective ev
  have h_step_42838 : RingHom.ker ev.rangeRestrict ≤ RingHom.ker aux_sym_1359 := fun u hu => by
    rw [RingHom.mem_ker] at hu ⊢
    exact aux_sym_5181 u (congrArg Subtype.val hu)
  let ρ : A →+* aux_sym_1288 := ev.rangeRestrict.liftOfSurjective hsurj ⟨aux_sym_1359, h_step_42838⟩
  have hρ : ∀ u, ρ (ev.rangeRestrict u) = aux_sym_1359 u := fun u =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have h_step_50026 : ∀ a : V, ev (C (C a)) = algebraMap k L a := fun a => by
    rw [aux_sym_398]; simp [hf]
  have h_step_9831 : ∀ a : V, aux_sym_1359 (C (C a)) = algebraMap aux_sym_1352 aux_sym_1288 (r a) := fun a => by
    rw [h_step_19907]; simp
  have h_step_17920 : ∀ a : V, algebraMap k L a ∈ A := fun a => ⟨C (C a), h_step_50026 a⟩
  have h_step_42259 : ∀ a : V, ρ ⟨algebraMap k L a, h_step_17920 a⟩ = algebraMap aux_sym_1352 aux_sym_1288 (r a) := fun a => by
    rw [← h_step_9831, ← hρ]
    congr 1
    exact Subtype.ext (h_step_50026 a).symm
  have h_step_47151 : ∀ g : aux_sym_1288, ∃ a b : A, ρ b ≠ 0 ∧ g = ρ a / ρ b := by
    intro g
    obtain ⟨p, q, hq, rfl⟩ := poly_ne_zero_lem_33 hb.aux_sym_5582 g
    have hs := map_surjective (mapRingHom r) (map_surjective r hr)
    obtain ⟨P, rfl⟩ := hs p
    obtain ⟨Q, rfl⟩ := hs q
    refine ⟨ev.rangeRestrict P, ev.rangeRestrict Q, ?_, ?_⟩
    · rw [hρ, h_step_19907]; exact hq
    · rw [hρ, hρ, h_step_19907, h_step_19907]
  have aux_sym_3318 : ∀ p : k[X][Y], aevalAeval x y p ≠ 0 →
      ∃ (c : k) (u : V[X][Y]), aux_sym_1359 u ≠ 0 ∧ aevalAeval x y p = algebraMap k L c * ev u := by
    intro p hp
    set aux_sym_2949 := G.map (mapRingHom f) with h_step_36882
    set p' := p %ₘ aux_sym_2949 with h_step_34005
    have hp' : aevalAeval x y p' = aevalAeval x y p := by
      have h1 := congrArg (aevalAeval x y : k[X][Y] →ₐ[k] L) (modByMonic_add_div p aux_sym_2949)
      rw [map_add, map_mul, h.aeval_eq_zero, zero_mul, add_zero] at h1
      exact h1
    have h_step_30657 : p' ≠ 0 := fun h0 => hp (by rw [← hp', h0, map_zero])
    have h_step_25700 : p'.degree < G.natDegree := by
      rw [← h_step_39180]
      exact (degree_modByMonic_lt _ h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
    let s : Finset (Σ _ : ℕ, ℕ) := p'.support.sigma fun j => (p'.coeff j).support
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ : ∃ j, p'.coeff j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h_step_30657 (Polynomial.ext hc)
      obtain ⟨i, hi⟩ : ∃ i, (p'.coeff j).coeff i ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hj (Polynomial.ext hc)
      exact ⟨⟨j, i⟩, Finset.mem_sigma.2 ⟨mem_support_iff.2 hj, mem_support_iff.2 hi⟩⟩
    obtain ⟨⟨j₀, i₀⟩, hmem, hmax⟩ :=
      s.exists_max_image (fun aux_sym_9285 => V.valuation ((p'.coeff aux_sym_9285.1).coeff aux_sym_9285.2)) hs
    set c := (p'.coeff j₀).coeff i₀ with h_step_47321
    have hc : c ≠ 0 := mem_support_iff.1 (Finset.mem_sigma.1 hmem).2
    have hle : ∀ j i, V.valuation ((p'.coeff j).coeff i) ≤ V.valuation c := by
      intro j i
      by_cases h0 : (p'.coeff j).coeff i = 0
      · rw [h0, map_zero]; exact zero_le
      · have hj : p'.coeff j ≠ 0 := fun h1 => h0 (by rw [h1, coeff_zero])
        exact hmax ⟨j, i⟩ (Finset.mem_sigma.2 ⟨mem_support_iff.2 hj, mem_support_iff.2 h0⟩)
    set q := C (C c⁻¹) * p' with h_step_4024
    have hqc : ∀ j i, (q.coeff j).coeff i = c⁻¹ * (p'.coeff j).coeff i := fun j i => by
      rw [h_step_4024, coeff_C_mul, coeff_C_mul]
    have hqV : ∀ j i, (q.coeff j).coeff i ∈ V := fun j i => by
      rw [← V.valuation_le_one_iff, hqc, map_mul, map_inv₀]
      have aux_sym_6589 : V.valuation c ≠ 0 := by rwa [ne_eq, map_eq_zero]
      calc (V.valuation c)⁻¹ * V.valuation ((p'.coeff j).coeff i)
          ≤ (V.valuation c)⁻¹ * V.valuation c := by gcongr; exact hle j i
        _ = 1 := inv_mul_cancel₀ aux_sym_6589
    obtain ⟨Q, hQ⟩ : ∃ Q : V[X][Y], Q.map (mapRingHom f) = q := by
      refine (mem_lifts (f := mapRingHom f) q).1 ((lifts_iff_coeff_lifts q).2 fun j => ?_)
      obtain ⟨P, hP⟩ := (mem_lifts (f := f) (q.coeff j)).1
        ((lifts_iff_coeff_lifts (q.coeff j)).2 fun i => ⟨⟨_, hqV j i⟩, rfl⟩)
      exact ⟨P, hP⟩
    have h_step_8187 : (Q.coeff j₀).coeff i₀ = 1 := by
      have h1 := congrArg (fun P : k[X][Y] => (P.coeff j₀).coeff i₀) hQ
      simp only [coeff_map, coe_mapRingHom] at h1
      rw [hqc, inv_mul_cancel₀ hc] at h1
      exact Subtype.ext h1
    refine ⟨c, Q, ?_, ?_⟩
    · intro h0
      rw [h_step_19907] at h0
      have hz := hb.eq_zero_of_poly_lem_7 ?_ h0
      · have h2 := congrArg (fun P : aux_sym_1352[X][Y] => (P.coeff j₀).coeff i₀) hz
        simp only [coeff_map, coe_mapRingHom, h_step_8187, map_one, coeff_zero] at h2
        exact one_ne_zero h2
      · rw [h_step_33452]
        calc (Q.map (mapRingHom r)).degree ≤ Q.degree := degree_map_le
          _ = q.degree := by rw [← hQ, degree_map_eq_of_injective hinj]
          _ = p'.degree := by rw [h_step_4024, degree_C_mul (C_ne_zero.2 (inv_ne_zero hc))]
          _ < G.natDegree := h_step_25700
    · rw [aux_sym_398, hQ, h_step_4024, map_mul, ← hp', aevalAeval_C, aeval_C, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
  have hL : ∀ g : L, g ≠ 0 → ∃ (c : k) (a b : A), ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ g = algebraMap k L c * a / b := by
    intro g hg
    obtain ⟨p, q, hq, rfl⟩ := poly_ne_zero_lem_33 h.aux_sym_5582 g
    have hp : aevalAeval x y p ≠ 0 := fun h0 => hg (by rw [h0, zero_div])
    obtain ⟨c₁, u₁, hu₁, e₁⟩ := aux_sym_3318 p hp
    obtain ⟨c₂, aux_sym_2424, hu₂, e₂⟩ := aux_sym_3318 q hq
    rw [e₂] at hq
    obtain ⟨hc₂, hv₂⟩ := mul_ne_zero_iff.1 hq
    refine ⟨c₁ / c₂, ev.rangeRestrict u₁, ev.rangeRestrict aux_sym_2424, by rwa [hρ], by rwa [hρ], ?_⟩
    rw [e₁, e₂, map_div₀]
    simp only [RingHom.coe_rangeRestrict]
    field_simp
  obtain ⟨R, h_step_23143, h_step_44942, hRA⟩ := eq_of_ring_hom_alg_hom_lem_11 V r hr hr₀ A ρ h_step_17920 h_step_42259 hL h_step_47151
  have hres : ∀ u, ev u ∈ R.W ∧ R.aux_sym_269 (ev u) = aux_sym_1359 u := fun u => by
    have := hRA (ev.rangeRestrict u)
    rwa [hρ] at this
  have hx : ev (C X) = x := by rw [aux_sym_398]; simp
  have hy : ev Y = y := by rw [aux_sym_398]; simp
  have hxb : aux_sym_1359 (C X) = aux_sym_7898 := by rw [h_step_19907]; simp
  have hyb : aux_sym_1359 Y = yb := by rw [h_step_19907]; simp
  obtain ⟨hxW, hxr⟩ := hres (C X)
  obtain ⟨h_step_4077, hyr⟩ := hres Y
  rw [hx] at hxW hxr
  rw [hxb] at hxr
  rw [hy] at h_step_4077 hyr
  rw [hyb] at hyr
  refine ⟨R, h_step_23143, h_step_44942, h_step_4077, hxr, hyr, hxW, hxr ▸ hb.transcendental, ?_⟩
  rw [hxr, ← hb.natDegree_eq, ← h.natDegree_eq, h_step_33452, h_step_39180]

end aux_sym_5167.aux_sym_3096
