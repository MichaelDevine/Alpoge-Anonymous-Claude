module
public import Proofs.ArtinGalois.CurveReductionConstructionArtinGalois106
public import Proofs.MatrixLinear.CurveReductionSubmoduleEq24
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart23

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]

theorem artin_galois_eq_lem_4296 {F E : Type} [Field F] [Field E] [Algebra F E] {x y z : E}
    (hz : z ∈ Algebra.adjoin F {x, y}) : ∃ p : F[X][Y], aevalAeval x y p = z := by
  have hle : Algebra.adjoin F {x, y} ≤ (aevalAeval x y : F[X][Y] →ₐ[F] E).range := by
    rw [Algebra.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨C X, aevalAeval_X x y⟩, ⟨Y, aevalAeval_Y x y⟩⟩
  exact hle hz

theorem artin_galois_ne_zero_lem_740 {F E : Type} [Field F] [Field E] [Algebra F E] {x y : E}
    (htop : adjoin F {x, y} = ⊤) (g : E) :
    ∃ p q : F[X][Y], aevalAeval x y q ≠ 0 ∧ g = aevalAeval x y p / aevalAeval x y q := by
  have hg : g ∈ adjoin F {x, y} := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 hg
  obtain ⟨p, rfl⟩ := artin_galois_eq_lem_4296 ha
  obtain ⟨q, rfl⟩ := artin_galois_eq_lem_4296 hb
  by_cases hq : aevalAeval x y q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨p, q, hq, rfl⟩

theorem artin_galois_mem_of_surj_val_lem (V : ValuationSubring k) (r : V →+* coreArithmeticDef_352) (hr : Function.Surjective r)
    (hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1) {G : V[X][Y]} {x y : L} {coreArithmeticDef_2134 yb : MatrixLinearNs380}
    (h : ArtinGaloisNs1122 x y (G.map (mapRingHom (algebraMap V k))))
    (hb : ArtinGaloisNs1122 coreArithmeticDef_2134 yb (G.map (mapRingHom r))) :
    ∃ R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380, R.matrixLinearDef_1540 = V ∧ (∀ a : V, R.submoduleDef_212 a = r a) ∧ y ∈ R.W ∧
      R.combinatoricsGraphDef_30 x = coreArithmeticDef_2134 ∧ R.combinatoricsGraphDef_30 y = yb ∧ R.ArtinGaloisNs1984 x := by
  set f : V →+* k := algebraMap V k with hf
  have hinj : Function.Injective (mapRingHom f) :=
    map_injective f (show Function.Injective (fun a : V => (a : k)) from Subtype.val_injective)
  have h_measurable_hyp_90 : G.Monic := monic_of_injective hinj h.monic
  have h_coeff_tot_deg_le_hyp_2 : (G.map (mapRingHom f)).natDegree = G.natDegree := h_measurable_hyp_90.natDegree_map _
  have h_nat_deg_hyp_40 : (G.map (mapRingHom r)).natDegree = G.natDegree := h_measurable_hyp_90.natDegree_map _
  let ev : V[X][Y] →+* L :=
    (aevalAeval x y : k[X][Y] →ₐ[k] L).toRingHom.comp (mapRingHom (mapRingHom f))
  let polynomial_rings_eq_of_mvpoly_poly_lem_130 : V[X][Y] →+* MatrixLinearNs380 :=
    (aevalAeval coreArithmeticDef_2134 yb : coreArithmeticDef_352[X][Y] →ₐ[coreArithmeticDef_352] MatrixLinearNs380).toRingHom.comp (mapRingHom (mapRingHom r))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ u, ev u = aevalAeval x y (u.map (mapRingHom f)) := fun _ => rfl
  have h_step_hyp_22520 : ∀ u, polynomial_rings_eq_of_mvpoly_poly_lem_130 u = aevalAeval coreArithmeticDef_2134 yb (u.map (mapRingHom r)) := fun _ => rfl
  have det_exists_lem_30 : ∀ u, ev u = 0 → polynomial_rings_eq_of_mvpoly_poly_lem_130 u = 0 := by
    intro u hu
    have log_height_le_lem_26 := modByMonic_add_div u G
    have absDef_164 : (u %ₘ G).map (mapRingHom f) = 0 := by
      apply h.artin_galois_eq_zero_of_deg_nat_deg_lem_2
      · rw [degree_map_eq_of_injective hinj, h_coeff_tot_deg_le_hyp_2]
        exact (degree_modByMonic_lt _ h_measurable_hyp_90).trans_eq (degree_eq_natDegree h_measurable_hyp_90.ne_zero)
      · have h1 := congrArg ev log_height_le_lem_26
        rw [map_add, map_mul, hu, matrix_linear_eq_of_mvpoly_poly_lem_12 G, h.aeval_eq_zero, zero_mul, add_zero] at h1
        rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]
        exact h1
    rw [Polynomial.map_eq_zero_iff hinj] at absDef_164
    rw [← log_height_le_lem_26, absDef_164, zero_add, map_mul, h_step_hyp_22520 G, hb.aeval_eq_zero, zero_mul]
  let A : Subring L := ev.range
  have hsurj : Function.Surjective ev.rangeRestrict := RingHom.rangeRestrict_surjective ev
  have h_step_hyp_48420 : RingHom.ker ev.rangeRestrict ≤ RingHom.ker polynomial_rings_eq_of_mvpoly_poly_lem_130 := fun u hu => by
    rw [RingHom.mem_ker] at hu ⊢
    exact det_exists_lem_30 u (congrArg Subtype.val hu)
  let ρ : A →+* MatrixLinearNs380 := ev.rangeRestrict.liftOfSurjective hsurj ⟨polynomial_rings_eq_of_mvpoly_poly_lem_130, h_step_hyp_48420⟩
  have hρ : ∀ u, ρ (ev.rangeRestrict u) = polynomial_rings_eq_of_mvpoly_poly_lem_130 u := fun u =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have h_eq_hyp_8762 : ∀ a : V, ev (C (C a)) = algebraMap k L a := fun a => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; simp [hf]
  have h_step_hyp_11196 : ∀ a : V, polynomial_rings_eq_of_mvpoly_poly_lem_130 (C (C a)) = algebraMap coreArithmeticDef_352 MatrixLinearNs380 (r a) := fun a => by
    rw [h_step_hyp_22520]; simp
  have h_le_hyp_4984 : ∀ a : V, algebraMap k L a ∈ A := fun a => ⟨C (C a), h_eq_hyp_8762 a⟩
  have h_step_hyp_47754 : ∀ a : V, ρ ⟨algebraMap k L a, h_le_hyp_4984 a⟩ = algebraMap coreArithmeticDef_352 MatrixLinearNs380 (r a) := fun a => by
    rw [← h_step_hyp_11196, ← hρ]
    congr 1
    exact Subtype.ext (h_eq_hyp_8762 a).symm
  have h_ne_zero_hyp_1758 : ∀ g : MatrixLinearNs380, ∃ a b : A, ρ b ≠ 0 ∧ g = ρ a / ρ b := by
    intro g
    obtain ⟨p, q, hq, rfl⟩ := artin_galois_ne_zero_lem_740 hb.artin_galois_eq_lem_5068 g
    have hs := map_surjective (mapRingHom r) (map_surjective r hr)
    obtain ⟨P, rfl⟩ := hs p
    obtain ⟨Q, rfl⟩ := hs q
    refine ⟨ev.rangeRestrict P, ev.rangeRestrict Q, ?_, ?_⟩
    · rw [hρ, h_step_hyp_22520]; exact hq
    · rw [hρ, hρ, h_step_hyp_22520, h_step_hyp_22520]
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ p : k[X][Y], aevalAeval x y p ≠ 0 →
      ∃ (c : k) (u : V[X][Y]), polynomial_rings_eq_of_mvpoly_poly_lem_130 u ≠ 0 ∧ aevalAeval x y p = algebraMap k L c * ev u := by
    intro p hp
    set IsPolynomialRingsEqPred380 := G.map (mapRingHom f) with h_le_hyp_10348
    set p' := p %ₘ IsPolynomialRingsEqPred380 with h_step_hyp_38516
    have hp' : aevalAeval x y p' = aevalAeval x y p := by
      have h1 := congrArg (aevalAeval x y : k[X][Y] →ₐ[k] L) (modByMonic_add_div p IsPolynomialRingsEqPred380)
      rw [map_add, map_mul, h.aeval_eq_zero, zero_mul, add_zero] at h1
      exact h1
    have h_deriv_ne_zero_hyp_8 : p' ≠ 0 := fun h0 => hp (by rw [← hp', h0, map_zero])
    have h_step_hyp_29074 : p'.degree < G.natDegree := by
      rw [← h_coeff_tot_deg_le_hyp_2]
      exact (degree_modByMonic_lt _ h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
    let s : Finset (Σ _ : ℕ, ℕ) := p'.support.sigma fun j => (p'.coeff j).support
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ : ∃ j, p'.coeff j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h_deriv_ne_zero_hyp_8 (Polynomial.ext hc)
      obtain ⟨i, hi⟩ : ∃ i, (p'.coeff j).coeff i ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hj (Polynomial.ext hc)
      exact ⟨⟨j, i⟩, Finset.mem_sigma.2 ⟨mem_support_iff.2 hj, mem_support_iff.2 hi⟩⟩
    obtain ⟨⟨j₀, i₀⟩, hmem, hmax⟩ :=
      s.exists_max_image (fun matrix_eq_lem_2552 => V.valuation ((p'.coeff matrix_eq_lem_2552.1).coeff matrix_eq_lem_2552.2)) hs
    set c := (p'.coeff j₀).coeff i₀ with h_step_hyp_53444
    have hc : c ≠ 0 := mem_support_iff.1 (Finset.mem_sigma.1 hmem).2
    have hle : ∀ j i, V.valuation ((p'.coeff j).coeff i) ≤ V.valuation c := by
      intro j i
      by_cases h0 : (p'.coeff j).coeff i = 0
      · rw [h0, map_zero]; exact zero_le
      · have hj : p'.coeff j ≠ 0 := fun h1 => h0 (by rw [h1, coeff_zero])
        exact hmax ⟨j, i⟩ (Finset.mem_sigma.2 ⟨mem_support_iff.2 hj, mem_support_iff.2 h0⟩)
    set q := C (C c⁻¹) * p' with h_step_hyp_4582
    have hqc : ∀ j i, (q.coeff j).coeff i = c⁻¹ * (p'.coeff j).coeff i := fun j i => by
      rw [h_step_hyp_4582, coeff_C_mul, coeff_C_mul]
    have hqV : ∀ j i, (q.coeff j).coeff i ∈ V := fun j i => by
      rw [← V.valuation_le_one_iff, hqc, map_mul, map_inv₀]
      have core_arithmetic_eq_lem_15176 : V.valuation c ≠ 0 := by rwa [ne_eq, map_eq_zero]
      calc (V.valuation c)⁻¹ * V.valuation ((p'.coeff j).coeff i)
          ≤ (V.valuation c)⁻¹ * V.valuation c := by gcongr; exact hle j i
        _ = 1 := inv_mul_cancel₀ core_arithmetic_eq_lem_15176
    obtain ⟨Q, hQ⟩ : ∃ Q : V[X][Y], Q.map (mapRingHom f) = q := by
      refine (mem_lifts (f := mapRingHom f) q).1 ((lifts_iff_coeff_lifts q).2 fun j => ?_)
      obtain ⟨P, hP⟩ := (mem_lifts (f := f) (q.coeff j)).1
        ((lifts_iff_coeff_lifts (q.coeff j)).2 fun i => ⟨⟨_, hqV j i⟩, rfl⟩)
      exact ⟨P, hP⟩
    have h_step_hyp_9322 : (Q.coeff j₀).coeff i₀ = 1 := by
      have h1 := congrArg (fun P : k[X][Y] => (P.coeff j₀).coeff i₀) hQ
      simp only [coeff_map, coe_mapRingHom] at h1
      rw [hqc, inv_mul_cancel₀ hc] at h1
      exact Subtype.ext h1
    refine ⟨c, Q, ?_, ?_⟩
    · intro h0
      rw [h_step_hyp_22520] at h0
      have hz := hb.artin_galois_eq_zero_of_deg_nat_deg_lem_2 ?_ h0
      · have h2 := congrArg (fun P : coreArithmeticDef_352[X][Y] => (P.coeff j₀).coeff i₀) hz
        simp only [coeff_map, coe_mapRingHom, h_step_hyp_9322, map_one, coeff_zero] at h2
        exact one_ne_zero h2
      · rw [h_nat_deg_hyp_40]
        calc (Q.map (mapRingHom r)).degree ≤ Q.degree := degree_map_le
          _ = q.degree := by rw [← hQ, degree_map_eq_of_injective hinj]
          _ = p'.degree := by rw [h_step_hyp_4582, degree_C_mul (C_ne_zero.2 (inv_ne_zero hc))]
          _ < G.natDegree := h_step_hyp_29074
    · rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hQ, h_step_hyp_4582, map_mul, ← hp', aevalAeval_C, aeval_C, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
  have hL : ∀ g : L, g ≠ 0 → ∃ (c : k) (a b : A), ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ g = algebraMap k L c * a / b := by
    intro g hg
    obtain ⟨p, q, hq, rfl⟩ := artin_galois_ne_zero_lem_740 h.artin_galois_eq_lem_5068 g
    have hp : aevalAeval x y p ≠ 0 := fun h0 => hg (by rw [h0, zero_div])
    obtain ⟨c₁, u₁, hu₁, e₁⟩ := nat_deg_eq_of_mvpoly_poly_lem_12 p hp
    obtain ⟨c₂, tensorLiouvilleDef_56, hu₂, e₂⟩ := nat_deg_eq_of_mvpoly_poly_lem_12 q hq
    rw [e₂] at hq
    obtain ⟨hc₂, hv₂⟩ := mul_ne_zero_iff.1 hq
    refine ⟨c₁ / c₂, ev.rangeRestrict u₁, ev.rangeRestrict tensorLiouvilleDef_56, by rwa [hρ], by rwa [hρ], ?_⟩
    rw [e₁, e₂, map_div₀]
    simp only [RingHom.coe_rangeRestrict]
    field_simp
  obtain ⟨R, h_subset_hyp_124, h_le_hyp_12520, hRA⟩ := artin_galois_prop_of_surj_val_lem V r hr hr₀ A ρ h_le_hyp_4984 h_step_hyp_47754 hL h_ne_zero_hyp_1758
  have hres : ∀ u, ev u ∈ R.W ∧ R.combinatoricsGraphDef_30 (ev u) = polynomial_rings_eq_of_mvpoly_poly_lem_130 u := fun u => by
    have := hRA (ev.rangeRestrict u)
    rwa [hρ] at this
  have hx : ev (C X) = x := by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; simp
  have hy : ev Y = y := by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; simp
  have hxb : polynomial_rings_eq_of_mvpoly_poly_lem_130 (C X) = coreArithmeticDef_2134 := by rw [h_step_hyp_22520]; simp
  have hyb : polynomial_rings_eq_of_mvpoly_poly_lem_130 Y = yb := by rw [h_step_hyp_22520]; simp
  obtain ⟨hxW, hxr⟩ := hres (C X)
  obtain ⟨h_step_hyp_4652, hyr⟩ := hres Y
  rw [hx] at hxW hxr
  rw [hxb] at hxr
  rw [hy] at h_step_hyp_4652 hyr
  rw [hyb] at hyr
  refine ⟨R, h_subset_hyp_124, h_le_hyp_12520, h_step_hyp_4652, hxr, hyr, hxW, hxr ▸ hb.transcendental, ?_⟩
  rw [hxr, ← hb.natDegree_eq, ← h.natDegree_eq, h_nat_deg_hyp_40, h_coeff_tot_deg_le_hyp_2]

end Arithmetic2.CurveReduction
