module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq13
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly22
public import Proofs.NumberField.NumberFieldPlaceFinrankIff4

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs3311

private theorem alg_hom_coeff_mem_of_poly_lem_2 {g d : ℕ} {X : aux_sym_2482 g d} {l : HeightOneSpectrum (𝓞 X.F)}
    (r : AuxNs4701 X.K X.aux_sym_354 X.L l) {p : X.F[X]} {q : r.reduction.algHomComapDef_15[X]}
    (hpq : q.map (algebraMap _ X.aux_sym_354) = p.map (algebraMap X.F X.aux_sym_354)) (i : ℕ) :
    algebraMap X.F X.L (p.coeff i) ∈ r.reduction.W := by
  have h := congrArg (fun t => t.coeff i) hpq
  simp only [coeff_map] at h
  rw [IsScalarTower.algebraMap_apply X.F X.aux_sym_354 X.L, ← h]
  exact ValuationSubring.mem_comap.1 (q.coeff i).2

private theorem alg_hom_aeval_mem_of_poly_lem_2 {g d : ℕ} {X : aux_sym_2482 g d} {W : ValuationSubring X.L} {x : X.K}
    (hx : algebraMap X.K X.L x ∈ W) {p : X.F[X]} (hp : ∀ i, algebraMap X.F X.L (p.coeff i) ∈ W) :
    algebraMap X.K X.L (aeval x p) ∈ W := by
  rw [aeval_eq_sum_range, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  exact mul_mem (hp i) (pow_mem hx _)

private theorem aux_mem_lem_813 {L : Type} [Field L] (W : ValuationSubring L) {a b : L} (ha : a ∈ W)
    (hb : W.valuation b = 1) : a / b ∈ W := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  rw [map_div₀, hb, div_one]
  exact ha

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} {C : AuxNs3311 la X e}
  {f : auxDef_13761 s.σ.g → X.K} {b : AuxNs1848 s X.F} {P : AuxNs484 X.F} {J : ℝ} (he : X.AuxNs63 J e)
  {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
include he

theorem AuxNs1638.aux_lem_507 {N : X.F[X][Y]} {u : X.K} (h : C.AuxNs1638 (C.pair l).1 N u)
    (hu : algebraMap X.K X.L u ∈ (X.place l hl).reduction.W) : ∀ z ∈ polyCoeffDef_23 N, FinitePlace.mk l z ≤ 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [aux_sym_6478]
  by_cases hN : N = 0
  · simp [hN]
  have hg := C.aux_sym_2840 he hl
  have aux_sym_8921 : N.natDegree < (C.aux_sym_288 (.inl (C.pair l).1)).aux_sym_327 := by
    rw [C.aux_eq_lem_11154, AuxNs1294.auxDef_922, Sum.elim_inl, mul_one]
    exact (natDegree_lt_iff_degree_lt hN).2 h.degree_lt
  have hmem : aevalAeval (C.aux_sym_288 (.inl (C.pair l).1)).T (C.aux_sym_2797 (C.pair l).1) N ∈
      (X.place l hl).reduction.W.comap (algebraMap X.K X.L) := by
    change algebraMap X.K X.L (aevalAeval (C.aux_sym_10431 (C.pair l).1) (C.aux_sym_2797 (C.pair l).1) N) ∈
      (X.place l hl).reduction.W
    rw [h.eq]
    exact hu
  exact hg.poly_fld_3 N aux_sym_8921 hmem j i

theorem AuxNs3973.aux_lem_507 (h : C.AuxNs3973 (C.pair l).1 (C.pair l).2 P) (hb : C.AuxNs1843 f b)
    (hf : ∀ i, f i ∈ X.aux_decl_422 l hl i.1.1) (hU : FinitePlace.mk l b.U ≤ 1) :
    ∀ z ∈ P.aux_sym_69 b (C.pair l).1 s.auxDef_6500, FinitePlace.mk l z ≤ 1 := by
  obtain ⟨e', G, G', aux_sym_7719, hG, -, -⟩ := C.aux_sym_3124 l hl
  have hr := C.aux_sym_5199 he hl (C.pair l).1 aux_sym_7719 hG
  have hp := C.aux_lem_14495 he hl
  obtain ⟨m, n, hm, hmn, hmm, hnn⟩ := hp.coprime
  have key : ∀ z : X.F, algebraMap X.F X.L z ∈ (X.place l hl).reduction.W → FinitePlace.mk l z ≤ 1 :=
    fun z hz => (aux_sym_6478 l z).2 (((X.place l hl).liesOver z).1 hz)
  have h_step_38940 : algebraMap X.K X.L (C.aux_sym_382 (C.pair l).1) ∈ (X.place l hl).reduction.W :=
    (ValuationSubring.valuation_le_one_iff _ _).1 hr.alg_hom_fld_5.le
  have hX : algebraMap X.K X.L (C.aux_sym_10431 (C.pair l).1) ∈ (X.place l hl).reduction.W := hr.isPrimitive.mem
  have h_step_38641 : (n ^ s.auxDef_6500).map (algebraMap _ X.aux_sym_354) = P.n.map (algebraMap X.F X.aux_sym_354) := by
    rw [h.n_eq, Polynomial.map_pow, Polynomial.map_pow, hnn]
  have h_step_22429 : (m ^ s.auxDef_6500).map (algebraMap _ X.aux_sym_354) =
      (P.polyCoeffDef_32 ^ s.auxDef_6500).map (algebraMap X.F X.aux_sym_354) := by
    rw [h.aux_eq_lem_11981, Polynomial.map_pow, Polynomial.map_pow, hmm]
  have hn := alg_hom_coeff_mem_of_poly_lem_2 (X.place l hl) h_step_38641
  have hpn := alg_hom_coeff_mem_of_poly_lem_2 (X.place l hl) h_step_22429
  have h_step_28292 (j : Fin 3) : algebraMap X.K X.L (C.auxDef_13943 (C.pair l).1 (C.pair l).2 j * C.aux_sym_382 (C.pair l).1) ∈
      (X.place l hl).reduction.W := by
    rw [map_mul]
    exact mul_mem (hp.aux_sym_2929 j) h_step_38940
  intro z hz
  simp only [AuxNs484.aux_sym_69, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with rfl | ((((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz) | ⟨i, hz⟩)
  · exact hU
  · obtain ⟨⟨i, j⟩, rfl⟩ := hz
    rw [hb.aux_sym_4716]
    exact key _ (hr.coeff_mem j i)
  · exact h.num.aux_lem_507 he hl (h_step_28292 1) z hz
  · exact h.den.aux_lem_507 he hl (h_step_28292 0) z hz
  · refine h.polar.aux_lem_507 he hl ?_ z hz
    rw [map_div₀]
    refine aux_mem_lem_813 _ (alg_hom_aeval_mem_of_poly_lem_2 hX hn) ?_
    rw [map_pow, map_pow, hr.alg_hom_fld_5, one_pow]
  · refine h.wronskian.aux_lem_507 he hl ?_ z hz
    rw [map_div₀]
    refine aux_mem_lem_813 _ ?_ ?_
    · rw [map_mul, map_mul]
      exact mul_mem (alg_hom_aeval_mem_of_poly_lem_2 hX hn) (alg_hom_aeval_mem_of_poly_lem_2 hX hpn)
    · rw [aux_lem_9739 C _ _ h.num h.den]
      simp only [map_mul, map_pow]
      rw [hr.alg_hom_fld_5, hp.alg_hom_fld_24, hp.exp_eq_lem_86]
      simp
  · obtain ⟨i, rfl⟩ := hz
    exact key _ (hn i)
  · obtain ⟨i, rfl⟩ := hz
    have hd : (m ^ s.auxDef_6500).map (algebraMap _ X.aux_sym_354) ∣
        1 - P.a.map (algebraMap X.F X.aux_sym_354) * (n ^ s.auxDef_6500).map (algebraMap _ X.aux_sym_354) := by
      rw [h_step_22429, h_step_38641]
      simpa [Polynomial.map_sub, Polynomial.map_mul] using Polynomial.map_dvd (algebraMap X.F X.aux_sym_354) h.aux_sym_1393
    have aux_sym_8921 : (P.a.map (algebraMap X.F X.aux_sym_354)).degree < ((m ^ s.auxDef_6500).map (algebraMap _ X.aux_sym_354)).degree := by
      rw [h_step_22429, degree_map, degree_map]
      exact h.degree_lt
    obtain ⟨c, hc⟩ := coeff_mem_of_poly_ring_hom_lem (algebraMap _ X.aux_sym_354) (hm.pow _) hmn.pow aux_sym_8921 hd i
    rw [coeff_map] at hc
    apply key
    rw [IsScalarTower.algebraMap_apply X.F X.aux_sym_354 X.L, ← hc]
    exact ValuationSubring.mem_comap.1 c.2
  · obtain ⟨i, rfl⟩ := hz
    exact key _ (hpn i)
  · obtain ⟨⟨j, k⟩, rfl⟩ := hz
    rw [hb.aux_sym_4716]
    have h_step_23599 := C.of_poly_lem_186 (C.pair l).1 (b.aux_sym_1845 (C.pair l).1 (s.basis i))
    refine key _ ((hr.aux_sym_3871.alg_hom_coeff_iff_of_poly_lem_3 X.transcendental (X.place l hl).isPrimitive
      hr.isPrimitive (y := C.aux_sym_382 (C.pair l).1 ^ (i.1.1 * s.σ.auxDef_1669)) ?_ (hf i).1 h_step_23599.degree_lt ?_).1 (hf i) k j)
    · rw [map_pow, map_pow, hr.alg_hom_fld_5, one_pow]
    · rw [h_step_23599.eq, hb.aux_sym_1845]

end AuxNs3311

end aux_sym_5167.aux_sym_3096
