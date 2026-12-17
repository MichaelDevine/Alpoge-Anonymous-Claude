import Proofs.IntermediateField.IntermediateFieldPolyTraceEq2
import Mathlib.RingTheory.Polynomial.IsIntegral

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs6452
open aux_sym_6463.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L]

omit [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] in
theorem aux_eq_lem_15372 : (⊤ : ValuationSubring K).toSubring = ⊤ := by
  ext x
  simp

theorem aux_mem_lem_21 (h : AuxStruct49) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {y : L} (hy : y ∈ aux_sym_2147 W.toSubring f) :
    ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) ∈ gen W.toSubring {f} := by
  have hc := h.closure K L W hW f hf
  obtain ⟨p, hp, hpW⟩ := hc.2.2.2.2.2.1 y hy
  have hp' : ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) = aeval f p := hp
  rw [hp']
  exact aeval_mem_lem_26 (Set.mem_singleton f) hpW

theorem trace_subring_mem_lem (h : AuxStruct49) {f : L} (hf : Transcendental K f) {y : L}
    (hy : y ∈ aux_sym_2147 (⊤ : Subring K) f) :
    ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) ∈ gen (⊤ : Subring K) {f} := by
  rw [← aux_eq_lem_15372] at hy ⊢
  exact aux_mem_lem_21 h ⊤ (fun _ => trivial) hf hy

theorem poly_coeff_eq_lem_22 (h : AuxStruct49) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) (c : K⟮f⟯) (hc : (c : L) ∈ aux_sym_2147 W.toSubring f) :
    ∃ p : K[X], (∀ j, p.coeff j ∈ W) ∧ aeval f p = (c : L) := by
  have := aux_lem_17199 hf
  obtain ⟨p, hp, hpW⟩ := (h.closure K L W hW f hf).2.2.2.2.2.1 _ hc
  have hp' : ((Algebra.trace K⟮f⟯ L (algebraMap K⟮f⟯ L c) : K⟮f⟯) : L) = aeval f p := hp
  rw [Algebra.trace_algebraMap] at hp'
  have hn : (finrank K⟮f⟯ L : K) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have hi : (finrank K⟮f⟯ L : K)⁻¹ ∈ W := by simpa using hW ((finrank K⟮f⟯ L : ℚ)⁻¹)
  refine ⟨Polynomial.C (finrank K⟮f⟯ L : K)⁻¹ * p, fun j => ?_, ?_⟩
  · rw [coeff_C_mul]
    exact W.mul_mem _ _ hi (hpW j)
  · have e : ((finrank K⟮f⟯ L • c : K⟮f⟯) : L) = algebraMap K L (finrank K⟮f⟯ L : K) * (c : L) := by
      rw [map_natCast, ← nsmul_eq_mul]
      exact map_nsmul (algebraMap K⟮f⟯ L) _ c
    rw [map_mul, aeval_C, ← hp', e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

omit [IsAlgClosed K] [CharZero K] in
theorem coeff_mem_lem_35 (R : Subring K) {f : L} (hf : Transcendental K f) {z : L} (hz : z ∈ aux_sym_2147 R f) (i : ℕ) :
    (((minpoly K⟮f⟯ z).coeff i : K⟮f⟯) : L) ∈ aux_sym_2147 R f := by
  have := aux_lem_17199 hf
  obtain ⟨p, hp, hpz⟩ := iff_of_subring_lem_4.1 hz
  have hle : gen R {f} ≤ K⟮f⟯.toSubring :=
    aux_lem_7105.2 ⟨fun a _ => K⟮f⟯.algebraMap_mem a, fun x hx => by
      rw [Set.mem_singleton_iff.1 hx]; exact mem_adjoin_simple_self K f⟩
  let ι : gen R {f} →+* K⟮f⟯ := (gen R {f}).subtype.codRestrict K⟮f⟯ fun x => hle x.2
  have hι : (algebraMap K⟮f⟯ L).comp ι = algebraMap (gen R {f}) L := RingHom.ext fun _ => rfl
  have h1 : minpoly K⟮f⟯ z ∣ p.map ι := minpoly.dvd _ _ (by rw [aeval_def, eval₂_map, hι]; exact hpz)
  have h2 := Polynomial.map_dvd (algebraMap K⟮f⟯ L) h1
  rw [Polynomial.map_map, hι] at h2
  have h3 := isIntegral_coeff_of_dvd p _ hp
    ((minpoly.monic (Algebra.IsIntegral.isIntegral z)).map (algebraMap K⟮f⟯ L)) h2 i
  rw [coeff_map] at h3
  exact iff_of_subring_lem_4.2 h3

theorem poly_alg_hom_eq_lem_62 (h : AuxStruct49) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {z : L} (hz : z ∈ aux_sym_2147 W.toSubring f) :
    ∃ G : K[X][Y], G.Monic ∧ (∀ i j, (G.coeff i).coeff j ∈ W) ∧
      G.map (aeval f).toRingHom = (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) := by
  have := aux_lem_17199 hf
  have key := fun i => poly_coeff_eq_lem_22 h W hW hf _ (coeff_mem_lem_35 W.toSubring hf hz i)
  have hm := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K⟮f⟯) z)).map (algebraMap K⟮f⟯ L)
  have hl : (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) ∈ lifts (aeval f : K[X] →ₐ[K] L).toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨p, -, hp⟩ := key i
    exact ⟨p, by rw [coeff_map]; exact hp⟩
  obtain ⟨G, hG, -, h_step_40784⟩ := lifts_and_degree_eq_and_monic hl hm
  refine ⟨G, h_step_40784, fun i j => ?_, hG⟩
  obtain ⟨p, hpW, hp⟩ := key i
  have e : aeval f (G.coeff i) = aeval f p := by
    have := congrArg (fun g => Polynomial.coeff g i) hG
    simp only [coeff_map] at this
    rw [hp]
    exact this
  rw [transcendental_iff_injective.1 hf e]
  exact hpW j

theorem aux_decl_288 (h : AuxStruct49) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} {m : ℕ}
    {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q) (hν : ν.AuxNs627) (j : Fin m) :
    (Q j).1 f ≤ 1 ∧ (Q j).ev f ∈ W := by
  have hB := h.basic K L W hW
  obtain ⟨a, ha, ho⟩ := hν.1 (ν.aux_sym_6215 j) (.inr ⟨j, rfl⟩)
  have h_step_24638 : a ∈ W := (W.valuation_le_one_iff a).1 ha.le
  obtain ⟨hab, hb⟩ := hB.2.2.2.1 (ν.aux_sym_6215 j)
  obtain ⟨h_step_26397, hQ⟩ := hB.2.2.2.2 (Q j)
  have h_step_6581 : f ∈ (ν.aux_sym_6215 j).1.V := (ν.fld_797 j).1
  have h1 : f - algebraMap K L a ∈ (ν.aux_sym_6215 j).ring :=
    (hb _).2.1.2 ⟨sub_mem h_step_6581 (((ν.aux_sym_6215 j).1.above a).2 h_step_24638), (aux_sym_360.aux_lem_29087 _ _).1 (by rw [ho]; norm_num)⟩
  have h2 : f ∈ (ν.aux_sym_6215 j).ring := by simpa using add_mem h1 ((hab a).2 h_step_24638)
  have hfc : f ∈ aux_sym_2147 W.toSubring f :=
    iff_of_subring_lem_4.2 (isIntegral_algebraMap (x := (⟨f, aux_sym_6336 (Set.mem_singleton f)⟩ : gen W.toSubring {f})))
  have h3 : f ∈ (ν.aux_sym_6215 j).aux_decl_367 f :=
    Subring.subset_closure ⟨f, by simp, h2, 1, one_mem _, map_one _, by rwa [one_mul]⟩
  rw [ν.centre j] at h3
  exact (hQ f).2.1.1 ((h.fld_2605 K L W hW f ν.tr _ h_step_26397).2.2.1 h3)

end aux_sym_5167.AuxNs99.AuxNs6452
