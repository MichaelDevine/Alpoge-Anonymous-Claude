import Proofs.ArtinGalois.ArtinGaloisNs2942ArtinGaloisEq
import Mathlib.RingTheory.Polynomial.IsIntegral

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs2942
open ArtinGaloisNs1868.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]

omit [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] in
theorem artin_galois_mem_lem_1308 : (⊤ : ValuationSubring K).toSubring = ⊤ := by
  ext x
  simp

theorem artin_galois_prop_of_mvpoly_poly_lem_4 (h : CoreArithmeticStruct40) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {y : L} (hy : y ∈ tendsto_eq_lem_112 W.toSubring f) :
    ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) ∈ gen W.toSubring {f} := by
  have hc := h.closure K L W hW f hf
  obtain ⟨p, hp, hpW⟩ := hc.2.2.2.2.2.1 y hy
  have hp' : ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) = aeval f p := hp
  rw [hp']
  exact artin_galois_mem_of_mvpoly_poly_lem_112 (Set.mem_singleton f) hpW

theorem artin_galois_mem_lem_974 (h : CoreArithmeticStruct40) {f : L} (hf : Transcendental K f) {y : L}
    (hy : y ∈ tendsto_eq_lem_112 (⊤ : Subring K) f) :
    ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) ∈ gen (⊤ : Subring K) {f} := by
  rw [← artin_galois_mem_lem_1308] at hy ⊢
  exact artin_galois_prop_of_mvpoly_poly_lem_4 h ⊤ (fun _ => trivial) hf hy

theorem coeff_mem_lem_204 (h : CoreArithmeticStruct40) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) (c : K⟮f⟯) (hc : (c : L) ∈ tendsto_eq_lem_112 W.toSubring f) :
    ∃ p : K[X], (∀ j, p.coeff j ∈ W) ∧ aeval f p = (c : L) := by
  have := artin_galois_eq_lem_5360 hf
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
theorem coeff_mem_lem_118 (R : Subring K) {f : L} (hf : Transcendental K f) {z : L} (hz : z ∈ tendsto_eq_lem_112 R f) (i : ℕ) :
    (((minpoly K⟮f⟯ z).coeff i : K⟮f⟯) : L) ∈ tendsto_eq_lem_112 R f := by
  have := artin_galois_eq_lem_5360 hf
  obtain ⟨p, hp, hpz⟩ := core_arithmetic_iff_lem_894.1 hz
  have hle : gen R {f} ≤ K⟮f⟯.toSubring :=
    ideal_eventually_lem.2 ⟨fun a _ => K⟮f⟯.algebraMap_mem a, fun x hx => by
      rw [Set.mem_singleton_iff.1 hx]; exact mem_adjoin_simple_self K f⟩
  let ι : gen R {f} →+* K⟮f⟯ := (gen R {f}).subtype.codRestrict K⟮f⟯ fun x => hle x.2
  have hι : (algebraMap K⟮f⟯ L).comp ι = algebraMap (gen R {f}) L := RingHom.ext fun _ => rfl
  have h1 : minpoly K⟮f⟯ z ∣ p.map ι := minpoly.dvd _ _ (by rw [aeval_def, eval₂_map, hι]; exact hpz)
  have h2 := Polynomial.map_dvd (algebraMap K⟮f⟯ L) h1
  rw [Polynomial.map_map, hι] at h2
  have h3 := isIntegral_coeff_of_dvd p _ hp
    ((minpoly.monic (Algebra.IsIntegral.isIntegral z)).map (algebraMap K⟮f⟯ L)) h2 i
  rw [coeff_map] at h3
  exact core_arithmetic_iff_lem_894.2 h3

theorem coeff_mem_lem_232 (h : CoreArithmeticStruct40) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {z : L} (hz : z ∈ tendsto_eq_lem_112 W.toSubring f) :
    ∃ G : K[X][Y], G.Monic ∧ (∀ i j, (G.coeff i).coeff j ∈ W) ∧
      G.map (aeval f).toRingHom = (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) := by
  have := artin_galois_eq_lem_5360 hf
  have key := fun i => coeff_mem_lem_204 h W hW hf _ (coeff_mem_lem_118 W.toSubring hf hz i)
  have hm := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K⟮f⟯) z)).map (algebraMap K⟮f⟯ L)
  have hl : (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) ∈ lifts (aeval f : K[X] →ₐ[K] L).toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨p, -, hp⟩ := key i
    exact ⟨p, by rw [coeff_map]; exact hp⟩
  obtain ⟨G, hG, -, h_measurable_hyp_90⟩ := lifts_and_degree_eq_and_monic hl hm
  refine ⟨G, h_measurable_hyp_90, fun i j => ?_, hG⟩
  obtain ⟨p, hpW, hp⟩ := key i
  have e : aeval f (G.coeff i) = aeval f p := by
    have := congrArg (fun g => Polynomial.coeff g i) hG
    simp only [coeff_map] at this
    rw [hp]
    exact this
  rw [transcendental_iff_injective.1 hf e]
  exact hpW j

theorem absDef_24 (h : CoreArithmeticStruct40) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} {m : ℕ}
    {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f Q) (hν : ν.ConvexMeasureAlgebraNs) (j : Fin m) :
    (Q j).1 f ≤ 1 ∧ (Q j).ev f ∈ W := by
  have hB := h.basic K L W hW
  obtain ⟨a, ha, ho⟩ := hν.1 (ν.core_arithmetic_eq_lem_14220 j) (.inr ⟨j, rfl⟩)
  have h_step_hyp_27878 : a ∈ W := (W.valuation_le_one_iff a).1 ha.le
  obtain ⟨hab, hb⟩ := hB.2.2.2.1 (ν.core_arithmetic_eq_lem_14220 j)
  obtain ⟨h_le_hyp_7376, hQ⟩ := hB.2.2.2.2 (Q j)
  have h_cont_hyp_40 : f ∈ (ν.core_arithmetic_eq_lem_14220 j).1.V := (ν.prop_fld_576 j).1
  have h1 : f - algebraMap K L a ∈ (ν.core_arithmetic_eq_lem_14220 j).ring :=
    (hb _).2.1.2 ⟨sub_mem h_cont_hyp_40 (((ν.core_arithmetic_eq_lem_14220 j).1.above a).2 h_step_hyp_27878), (CoreArithmeticNs226.val_eq_zero_lem_16 _ _).1 (by rw [ho]; norm_num)⟩
  have h2 : f ∈ (ν.core_arithmetic_eq_lem_14220 j).ring := by simpa using add_mem h1 ((hab a).2 h_step_hyp_27878)
  have hfc : f ∈ tendsto_eq_lem_112 W.toSubring f :=
    core_arithmetic_iff_lem_894.2 (isIntegral_algebraMap (x := (⟨f, witt_subspace_mem_lem_370 (Set.mem_singleton f)⟩ : gen W.toSubring {f})))
  have h3 : f ∈ (ν.core_arithmetic_eq_lem_14220 j).core_arithmetic_eq_lem_236 f :=
    Subring.subset_closure ⟨f, by simp, h2, 1, one_mem _, map_one _, by rwa [one_mul]⟩
  rw [ν.centre j] at h3
  exact (hQ f).2.1.1 ((h.val_fld_5898 K L W hW f ν.tr _ h_le_hyp_7376).2.2.1 h3)

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs2942
