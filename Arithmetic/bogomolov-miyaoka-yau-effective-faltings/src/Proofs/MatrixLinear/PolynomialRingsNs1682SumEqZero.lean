import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace MatrixLinearNs1758

open Arithmetic2.V.SchemeSetting

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

theorem sum_eq_zero_of_submodule_card_lem (O : ValuationSubring K) {ι : Type*} [DecidableEq ι] (g : ι → M)
    (s : Finset ι) : ∃ S ⊆ s, LinearIndepOn K g (S : Set ι) ∧ ∃ o : ι → ι → K,
      (∀ k j, o k j ∈ O) ∧ ∀ k ∈ s, g k = ∑ j ∈ S, o k j • g j := by
  induction s using Finset.strongInduction with
  | H s ih =>
  by_cases hs : LinearIndepOn K g (s : Set ι)
  · refine ⟨s, subset_rfl, hs, fun k j => if j = k then 1 else 0, fun k j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact O.one_mem
      · exact O.zero_mem
    · intro k hk
      simp [ite_smul, Finset.sum_ite_eq', hk]
  · rw [linearIndepOn_finset_iff] at hs
    push Not at hs
    obtain ⟨a, ha, core_arithmetic_le_lem_4728, h_step_hyp_21274, hi1⟩ := hs
    obtain ⟨i0, h_step_hyp_23590, hmax⟩ := s.exists_max_image (fun i => O.valuation (a i)) ⟨core_arithmetic_le_lem_4728, h_step_hyp_21274⟩
    have ha0 : a i0 ≠ 0 := by
      intro h0
      have h1 := hmax core_arithmetic_le_lem_4728 h_step_hyp_21274
      rw [h0, map_zero] at h1
      exact hi1 ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
    have hpos : 0 < O.valuation (a i0) := (Valuation.pos_iff _).2 ha0
    have hq : ∀ i ∈ s, a i / a i0 ∈ O := by
      intro i hi
      rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos]
      exact hmax i hi
    have key : g i0 = ∑ i ∈ s.erase i0, (-(a i / a i0)) • g i := by
      have h2 := Finset.add_sum_erase s (fun i => a i • g i) h_step_hyp_23590
      rw [ha] at h2
      have h3 : g i0 = (a i0)⁻¹ • (a i0 • g i0) := by
        rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
      rw [h3, eq_neg_of_add_eq_zero_left h2, smul_neg, Finset.smul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, neg_smul, div_eq_mul_inv, mul_comm (a i)]
    obtain ⟨S, h_mem_hyp_4196, hS, o, ho, hrep⟩ := ih (s.erase i0) (Finset.erase_ssubset h_step_hyp_23590)
    refine ⟨S, h_mem_hyp_4196.trans (Finset.erase_subset _ _), hS,
      fun k j => if k = i0 then ∑ i ∈ s.erase i0, (-(a i / a i0)) * o i j else o k j,
      fun k j => ?_, fun k hk => ?_⟩
    · dsimp only
      split_ifs
      · exact sum_mem fun i hi =>
          mul_mem (neg_mem (hq i (Finset.mem_of_mem_erase hi))) (ho i j)
      · exact ho k j
    · by_cases core_arithmetic_exists_lem_758 : k = i0
      · subst core_arithmetic_exists_lem_758
        simp only [↓reduceIte]
        rw [key]
        calc ∑ i ∈ s.erase k, (-(a i / a k)) • g i
            = ∑ i ∈ s.erase k, ∑ j ∈ S, ((-(a i / a k)) * o i j) • g j := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hrep i hi, Finset.smul_sum]
              simp only [smul_smul]
          _ = ∑ j ∈ S, (∑ i ∈ s.erase k, (-(a i / a k)) * o i j) • g j := by
              rw [Finset.sum_comm]
              simp only [Finset.sum_smul]
      · simp only [core_arithmetic_exists_lem_758, ↓reduceIte]
        exact hrep k (Finset.mem_erase.2 ⟨core_arithmetic_exists_lem_758, hk⟩)

theorem eval (m : ℕ) (f : K) (ω : M) (t : ℕ) (c : Fin t → K) (g : Fin t → Fin (m + 1) → M)
    (h : f • (PiTensorProduct.tprod K fun _ : Fin (m + 1) => ω) =
      ∑ a, c a • PiTensorProduct.tprod K (g a)) (l : M →ₗ[K] K) :
    f * l ω ^ (m + 1) = ∑ a, c a * ∏ e, l (g a e) := by
  have := congrArg (PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra K (Fin (m + 1)) K).compLinearMap fun _ => l)) h
  simpa [map_sum, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Finset.prod_const] using this

theorem ideal_exists_of_prime_lem (O : ValuationSubring K) (m : ℕ) (f : K) (hf : f ≠ 0) (ω : M) (t : ℕ)
    (c : Fin t → K) (hc : ∀ a, c a ∈ O) (g : Fin t → Fin (m + 1) → M)
    (h : f • (PiTensorProduct.tprod K fun _ : Fin (m + 1) => ω) =
      ∑ a, c a • PiTensorProduct.tprod K (g a)) :
    ∃ (r : ℕ) (b : Fin r → Fin t × Fin (m + 1)) (d : Fin r → K),
      (∀ j, f * d j ^ (m + 1) ∈ O) ∧ ω = ∑ j, d j • g (b j).1 (b j).2 := by
  classical
  set G : Fin t × Fin (m + 1) → M := fun k => g k.1 k.2 with hG
  obtain ⟨S, -, hS, o, ho, hrep⟩ := sum_eq_zero_of_submodule_card_lem O G Finset.univ
  have h_eq_hyp_5202 : ∀ a e, g a e = ∑ j ∈ S, o (a, e) j • G j := fun a e =>
    hrep (a, e) (Finset.mem_univ _)
  have hli : LinearIndependent K (fun i : S => G i) := hS
  set P := Submodule.span K (Set.range fun i : S => G i) with hP
  have h_eq_hyp_2758 : ∀ j ∈ S, G j ∈ P := fun j hj => Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have h_mem_hyp_466 : ω ∈ P := by
    by_contra hω
    obtain ⟨μ, hμ, h_step_hyp_17872⟩ := LinearMap.exists_extend_of_notMem (0 : P →ₗ[K] K) hω 1
    have hμ0 : ∀ x ∈ P, μ x = 0 := fun x hx => by
      simpa using congrArg (fun φ : P →ₗ[K] K => φ ⟨x, hx⟩) hμ
    have hμg : ∀ a e, μ (g a e) = 0 := fun a e => by
      rw [h_eq_hyp_5202 a e, map_sum]
      exact Finset.sum_eq_zero fun j hj => by rw [map_smul, hμ0 _ (h_eq_hyp_2758 j hj), smul_zero]
    have := eval m f ω t c g h μ
    simp only [h_step_hyp_17872, hμg, one_pow, mul_one] at this
    rw [Finset.sum_eq_zero fun a _ => by
      rw [Finset.prod_eq_zero (Finset.mem_univ 0) rfl, mul_zero]] at this
    exact hf this
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h_mem_hyp_466
  have hbound : ∀ j : S, f * d j ^ (m + 1) ∈ O := by
    intro j
    let B := Module.Basis.span hli
    obtain ⟨l, hl⟩ := LinearMap.exists_extend (B.coord j)
    have h_eq_hyp_7112 : ∀ i : S, l (G i) = if i = j then 1 else 0 := fun i => by
      have h1 : l (G i) = B.coord j (B i) := by
        rw [Module.Basis.span_apply, ← hl]
        rfl
      rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    have h_step_hyp_37782 : l ω = d j := by
      rw [← hd, map_sum]
      simp only [map_smul, h_eq_hyp_7112, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hlg : ∀ a e, l (g a e) = o (a, e) j := fun a e => by
      rw [h_eq_hyp_5202 a e, map_sum]
      rw [← Finset.sum_coe_sort S]
      simp only [map_smul, h_eq_hyp_7112, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have := eval m f ω t c g h l
    rw [h_step_hyp_37782] at this
    rw [this]
    exact sum_mem fun a _ => mul_mem (hc a) (prod_mem fun e _ => by rw [hlg]; exact ho _ _)
  let E := S.equivFin
  refine ⟨S.card, fun j => (E.symm j).1, fun j => d (E.symm j), fun j => hbound _, ?_⟩
  rw [← hd]
  exact (E.symm.sum_comp fun i => d i • G i).symm

end MatrixLinearNs1758

theorem MatrixLinearNs1758 : ComplexAnalyticNs2 := by
  intro L K _ _ _ p m O ω f hf diff_on_diff_exists_lem_8
  classical
  obtain ⟨t, c, y, hc, heq⟩ := diff_on_diff_exists_lem_8
  set g : Fin t → Fin (m + 1) → ⋀[K]^p Ω[K⁄L] :=
    fun a e => (∏ i, y a e i)⁻¹ • Arithmetic2.V.SchemeSetting.wedgeD L p (y a e) with hg
  have h : f • (PiTensorProduct.tprod K fun _ : Fin (m + 1) => ω) =
      ∑ a, c a • PiTensorProduct.tprod K (g a) := by
    have h1 : poly_eq_lem_2 (m + 1) ω f = f • (PiTensorProduct.tprod K fun _ : Fin (m + 1) => ω) := rfl
    rw [← h1, heq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hg]
    simp only
    rw [MultilinearMap.map_smul_univ, smul_smul, div_eq_mul_inv, Finset.prod_inv_distrib]
  obtain ⟨r, b, d, hd, hω⟩ := MatrixLinearNs1758.ideal_exists_of_prime_lem O m f hf ω t c hc g h
  refine ⟨r, d, fun j => y (b j).1 (b j).2, hd, ?_⟩
  rw [hω]
  unfold sum_eq_lem_32
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hg]
  simp only
  rw [smul_smul, div_eq_mul_inv]

end Arithmetic2.PolynomialRingsNs1682
