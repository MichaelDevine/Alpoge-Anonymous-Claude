import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisNs926

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [AddCommGroup W] [Module K W]

theorem artin_galois_eq_zero_of_submodule_abs_lem {e : Basis σ K W} {T : Set σ} {z : W} (hz : z ∈ Submodule.span K (e '' T))
    {j : σ} (hj : j ∉ T) : e.repr z j = 0 := by
  by_contra h
  exact hj (e.mem_span_image.mp hz (Finsupp.mem_support_iff.mpr h))

theorem submodule_mem_lem_134 {e : Basis σ K W} {T : Set σ} {z : W} (h : ∀ j, j ∉ T → e.repr z j = 0) :
    z ∈ Submodule.span K (e '' T) :=
  e.mem_span_image.mpr fun j hj => by
    by_contra hT
    exact (Finsupp.mem_support_iff.mp hj) (h j hT)

variable [Fintype σ] [IsAlgClosed K]

theorem ideal_exists_of_prime_lem {o : artinGaloisDef_192 σ} {G : Finset W} {e : Basis σ K W} {M : σ → ArtinGaloisNs28 K}
    (hC : Chain2 L Ω o G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    ∃ w : σ → W, (∀ i, w i ∈ convex_measure_mem_lem_12 V 1 (G : Set W) ∧ (∀ j, ArtinGaloisNormNs2 o i j → e.repr (w i) j = 0) ∧
      V.valuation (e.repr (w i) i) = matrix_linear_le_lem_4 (M i) V) ∧ ∀ g ∈ convex_measure_mem_lem_12 V 1 (G : Set W), ∃ c : σ → K,
        (∀ i, c i ∈ V) ∧ g = ∑ i, c i • w i := by
  choose u hu0 hu using fun i => val_ne_zero_lem_98 (M i) V
  choose z hz h_step_hyp_24340 using fun i => ((hC i).2 V hV (u i)).mpr (hu i).le
  have hzr : ∀ i j, ¬ArtinGaloisNormNs2 o j i → e.repr (z i) j = 0 := fun i j hj => artin_galois_eq_zero_of_submodule_abs_lem (hz i) hj
  have hwi : ∀ i, e.repr (u i • e i + z i) i = u i := fun i => by
    simp [hzr i i (ArtinGaloisNormNs2.artin_galois_eq_lem_70 o i)]
  have h_eq_hyp_1886 : ∀ i j, ArtinGaloisNormNs2 o i j → e.repr (u i • e i + z i) j = 0 := fun i j hij => by
    have coeff_ne_zero_of_val_lem : i ≠ j := fun h => ArtinGaloisNormNs2.artin_galois_eq_lem_70 o i (h ▸ hij)
    simp [coeff_ne_zero_of_val_lem, hzr i j fun h => ArtinGaloisNormNs2.artin_galois_eq_lem_70 o i (ArtinGaloisNormNs2.trans hij h)]
  refine ⟨fun i => u i • e i + z i, fun i => ⟨h_step_hyp_24340 i, h_eq_hyp_1886 i, by rw [hwi, hu]⟩, ?_⟩
  let _ : LinearOrder σ := LinearOrder.lift' (fun i => o.toSyn (Finsupp.single i 1))
    fun a b h => Finsupp.single_left_injective one_ne_zero (o.toSyn.injective h)
  have hlt : ∀ i j : σ, i < j → ArtinGaloisNormNs2 o i j := fun _ _ h => h
  let f := (Fintype.orderIsoFinOfCardEq σ rfl).symm
  suffices key : ∀ n : ℕ, ∀ g ∈ convex_measure_mem_lem_12 V 1 (G : Set W), (∀ j, n ≤ (f j : ℕ) → e.repr g j = 0) →
      ∃ c : σ → K, (∀ i, c i ∈ V) ∧ g = ∑ i, c i • (u i • e i + z i) from
    fun g hg => key _ g hg fun j hj => absurd hj (not_le.mpr (f j).isLt)
  intro n
  induction n with
  | zero =>
    intro g _ h
    refine ⟨0, fun _ => V.zero_mem, ?_⟩
    have : g = 0 := e.repr.injective (by ext j; simp [h j (Nat.zero_le _)])
    simp [this]
  | succ n ih =>
    intro g hg h
    by_cases hk : ∃ k, (f k : ℕ) = n
    · obtain ⟨k, hk⟩ := hk
      have hgt : ∀ j, j ≠ k → n ≤ (f j : ℕ) → n + 1 ≤ (f j : ℕ) := fun j hjk hj =>
        lt_of_le_of_ne (hk ▸ hj) fun e' => hjk (f.injective (Fin.ext (e'.symm.trans hk.symm ▸ rfl)))
      have hf : ∀ j, j ≠ k → n ≤ (f j : ℕ) → e.repr g j = 0 := fun j hjk hj => h j (hgt j hjk hj)
      have hkj : ∀ j, j ≠ k → n ≤ (f j : ℕ) → ArtinGaloisNormNs2 o k j := fun j hjk hj => by
        have := hgt j hjk hj
        exact hlt k j (f.lt_iff_lt.mp (by rw [Fin.lt_def]; omega))
      set c0 := e.repr g k with hc0
      have hA : g - c0 • e k ∈ Submodule.span K (e '' {j | ArtinGaloisNormNs2 o j k}) := submodule_mem_lem_134 fun j hj => by
        by_cases hjk : j = k
        · rw [hjk]; simp [c0]
        · have hn : n ≤ (f j : ℕ) := by
            by_contra hlt'
            exact hj (hlt j k (f.lt_iff_lt.mp (by rw [Fin.lt_def]; omega)))
          simp [hf j hjk hn, Ne.symm hjk]
      have hle : V.valuation c0 ≤ matrix_linear_le_lem_4 (M k) V :=
        ((hC k).2 V hV c0).mp ⟨_, hA, by simpa using hg⟩
      set d := c0 / u k with core_arithmetic_exists_lem_828
      have hd : V.valuation d ≤ 1 := by
        rw [core_arithmetic_exists_lem_828, map_div₀, hu k]; exact (div_le_one₀ (artin_galois_lt_lem_786 _ _)).mpr hle
      obtain ⟨c, hc, matrix_linear_mem_lem_2216⟩ := ih (g - d • (u k • e k + z k))
        (sub_mem hg (witt_subspace_iff_lem_2 d (by simpa using hd) (h_step_hyp_24340 k))) fun j hj => by
          by_cases hjk : j = k
          · rw [hjk, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, hwi, smul_eq_mul,
              core_arithmetic_exists_lem_828, div_mul_cancel₀ _ (hu0 k), sub_self]
          · rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, h_eq_hyp_1886 k j (hkj j hjk hj),
              hf j hjk hj]
            simp
      refine ⟨fun i => c i + if i = k then d else 0, fun i => ?_, ?_⟩
      · show c i + (if i = k then d else 0) ∈ V
        split_ifs
        · exact add_mem (hc i) ((V.valuation_le_one_iff d).mp hd)
        · simpa using hc i
      · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        rw [← matrix_linear_mem_lem_2216]
        abel
    · exact ih g hg fun j hj => h j (lt_of_le_of_ne hj fun e' => hk ⟨j, e'.symm⟩)

end ArtinGaloisNs926

theorem ArtinGaloisNs926 : AbelianHeightsNs200 := by
  intro L Ω K _ _ _ _ _ t x _ hx W σ _ _ _ o G e M hC V hV
  have := hx.closed
  exact ArtinGaloisNs926.ideal_exists_of_prime_lem hC hV

end Arithmetic2.Parshin.MatrixLinearNs1896
