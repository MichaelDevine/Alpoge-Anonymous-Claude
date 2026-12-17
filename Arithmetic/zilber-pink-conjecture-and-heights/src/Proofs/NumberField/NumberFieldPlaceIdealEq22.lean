import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.NumberField.NumberFieldPlaceIdealEq26
import Proofs.NumberField.NumberFieldPlaceIdealEq24
import Proofs.NumberField.NumberFieldPlaceTraceEq3
import Proofs.NumberField.NumberFieldPlaceFinrank78
import Proofs.NumberField.NumberFieldPlaceIdealNeZero8

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma eq_of_complex_lem_969 (S : Set K) (W W' : K → ℂ) (h : ∀ x ∈ S, W x = W' x)
    (s : ℂ) : complexNormSumDef_7 S W s = complexNormSumDef_7 S W' s := by
  unfold complexNormSumDef_7
  congr 1
  funext x
  rw [h x x.2.1]

theorem complex_sum_ne_zero_of_number_field_lem (K : Type*) [Field K] [NumberField K] :
    ∃ (n : ℕ) (J : Fin n → FractionalIdeal (𝓞 K)⁰ K) (σ : Equiv.Perm (Fin n)),
      (∀ i, J i ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → dedekindZeta K s = ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
        ∑ i, ((FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ s *
          complexNormSumDef_7 (J i : Set K) (fun _ ↦ 1) s) ∧
      (∀ i, ∀ s : ℂ, 1 < s.re → complexNormSumDef_7 (aux_decl_175 (J i : Set K)) (fun _ ↦ 1) s =
        (((FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) *
          |(discr K : ℚ)| * FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ)) ^ s *
          complexNormSumDef_7 (J (σ i) : Set K) (fun _ ↦ 1) s) := by
  classical
  have hsurj : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C :=
    fun C ↦ ClassGroup.mk0_surjective C
  choose R hR using hsurj
  set e := Fintype.equivFin (ClassGroup (𝓞 K)) with he
  set J : Fin (Fintype.card (ClassGroup (𝓞 K))) → (Ideal (𝓞 K))⁰ := fun i ↦ R (e.symm i) with h_step_5234
  have h_step_29992 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i) := by
    have : (fun i ↦ ClassGroup.mk0 (J i)) = e.symm := funext fun i ↦ hR _
    rw [this]
    exact e.symm.bijective
  have h_step_9750 : ∀ i, (J i : Ideal (𝓞 K)) ≠ ⊥ := fun i ↦ by
    simpa using nonZeroDivisors.coe_ne_zero (J i)
  have hN : ∀ i, (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) ≠ 0 := fun i h ↦
    h_step_9750 i (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast h))
  obtain ⟨σ, hσ⟩ := ideal_ne_zero_lem_9 J h_step_29992
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), fun i ↦ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    σ, fun i ↦ FractionalIdeal.coeIdeal_ne_zero.mpr (h_step_9750 i), ?_, ?_⟩
  · intro s hs
    have hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) (aux_sym_851.aux_sym_62 K).modulus := fun i ↦ by
      have h1 : (aux_sym_851.aux_sym_62 K).modulus = ⊤ := rfl
      rw [h1, ← Ideal.one_eq_top]
      exact isCoprime_one_right
    rw [← aux_sym_851.aux_sym_7032 (K := K) s, ideal_complex_eq_lem_6 (aux_sym_851.aux_sym_62 K) J h_step_29992 hcop hs]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FractionalIdeal.coeIdeal_absNorm]
    push_cast
    congr 1
    refine eq_of_complex_lem_969 _ _ _ (fun x hx ↦ ?_) s
    obtain ⟨a, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    rw [show algebraMap (𝓞 K) K a = (a : K) from rfl, eq_of_ideal_lem_64]
    show aux_sym_6469 (aux_sym_851.aux_sym_62 K) a / 1 * aux_sym_2475 ∅ (a : K) = 1
    rw [place_finset_eq_lem, div_one, mul_one, aux_sym_6469]
    by_cases ha : a = 0
    · simp [ha, aux_sym_851.aux_sym_62]
    · simp [ha, aux_sym_851.aux_sym_62, place_finset_eq_lem]
  · intro i s hs
    obtain ⟨α, hα, h_step_35907⟩ := hσ i
    have aux_sym_8036 : ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (h_step_9750 i)
    have habs := aux_lem_10596 _ aux_sym_8036
    rw [h_step_35907, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      FractionalIdeal.coeIdeal_absNorm] at habs
    rw [aux_eq_lem_1452 _ aux_sym_8036, h_step_35907, ideal_complex_lem_6 α hα (J (σ i)) s,
      FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm]
    congr 1
    set q : ℚ := (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) * |(discr K : ℚ)| *
      (Ideal.absNorm (J (σ i) : Ideal (𝓞 K)) : ℚ) with hq
    have hdisc : (|(discr K : ℚ)|) ≠ 0 := by
      have := discr_ne_zero K
      positivity
    have h_step_2030 : |Algebra.norm ℚ α| = q⁻¹ := by
      rw [hq]
      have h2 := hN (σ i)
      field_simp at habs ⊢
      linarith [habs]
    have hcast : ((|(Algebra.norm ℚ α : ℝ)| : ℝ) : ℂ) = ((q⁻¹ : ℚ) : ℂ) := by
      rw [← h_step_2030, ← Complex.ofReal_ratCast, Rat.cast_abs]
    rw [hcast, Rat.cast_inv, Complex.inv_cpow, Complex.cpow_neg, inv_inv]
    have aux_sym_2439 : (0 : ℝ) ≤ (q : ℝ) := by rw [hq]; positivity
    rw [show ((q : ℚ) : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.arg_ofReal_of_nonneg aux_sym_2439]
    exact Real.pi_pos.ne

end aux_sym_9369

end AuxNs288
