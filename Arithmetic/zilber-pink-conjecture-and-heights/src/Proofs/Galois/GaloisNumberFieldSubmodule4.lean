import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Galois.GaloisNumberFieldPlaceIff4

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace AuxNs220

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma ideal_of_number_field_lem {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) =
      FractionalIdeal.count F v ((Ideal.span {x} : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
  rw [FractionalIdeal.coeIdeal_span_singleton]

private lemma le_of_number_field_lem_69 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    0 ≤ FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  rw [ideal_of_number_field_lem]
  exact FractionalIdeal.count_coe_nonneg F v _

private lemma iff_of_number_field_lem_11 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) (x : 𝓞 F) (hx : x ≠ 0) :
    x ∈ v.asIdeal ^ k ↔
      (k : ℤ) ≤ FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  classical
  have h_step_26873 : (Ideal.span {x} : Ideal (𝓞 F)) ≠ 0 := by simp [hx]
  rw [ideal_of_number_field_lem, FractionalIdeal.count_coe F v h_step_26873, Nat.cast_le,
    ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr h_step_26873) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_span_singleton]

private lemma of_number_field_lem_15 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (b c : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b * c)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) +
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) c) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul F v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]

private lemma iff_of_number_field_lem_8 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) (hx : x ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) = 0 ↔
      x ∉ v.asIdeal := by
  have h1 := iff_of_number_field_lem_11 v 1 x hx
  rw [pow_one] at h1
  have h0 := le_of_number_field_lem_69 v x
  rw [h1]
  push_cast
  omega

theorem iff_of_number_field_lem_2 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) :
    a ∈ idealSubgroupDef F v.asIdeal 0 ↔
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) = 0 := by
  classical
  have aux_sym_8036 : ∀ x : 𝓞 F, x ∉ v.asIdeal → x ≠ 0 := fun x hx h => hx (h ▸ v.asIdeal.zero_mem)
  have h_step_27408 : ∀ x : 𝓞 F, x ≠ 0 → (x : F) ≠ 0 := fun x hx h =>
    hx (FaithfulSMul.algebraMap_injective (𝓞 F) F (by simpa using h))
  constructor
  · intro h
    change a ∈ Subgroup.closure _ at h
    induction h using Subgroup.closure_induction with
    | mem b hb =>
      obtain ⟨x, y, hx, hy, hxy, -⟩ := hb
      have h1 := of_number_field_lem_15 v (b : F) (y : F) b.ne_zero (h_step_27408 y (aux_sym_8036 y hy))
      rw [hxy, (iff_of_number_field_lem_8 v x (aux_sym_8036 x hx)).mpr hx,
        (iff_of_number_field_lem_8 v y (aux_sym_8036 y hy)).mpr hy] at h1
      omega
    | one => simp [FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    | mul b c _ _ hb hc =>
      rw [Units.val_mul, of_number_field_lem_15 v _ _ b.ne_zero c.ne_zero, hb, hc, add_zero]
    | inv b _ hb =>
      rw [Units.val_inv_eq_inv_val, ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv,
        hb, neg_zero]
  · intro h
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (a : F)
    have aux_sym_6653 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have h_step_23571 : (d : F) ≠ 0 := h_step_27408 d aux_sym_6653
    have hna : (n : F) = (a : F) * (d : F) := by
      rw [← hnd]
      field_simp
    have aux_sym_1930 : n ≠ 0 := by
      rintro rfl
      have : (a : F) * (d : F) = 0 := by rw [← hna]; simp
      exact mul_ne_zero a.ne_zero h_step_23571 this
    obtain ⟨e, he⟩ : ∃ e : ℕ, FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (d : F)) = e :=
      ⟨_, (Int.toNat_of_nonneg (le_of_number_field_lem_69 v d)).symm⟩
    have aux_sym_7077 : FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (n : F)) = e := by
      rw [hna, of_number_field_lem_15 v _ _ a.ne_zero h_step_23571, h, he, zero_add]
    have hdP : d ∈ v.asIdeal ^ e := (iff_of_number_field_lem_11 v e d aux_sym_6653).mpr he.ge
    have h_step_43087 : d ∉ v.asIdeal ^ (e + 1) := by
      intro h'
      have := (iff_of_number_field_lem_11 v (e + 1) d aux_sym_6653).mp h'
      rw [he] at this
      push_cast at this
      omega
    have h_step_38524 : n ∈ v.asIdeal ^ e := (iff_of_number_field_lem_11 v e n aux_sym_1930).mpr aux_sym_7077.ge
    obtain ⟨J, aux_sym_5952⟩ := Ideal.dvd_span_singleton.mpr hdP
    have hJP : ¬ J ≤ v.asIdeal := by
      intro hle
      apply h_step_43087
      rw [← Ideal.dvd_span_singleton, aux_sym_5952, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hle)
    obtain ⟨y, h_step_5562, h_step_49800⟩ := SetLike.not_le_iff_exists.mp hJP
    have hny : n * y ∈ Ideal.span {d} := aux_sym_5952 ▸ Ideal.mul_mem_mul h_step_38524 h_step_5562
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hny
    have hxF : (x : F) * (d : F) = (n : F) * (y : F) := by
      have := congrArg (fun t : 𝓞 F => (t : F)) hx
      simpa using this
    have hay : (a : F) * (y : F) = (x : F) := by
      apply mul_right_cancel₀ h_step_23571
      rw [hxF, hna]
      ring
    have hy0 : y ≠ 0 := aux_sym_8036 y h_step_49800
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : (a : F) * (y : F) = 0 := by rw [hay]; simp
      exact mul_ne_zero a.ne_zero (h_step_27408 y hy0) this
    have hxP : x ∉ v.asIdeal := by
      rw [← iff_of_number_field_lem_8 v x hx0, ← hay, of_number_field_lem_15 v _ _ a.ne_zero (h_step_27408 y hy0), h,
        (iff_of_number_field_lem_8 v y hy0).mpr h_step_49800, add_zero]
    refine Subgroup.subset_closure ⟨x, y, hxP, h_step_49800, hay, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top

end AuxNs220

end AuxNs5869

end AuxNs3766

end AuxNs288
