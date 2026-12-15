import Proofs.CoreArithmetic.CoreArithmeticNs2478SumMem1812
import Proofs.ArtinGalois.ArtinGaloisNs1674ArtinGaloisNe

noncomputable section
namespace Arithmetic2.EffectiveForm.CoreArithmeticNs2478
open CoreArithmeticNs3662 ArtinGaloisNs1674
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (L : LinearRecurrenceNs64)
include L

theorem artin_galois_le_lem_3462 {E E' : SchemesCurvesNs8 k K} (h : ∀ P, E P ≤ E' P) : matrixDef_200 k E ≤ matrixDef_200 k E' := by
  intro f hf
  rw [L.val_fld_2362 k K] at hf ⊢
  exact fun P => sum_mem_lem_1812 L (hf P) (by linarith [h P])

theorem finrank_le_lem_8 {E E' : SchemesCurvesNs8 k K} (h : matrixDef_200 k E ≤ matrixDef_200 k E') :
    Module.finrank k (matrixDef_200 k E) ≤ Module.finrank k (matrixDef_200 k E') := by
  haveI := L.val_fld_3990 k K E'
  exact LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (Submodule.inclusion_injective h)

theorem submodule_eq_lem_336 : matrixDef_200 k (0 : SchemesCurvesNs8 k K) = Submodule.span k {1} := by
  ext f
  rw [L.val_fld_2362 k K, Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := L.val_fld_4084 k K f fun P => by simpa using h P
    exact ⟨c, by rw [hc, Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨c, rfl⟩ P
    rw [← Algebra.algebraMap_eq_smul_one]
    simpa using artin_galois_eq_lem_1500 L P c

theorem finrank_eq_lem_6 : Module.finrank k (matrixDef_200 k (0 : SchemesCurvesNs8 k K)) = 1 := by
  rw [submodule_eq_lem_336 L]; exact finrank_span_singleton one_ne_zero

theorem matrix_linear_eq_lem_7626 : Nonempty (Frame k K) := by
  obtain ⟨x, hx, _⟩ := (inferInstance : MatrixLinearNs232 k K).prime_spectrum_abs_mem_lem
  have core_arithmetic_le_lem_4224 : ∀ c : k, x ≠ algebraMap k K c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := L.val_fld_2444 k K x core_arithmetic_le_lem_4224
  exact ⟨⟨x, D, hD⟩⟩

theorem finrank_eq_lem_164 (X : Frame k K) : Module.finrank k (X.R 1 0) = genus k K := by
  have h := L.val_fld_1850 k K X X.K
  rw [sub_self, finrank_eq_lem_6 L, L.val_fld_2456 k K X] at h
  show Module.finrank k (matrixDef_200 k ((1 : ℤ) • X.K + 0)) = genus k K
  rw [one_smul, add_zero]
  omega

theorem matrix_linear_eq_lem_10384 (X Y : Frame k K) (h : X.x = Y.x) : X = Y := by
  have hD := L.val_fld_2134 k K X.D Y.D X.x X.hD
  rw [h, Y.hD, one_smul] at hD
  obtain ⟨x1, D1, h1⟩ := X
  obtain ⟨core_arithmetic_le_lem_5742, D2, h2⟩ := Y
  simp only at h hD
  subst h; subst hD; rfl

theorem matrix_linear_iff_lem_108 (P : Place k K) :
    ∃ f : K, mvpolyPolyDef_1002 k f ≤ genus k K + 1 ∧ ∀ Q : Place k K, Q.suppSumProdDef 1 f ↔ Q = P := by
  obtain ⟨X⟩ := matrix_linear_eq_lem_7626 (k := k) (K := K) L
  let E : SchemesCurvesNs8 k K := Finsupp.single P ((genus k K : ℤ) + 1)
  have IsPolyCoeffNatDegLePred6 : E.deg_ne_lem = (genus k K : ℤ) + 1 := by
    simp only [E, SchemesCurvesNs8.deg_ne_lem]; rw [Finsupp.sum_single_index rfl]
  have h_eq_hyp_1778 := L.val_fld_1850 k K X E
  rw [IsPolyCoeffNatDegLePred6] at h_eq_hyp_1778
  have hnot : ¬ matrixDef_200 k E ≤ Submodule.span k {1} := by
    intro hle
    have h1 := finrank_le_lem_8 (k := k) (K := K) L (E := E) (E' := 0)
      (by rwa [submodule_eq_lem_336 (k := k) (K := K) L])
    rw [finrank_eq_lem_6 (k := k) (K := K) L] at h1
    omega
  obtain ⟨h, hh, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
  have hreg : ∀ Q, Q ≠ P → 0 ≤ Q.nat_deg_exists_lem h := by
    intro Q hQ
    have := (L.val_fld_2362 k K E h).mp hh Q
    rcases this with h1 | h1
    · exact absurd h1 infPlaceFinPlaceDiscrDef
    simpa [E, Finsupp.single_apply, hQ, Ne.symm hQ] using h1
  have h_step_hyp_59630 : P.nat_deg_exists_lem h < 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨c, hc'⟩ := L.val_fld_4084 k K h fun Q => by
      by_cases hQ : Q = P
      · rw [hQ]; exact Or.inr hc
      · exact Or.inr (hreg Q hQ)
    apply hn
    rw [hc', Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  refine ⟨h⁻¹, ?_, fun Q => ?_⟩
  · rw [artin_galois_eq_zero_lem_162 L]
    refine (artin_galois_le_lem_2176 L h (genus k K + 1)).mpr ⟨E, ?_, ?_, hh⟩
    · rw [Finsupp.le_def]; intro Q
      simp only [E, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> omega
    · rw [IsPolyCoeffNatDegLePred6]; push_cast; exact le_refl _
  · rw [abs_iff_lem_60 L (inv_ne_zero infPlaceFinPlaceDiscrDef), artin_galois_eq_lem_9850 L infPlaceFinPlaceDiscrDef]
    constructor
    · intro h1
      by_contra hQ
      have := hreg Q hQ
      omega
    · rintro rfl; omega

theorem matrix_linear_le_lem_736 (P : Place k K) : ∃ u : K, mvpolyPolyDef_1002 k u ≤ 2 * genus k K + 1 ∧ P.nat_deg_exists_lem u = 1 := by
  haveI : Infinite (Place k K) := L.val_fld_5518 k K
  obtain ⟨Q, hQ⟩ := exists_ne P
  let E' : SchemesCurvesNs8 k K := Finsupp.single Q (2 * (genus k K : ℤ) + 1)
  let E : SchemesCurvesNs8 k K := E' - Finsupp.single P 1
  have h_step_hyp_12922 : E P = -1 := by simp [E, E', Finsupp.single_apply, hQ]
  have h_le_hyp_11748 : ∀ R, E R ≤ E' R := by
    intro R
    have : 0 ≤ Finsupp.single P (1 : ℤ) R := by
      rw [Finsupp.single_apply]; split_ifs <;> norm_num
    simp only [E, Finsupp.sub_apply]; linarith
  have h_finrank_le_hyp_42 : E'.deg_ne_lem = 2 * (genus k K : ℤ) + 1 := by
    simp only [E', SchemesCurvesNs8.deg_ne_lem]; rw [Finsupp.sum_single_index rfl]
  have IsPolyCoeffNatDegLePred6 : E.deg_ne_lem = 2 * (genus k K : ℤ) := by
    simp only [E, SchemesCurvesNs8.deg_ne_lem]
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    ring
  have hnb := L.val_fld_6142 k K E P (by rw [IsPolyCoeffNatDegLePred6])
  have hnot : ¬ matrixDef_200 k E ≤ matrixDef_200 k (E - Finsupp.single P 1) := by
    intro hle; have := finrank_le_lem_8 L hle; omega
  obtain ⟨u, hu, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have hu0 : u ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
  have h1 : 1 ≤ P.nat_deg_exists_lem u := by
    rcases (L.val_fld_2362 k K E u).mp hu P with h | h
    · exact absurd h hu0
    rw [h_step_hyp_12922] at h; omega
  have h2 : P.nat_deg_exists_lem u < 2 := by
    by_contra hc
    push_neg at hc
    apply hn
    rw [L.val_fld_2362 k K]
    intro R
    by_cases hR : R = P
    · rw [hR]; right
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_pos rfl, h_step_hyp_12922]; omega
    · have := (L.val_fld_2362 k K E u).mp hu R
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hR), sub_zero]
      exact this
  refine ⟨u, ?_, by omega⟩
  refine (artin_galois_le_lem_2176 L u _).mpr ⟨E', ?_, ?_, artin_galois_le_lem_3462 L h_le_hyp_11748 hu⟩
  · rw [Finsupp.le_def]; intro R
    simp only [E', Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> omega
  · rw [h_finrank_le_hyp_42]; push_cast; exact le_refl _

theorem matrix_linear_eq_lem_720 (X : Frame k K) (w : ℕ) (φ : K) :
    φ ∈ X.R w 0 ↔ ∀ P : Place k K, ∃ u : K, P.nat_deg_exists_lem u = 1 ∧ P.suppSumProdDef 0 (φ / X.D u ^ w) := by
  have key : ∀ (P : Place k K) (u : K), P.nat_deg_exists_lem u = 1 →
      (P.suppSumProdDef (-((w : ℤ) * X.K P)) φ ↔ P.suppSumProdDef 0 (φ / X.D u ^ w)) := by
    intro P u hu
    obtain ⟨LinearRecurrenceNs14, h_step_hyp_36800⟩ := L.val_fld_2444 k K u (core_arithmetic_ne_lem_166 L hu)
    have hsplit : X.D X.x = X.D u * LinearRecurrenceNs14 X.x := by
      have h := L.val_fld_2134 k K LinearRecurrenceNs14 X.D u h_step_hyp_36800
      conv_lhs => rw [h]
      rw [Derivation.smul_apply, smul_eq_mul]
    rw [X.hD] at hsplit
    have coeff_ne_zero_of_val_lem : X.D u ≠ 0 := left_ne_zero_of_mul_eq_one hsplit.symm
    have hK := L.val_fld_2682 k K X P u hu
    by_cases h0 : φ = 0
    · subst h0; simp [Place.suppSumProdDef]
    rw [abs_iff_lem_60 L h0, abs_iff_lem_60 L (div_ne_zero h0 (pow_ne_zero _ coeff_ne_zero_of_val_lem)),
      sum_prod_ne_zero_lem_10 L h0 (pow_ne_zero _ coeff_ne_zero_of_val_lem), artin_galois_eq_lem_18 L coeff_ne_zero_of_val_lem, hK]
    simp only [mul_neg, neg_neg]
    constructor <;> intro h <;> linarith
  show φ ∈ matrixDef_200 k ((w : ℤ) • X.K + 0) ↔ _
  rw [L.val_fld_2362 k K]
  constructor
  · intro h P
    obtain ⟨u, hu⟩ := L.val_fld_3306 k K P
    exact ⟨u, hu, (key P u hu).mp (by simpa using h P)⟩
  · intro h P
    obtain ⟨u, hu, h1⟩ := h P
    simpa using (key P u hu).mpr h1

end Arithmetic2.EffectiveForm.CoreArithmeticNs2478
