import Proofs.CoreArithmetic.PolynomialRingsNs10PolynomialRingsPred54

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.PolynomialRingsNs10

open Set Filter Topology Metric
open Genus (small WittSubspaceStruct108)
open WittSubspaceLawsNs2 (mvpolyPolyMvpolyDef nat_deg_exists_lem_2 IsSumMatrixLtPred)
open Genus (small WittSubspaceStruct108)
open WittSubspaceLawsNs2 (mvpolyPolyMvpolyDef nat_deg_exists_lem_2 IsSumMatrixLtPred)

namespace MatrixLinearNs754

open Genus (CoreArithmeticNs2430 WittSubspaceStruct18 MatrixLinearNs1716)
open LinearRecurrenceNs130 (LinearRecurrenceNs64)
open WittSubspaceLawsNs2 (IsContMatrixAbsExistsPred2 IsConvexMeasureLePred)
open scoped LaurentSeries Matrix

def core_arithmetic_eq_lem_244 (P : Type) : Subalgebra ℂ (P → ℂ) where
  carrier := {f | ∃ M, ∀ p, ‖f p‖ ≤ M}
  mul_mem' := by
    rintro f h ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M * N, fun p => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hM p) (hN p) (norm_nonneg _) ((norm_nonneg _).trans (hM p))
  add_mem' := by
    rintro f h ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun p => (norm_add_le _ _).trans (add_le_add (hM p) (hN p))⟩
  algebraMap_mem' := fun c => ⟨‖c‖, fun p => by simp⟩

def artinGaloisDef_934 {g : ℕ} (C : CoreArithmeticNs2430 ℂ g) (q l : ℕ) : ℂ := (if l = q then 1 else 0) - (C.f l).coeff (-(q : ℤ))

theorem coeff_eq_lem_628 {g : ℕ} (C : CoreArithmeticNs2430 ℂ g) (a : Fin g) (l : ℕ) (hl : 1 ≤ l) :
    (IsConvexMeasureLePred C a).coeff ((l : ℤ) - 1) = artinGaloisDef_934 C (nat_deg_exists_lem_2 C a) l := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [this, IsConvexMeasureLePred, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  rfl

theorem sum_exists_lem_8 (val_fld_4704 : LinearRecurrenceNs64) {g : ℕ} (C : CoreArithmeticNs2430 ℂ g) (hC : C.CoreArithmeticModelNs) (y : ℂ⸨X⸩) (hy : y ∈ C.ring)
    (k : ℕ) (hk : ∀ n < -(k : ℤ), y.coeff n = 0) (q : ℕ) :
    ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * artinGaloisDef_934 C q l = 0 := by
  have h := (val_fld_4704 g ℂ C hC).2.1 y hy k hk
  have hq : y.coeff (-(q : ℤ)) =
      ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * (C.f l).coeff (-(q : ℤ)) := by
    conv_lhs => rw [h]
    rw [HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  simp only [artinGaloisDef_934, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ← hq]
  split_ifs with hq'
  · ring
  · rw [hk (-(q : ℤ)) (by simp at hq'; omega)]
    ring

theorem core_arithmetic_prop_lem_64 (h_card_hyp_78 : Genus.IdealCoeffStruct) {g : ℕ} {C C' C'' : CoreArithmeticNs2430 ℂ g} {μ ν : ℂˣ}
    {Φ Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.MatrixLinearNs62 C' μ Φ) (h2 : C'.MatrixLinearNs62 C'' ν Ψ) :
    C.MatrixLinearNs62 C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((h_card_hyp_78 ℂ).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem matrix_linear_prop_lem_1214 (h_card_hyp_78 : Genus.IdealCoeffStruct) {g : ℕ} {C C' : CoreArithmeticNs2430 ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.MatrixLinearNs62 C' μ Φ) : C'.MatrixLinearNs62 C μ⁻¹ Φ.symm := by
  refine ⟨(((h_card_hyp_78 ℂ).2 μ).2 Φ h1.1).1, ?_⟩
  rw [← h1.2, Subalgebra.map_map]
  have : ((Φ.symm : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩).comp (Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩)) = AlgHom.id ℂ ℂ⸨X⸩ :=
    AlgHom.ext fun x => Φ.symm_apply_apply x
  rw [this, Subalgebra.map_id]

theorem coeff_eq_zero_lem_62 (val_fld_4704 : LinearRecurrenceNs64) {g : ℕ} (C : CoreArithmeticNs2430 ℂ g) (hC : C.CoreArithmeticModelNs) (hE : C.PolynomialRingsNs34)
    (z : ℂ⸨X⸩) (hz : z ∈ C.ring) (k : ℕ) (hk : ∀ n < -(k : ℤ), z.coeff n = 0) (h_step_hyp_642 : k ∈ C.card_le_of_prime_lem_16) :
    z.coeff (-(k : ℤ)) = 0 := by
  have h := (val_fld_4704 g ℂ C hC).2.1 z hz k hk
  rw [h, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [HahnSeries.coeff_smul]
  rcases eq_or_ne j k with rfl | hjk
  · rw [hC.zero j h_step_hyp_642]; simp
  · have hj' : j < k := by simp at hj; omega
    have : (C.f j).coeff (-(k : ℤ)) = C.c j (-(k : ℤ) + j) := by simp [CoreArithmeticNs2430.c]
    rw [this, hE j _ (by omega)]; simp


theorem inj_eq_lem_182 (prop_fld_480 : IsContMatrixAbsExistsPred2) {g : ℕ} (C : CoreArithmeticNs2430 ℂ g) (hC : C.CoreArithmeticModelNs) :
    C.card_le_of_prime_lem_16 = Finset.univ.image (nat_deg_exists_lem_2 C) ∧ Function.Injective (nat_deg_exists_lem_2 C) := by
  obtain ⟨-, hmono, hrange⟩ := (prop_fld_480 g C hC).2.2.1
  refine ⟨?_, hmono.injective⟩
  ext l
  have := congrArg (l ∈ ·) hrange
  simp only [Set.mem_range, Finset.mem_coe] at this
  simp [this]

theorem matrix_linear_eq_lem_6824 (val_fld_4704 : LinearRecurrenceNs64) (h_card_hyp_78 : Genus.IdealCoeffStruct) {g : ℕ} {C C' E : CoreArithmeticNs2430 ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h_step_hyp_35444 : C.CoreArithmeticModelNs) (hCe : C.PolynomialRingsNs34) (hiso : C.MatrixLinearNs62 C' μ Φ)
    (h_step_hyp_61088 : E.CoreArithmeticModelNs) (h_le_hyp_11748 : E.PolynomialRingsNs34) (h_eq_hyp_6194 : E.ring = C'.ring) : E.card_le_of_prime_lem_16 = C.card_le_of_prime_lem_16 := by
  have hsub : C.card_le_of_prime_lem_16 ⊆ E.card_le_of_prime_lem_16 := by
    intro k hk
    by_contra hk'
    have hy : E.f k ∈ C'.ring := h_eq_hyp_6194 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hiso.2] at hy
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy
    have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
      have := h_le_hyp_11748 k (n + k) (by omega)
      simpa [CoreArithmeticNs2430.c] using this
    have hch := (((h_card_hyp_78 ℂ).2 μ).2 Φ hiso.1).1 (-(k : ℤ)) (E.f k) hyk
    have hzs : Φ.symm (E.f k) = z := by
      rw [← hzy]; exact Φ.symm_apply_apply z
    rw [hzs] at hch
    have h1 : (E.f k).coeff (-(k : ℤ)) = 1 := by
      rw [h_step_hyp_61088.mvpoly_poly_submodule_exists_lem_28 k hk' k hk']; simp
    have h0 := coeff_eq_zero_lem_62 val_fld_4704 C h_step_hyp_35444 hCe z hz k hch.1 hk
    rw [hch.2, h1, mul_one] at h0
    exact Units.ne_zero _ h0
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [h_step_hyp_61088.card, h_step_hyp_35444.card])).symm

theorem coeff_sum_mem_of_inj_lem_2 {g : ℕ} (E : CoreArithmeticNs2430 ℂ g) (h_step_hyp_61088 : E.CoreArithmeticModelNs) (h_le_hyp_11748 : E.PolynomialRingsNs34) (mvpoly_poly_eq_lem_222 : Fin g → ℕ)
    (hG : E.card_le_of_prime_lem_16 = Finset.univ.image mvpoly_poly_eq_lem_222) (hinj : Function.Injective mvpoly_poly_eq_lem_222) (k : ℕ) (hk : k ∉ E.card_le_of_prime_lem_16)
    (F : ℕ → ℂ) : ∑ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      F k + ∑ b, (E.f k).coeff (-(mvpoly_poly_eq_lem_222 b : ℤ)) * F (mvpoly_poly_eq_lem_222 b) := by
  have h1 : ∀ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      (if l = k then F l else 0) + (if l ∈ E.card_le_of_prime_lem_16 then (E.f k).coeff (-(l : ℤ)) * F l else 0) := by
    intro l _
    by_cases hl : l ∈ E.card_le_of_prime_lem_16
    · have : l ≠ k := by rintro rfl; exact hk hl
      simp [hl, this]
    · rw [h_step_hyp_61088.mvpoly_poly_submodule_exists_lem_28 k hk l hl]
      by_cases hlk : l = k
      · subst hlk; simp [hl]
      · simp [hl, hlk]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range (k + 1)) k F,
    if_pos (by simp), ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_subset (s₂ := E.card_le_of_prime_lem_16) (fun l hl => (Finset.mem_filter.1 hl).2)]
  · rw [hG, Finset.sum_image (fun a _ b _ h => hinj h)]
  · intro l hl hl'
    have hlk : k < l := by
      by_contra h
      exact hl' (Finset.mem_filter.2 ⟨by simp; omega, hl⟩)
    have := h_le_hyp_11748 k (-(l : ℤ) + k) (by omega)
    simp only [CoreArithmeticNs2430.c] at this
    rw [show -(l : ℤ) + k - k = -(l : ℤ) by ring] at this
    rw [this, zero_mul]

theorem coeff_sum_eq_of_inj_lem_2 (val_fld_4704 : LinearRecurrenceNs64) {g : ℕ} (E C' : CoreArithmeticNs2430 ℂ g) (h_step_hyp_61088 : E.CoreArithmeticModelNs) (h_le_hyp_11748 : E.PolynomialRingsNs34)
    (hC' : C'.CoreArithmeticModelNs) (h_eq_hyp_6194 : E.ring = C'.ring) (mvpoly_poly_eq_lem_222 : Fin g → ℕ)
    (hG : E.card_le_of_prime_lem_16 = Finset.univ.image mvpoly_poly_eq_lem_222) (hinj : Function.Injective mvpoly_poly_eq_lem_222) (k : ℕ) (hk : k ∉ E.card_le_of_prime_lem_16)
    (n : ℤ) : (E.f k).coeff n =
      (C'.f k).coeff n + ∑ b, (E.f k).coeff (-(mvpoly_poly_eq_lem_222 b : ℤ)) * (C'.f (mvpoly_poly_eq_lem_222 b)).coeff n := by
  have hy : E.f k ∈ C'.ring := h_eq_hyp_6194 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := h_le_hyp_11748 k (n + k) (by omega)
    simpa [CoreArithmeticNs2430.c] using this
  have h := (val_fld_4704 g ℂ C' hC').2.1 _ hy k hyk
  conv_lhs => rw [h]
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  exact coeff_sum_mem_of_inj_lem_2 E h_step_hyp_61088 h_le_hyp_11748 mvpoly_poly_eq_lem_222 hG hinj k hk _

theorem coeff_sum_eq_zero_of_inj_lem (val_fld_4704 : LinearRecurrenceNs64) {g : ℕ} (E C' : CoreArithmeticNs2430 ℂ g) (h_step_hyp_61088 : E.CoreArithmeticModelNs) (h_le_hyp_11748 : E.PolynomialRingsNs34)
    (hC' : C'.CoreArithmeticModelNs) (h_eq_hyp_6194 : E.ring = C'.ring) (mvpoly_poly_eq_lem_222 : Fin g → ℕ)
    (hG : E.card_le_of_prime_lem_16 = Finset.univ.image mvpoly_poly_eq_lem_222) (hinj : Function.Injective mvpoly_poly_eq_lem_222) (k : ℕ) (hk : k ∉ E.card_le_of_prime_lem_16)
    (q : ℕ) : artinGaloisDef_934 C' q k + ∑ b, (E.f k).coeff (-(mvpoly_poly_eq_lem_222 b : ℤ)) * artinGaloisDef_934 C' q (mvpoly_poly_eq_lem_222 b) = 0 := by
  have hy : E.f k ∈ C'.ring := h_eq_hyp_6194 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := h_le_hyp_11748 k (n + k) (by omega)
    simpa [CoreArithmeticNs2430.c] using this
  rw [← coeff_sum_mem_of_inj_lem_2 E h_step_hyp_61088 h_le_hyp_11748 mvpoly_poly_eq_lem_222 hG hinj k hk]
  exact sum_exists_lem_8 val_fld_4704 C' hC' _ hy k hyk q

theorem lin_indep_det_exists_of_matrix_lem (val_fld_4704 : LinearRecurrenceNs64) (prop_fld_480 : IsContMatrixAbsExistsPred2) {g : ℕ} (E C' : CoreArithmeticNs2430 ℂ g) (h_step_hyp_61088 : E.CoreArithmeticModelNs)
    (h_le_hyp_11748 : E.PolynomialRingsNs34) (hC' : C'.CoreArithmeticModelNs) (h_eq_hyp_6194 : E.ring = C'.ring) (mvpoly_poly_eq_lem_222 : Fin g → ℕ)
    (hG : E.card_le_of_prime_lem_16 = Finset.univ.image mvpoly_poly_eq_lem_222) (hinj : Function.Injective mvpoly_poly_eq_lem_222) :
    (Matrix.of fun a b : Fin g => artinGaloisDef_934 C' (nat_deg_exists_lem_2 C' a) (mvpoly_poly_eq_lem_222 b)).det ≠ 0 := by
  intro diff_det_eq_of_matrix_lem_6
  obtain ⟨c, hc0, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 diff_det_eq_of_matrix_lem_6
  set ω : ℕ → ℂ := fun l => ∑ a, c a * artinGaloisDef_934 C' (nat_deg_exists_lem_2 C' a) l with hω
  have h_step_hyp_43128 : ∀ b, ω (mvpoly_poly_eq_lem_222 b) = 0 := fun b => by
    have := congrFun hcM b
    simpa [Matrix.vecMul, dotProduct, hω] using this
  have h_step_hyp_2520 : ∀ l, ω l = 0 := by
    intro l
    by_cases hl : l ∈ E.card_le_of_prime_lem_16
    · rw [hG] at hl
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hl
      exact h_step_hyp_43128 b
    · have h := fun a => coeff_sum_eq_zero_of_inj_lem val_fld_4704 E C' h_step_hyp_61088 h_le_hyp_11748 hC' h_eq_hyp_6194 mvpoly_poly_eq_lem_222 hG hinj l hl (nat_deg_exists_lem_2 C' a)
      have hsum : ∑ a, c a * (artinGaloisDef_934 C' (nat_deg_exists_lem_2 C' a) l +
          ∑ b, (E.f l).coeff (-(mvpoly_poly_eq_lem_222 b : ℤ)) * artinGaloisDef_934 C' (nat_deg_exists_lem_2 C' a) (mvpoly_poly_eq_lem_222 b)) = 0 := by
        simp [h]
      rw [show (∑ a, c a * (artinGaloisDef_934 C' (nat_deg_exists_lem_2 C' a) l +
          ∑ b, (E.f l).coeff (-(mvpoly_poly_eq_lem_222 b : ℤ)) * artinGaloisDef_934 C' (nat_deg_exists_lem_2 C' a) (mvpoly_poly_eq_lem_222 b))) =
          ω l + ∑ b, (E.f l).coeff (-(mvpoly_poly_eq_lem_222 b : ℤ)) * ω (mvpoly_poly_eq_lem_222 b) by
        simp only [hω, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring] at hsum
      simpa [h_step_hyp_43128] using hsum
  apply hc0
  funext a'
  have val_fld_2332 : nat_deg_exists_lem_2 C' a' ∈ C'.card_le_of_prime_lem_16 := by
    rw [(inj_eq_lem_182 prop_fld_480 C' hC').1]; simp
  have := h_step_hyp_2520 (nat_deg_exists_lem_2 C' a')
  simp only [hω, artinGaloisDef_934, hC'.zero _ val_fld_2332, HahnSeries.coeff_zero, sub_zero] at this
  have h_inj_hyp_128 := (inj_eq_lem_182 prop_fld_480 C' hC').2
  simpa [h_inj_hyp_128.eq_iff, eq_comm] using this


theorem core_arithmetic_nonempty_lem (val_fld_4704 : LinearRecurrenceNs64) (prop_fld_480 : IsContMatrixAbsExistsPred2) (h_card_hyp_78 : Genus.IdealCoeffStruct) (h_step_hyp_33954 : WittSubspaceStruct18)
    (h_step_hyp_30772 : MatrixLinearNs1716) {g : ℕ} {C C' : CoreArithmeticNs2430 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (h_step_hyp_35444 : C.CoreArithmeticModelNs) (hCe : C.PolynomialRingsNs34) (hiso : C.MatrixLinearNs62 C' μ Φ) (h_eq_hyp_4094 : C'.CoreArithmeticModelNs)
    (q mvpoly_poly_eq_lem_222 : Fin g → ℕ) (G : Finset ℕ) (hq : nat_deg_exists_lem_2 C' = q) (hp : nat_deg_exists_lem_2 C = mvpoly_poly_eq_lem_222) (h_step_hyp_26470 : C.card_le_of_prime_lem_16 = G) :
    ∃ diff_det_eq_of_matrix_lem_6 : (Matrix.of fun a b : Fin g => artinGaloisDef_934 C' (q a) (mvpoly_poly_eq_lem_222 b)).det ≠ 0,
      ∃ (E : CoreArithmeticNs2430 ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩), E.CoreArithmeticModelNs ∧ E.PolynomialRingsNs34 ∧ E.card_le_of_prime_lem_16 = G ∧
        C'.MatrixLinearNs62 E (Units.mk0 _ diff_det_eq_of_matrix_lem_6) Ψ ∧
        (∀ y n, (Ψ y).coeff n = ((Units.mk0 _ diff_det_eq_of_matrix_lem_6 ^ n : ℂˣ) : ℂ) * y.coeff n) ∧
        (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        ∀ k (n : ℕ), k ∉ G → E.c k ((n + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => artinGaloisDef_934 C' (q a) (mvpoly_poly_eq_lem_222 b)).det ^ (n + 1) *
            C'.c k ((n + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => artinGaloisDef_934 C' (q a) (mvpoly_poly_eq_lem_222 b)).det ^ n *
            ∑ b, ((Matrix.of fun a b : Fin g => artinGaloisDef_934 C' (q a) (mvpoly_poly_eq_lem_222 b)).adjugate *ᵥ
              fun a => artinGaloisDef_934 C' (q a) k) b * (C'.f (mvpoly_poly_eq_lem_222 b)).coeff (((n + 1 : ℕ) : ℤ) - k) := by
  subst hq hp h_step_hyp_26470
  obtain ⟨PolynomialRingsNs1206, h_step_hyp_13176, h_step_hyp_62076, h_step_hyp_31732⟩ := (h_step_hyp_33954 ℂ g C' 1 h_eq_hyp_4094).2.1 AlgEquiv.refl (h_card_hyp_78 ℂ).1
  have h_eq_hyp_6194 : PolynomialRingsNs1206.ring = C'.ring := by
    rw [← h_step_hyp_31732.2]
    have : ((AlgEquiv.refl : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) = AlgHom.id ℂ _ :=
      AlgHom.ext fun _ => rfl
    rw [this, Subalgebra.map_id]
  have h_step_hyp_30238 := matrix_linear_eq_lem_6824 val_fld_4704 h_card_hyp_78 h_step_hyp_35444 hCe hiso h_step_hyp_13176 h_step_hyp_62076 h_eq_hyp_6194
  obtain ⟨h_step_hyp_31806, hinj⟩ := inj_eq_lem_182 prop_fld_480 C h_step_hyp_35444
  have hG : PolynomialRingsNs1206.card_le_of_prime_lem_16 = Finset.univ.image (nat_deg_exists_lem_2 C) := h_step_hyp_30238.trans h_step_hyp_31806
  have diff_det_eq_of_matrix_lem_6 := lin_indep_det_exists_of_matrix_lem val_fld_4704 prop_fld_480 PolynomialRingsNs1206 C' h_step_hyp_13176 h_step_hyp_62076 h_eq_hyp_4094 h_eq_hyp_6194 (nat_deg_exists_lem_2 C) hG hinj
  set M := Matrix.of fun a b : Fin g => artinGaloisDef_934 C' (nat_deg_exists_lem_2 C' a) (nat_deg_exists_lem_2 C b) with h_step_hyp_22732
  obtain ⟨E, h_step_hyp_48568, h_step_hyp_61088, mvpoly_poly_supp_mem_lem_114, h_step_hyp_52338, h_step_hyp_61514, -, -, hex⟩ := (h_step_hyp_30772 ℂ g PolynomialRingsNs1206 h_step_hyp_13176).2.2.2.2.1 (Units.mk0 _ diff_det_eq_of_matrix_lem_6)
  have h_eq_hyp_5708 := core_arithmetic_prop_lem_64 h_card_hyp_78 h_step_hyp_31732 h_step_hyp_52338
  rw [one_mul] at h_eq_hyp_5708
  refine ⟨diff_det_eq_of_matrix_lem_6, E, _, h_step_hyp_61088, hex h_step_hyp_62076, mvpoly_poly_supp_mem_lem_114.1.trans h_step_hyp_30238, h_eq_hyp_5708, fun y n => h_step_hyp_61514 y n,
    ?_, ?_, ?_, ?_⟩
  · intro k w hk
    rw [mvpoly_poly_supp_mem_lem_114.2, CoreArithmeticNs2430.c, h_step_hyp_13176.zero k (h_step_hyp_30238 ▸ hk)]
    simp
  · intro k w hw
    rw [mvpoly_poly_supp_mem_lem_114.2, h_step_hyp_62076 k w hw, mul_zero]
  · intro k hk
    rw [mvpoly_poly_supp_mem_lem_114.2, CoreArithmeticNs2430.c]
    have := h_step_hyp_13176.mvpoly_poly_submodule_exists_lem_28 k (h_step_hyp_30238 ▸ hk) k (h_step_hyp_30238 ▸ hk)
    simp only [zero_sub, zpow_zero, Units.val_one, one_mul]
    rw [this, if_pos rfl]
  · intro k n hk
    have core_arithmetic_exists_lem_758 : k ∉ PolynomialRingsNs1206.card_le_of_prime_lem_16 := h_step_hyp_30238 ▸ hk
    set x : Fin g → ℂ := fun b => (PolynomialRingsNs1206.f k).coeff (-(nat_deg_exists_lem_2 C b : ℤ)) with hx
    set u : Fin g → ℂ := fun a => artinGaloisDef_934 C' (nat_deg_exists_lem_2 C' a) k with hu
    have h_step_hyp_480 : M *ᵥ x = -u := by
      funext a
      have := coeff_sum_eq_zero_of_inj_lem val_fld_4704 PolynomialRingsNs1206 C' h_step_hyp_13176 h_step_hyp_62076 h_eq_hyp_4094 h_eq_hyp_6194 (nat_deg_exists_lem_2 C) hG hinj k core_arithmetic_exists_lem_758 (nat_deg_exists_lem_2 C' a)
      simp only [Matrix.mulVec, dotProduct, h_step_hyp_22732, Matrix.of_apply, Pi.neg_apply, hx, hu]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      rw [← this]
      congr 1
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hdx : M.det • x = -(M.adjugate *ᵥ u) := by
      rw [← Matrix.mulVec_neg, ← h_step_hyp_480, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [mvpoly_poly_supp_mem_lem_114.2, CoreArithmeticNs2430.c, coeff_sum_eq_of_inj_lem_2 val_fld_4704 PolynomialRingsNs1206 C' h_step_hyp_13176 h_step_hyp_62076 h_eq_hyp_4094 h_eq_hyp_6194 (nat_deg_exists_lem_2 C) hG hinj k core_arithmetic_exists_lem_758]
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_mk0]
    have hb : ∀ b, M.det * x b = -(M.adjugate *ᵥ u) b := fun b => by
      have := congrFun hdx b
      simpa using this
    rw [mul_add, pow_succ, Finset.mul_sum]
    have hsum : ∀ b ∈ Finset.univ, M.det ^ n * M.det * ((PolynomialRingsNs1206.f k).coeff (-(nat_deg_exists_lem_2 C b : ℤ)) *
        (C'.f (nat_deg_exists_lem_2 C b)).coeff (((n + 1 : ℕ) : ℤ) - k)) =
        -(M.det ^ n * ((M.adjugate *ᵥ u) b * (C'.f (nat_deg_exists_lem_2 C b)).coeff (((n + 1 : ℕ) : ℤ) - k))) :=
      fun b _ => by
        have := hb b
        simp only [hx] at this
        linear_combination (M.det ^ n * (C'.f (nat_deg_exists_lem_2 C b)).coeff (((n + 1 : ℕ) : ℤ) - k)) * this
    rw [Finset.sum_congr rfl hsum, Finset.sum_neg_distrib, CoreArithmeticNs2430.c, Finset.mul_sum]
    ring


theorem matrix_det_le_lem_24 {g : ℕ} {C D : CoreArithmeticNs2430 ℂ g} (h : C.card_le_of_prime_lem_16 = D.card_le_of_prime_lem_16) : nat_deg_exists_lem_2 C = nat_deg_exists_lem_2 D := by
  funext a
  simp only [nat_deg_exists_lem_2, h]

theorem polynomial_rings_eq_lem_3164 {g : ℕ} (C' C0 : CoreArithmeticNs2430 ℂ g) (h : ∀ b, 1 ≤ nat_deg_exists_lem_2 C0 b) :
    mvpolyPolyMvpolyDef C' C0 = (Matrix.of fun a b : Fin g => artinGaloisDef_934 C' (nat_deg_exists_lem_2 C' a) (nat_deg_exists_lem_2 C0 b)).det := by
  unfold mvpolyPolyMvpolyDef
  congr 1
  ext a b
  simp only [Matrix.of_apply]
  exact coeff_eq_lem_628 C' a _ (h b)

theorem artin_galois_mem_lem_718 {P : Type} (c : ℂ) : (fun _ : P => c) ∈ core_arithmetic_eq_lem_244 P := ⟨‖c‖, fun _ => le_rfl⟩

theorem sum_mem_lem_36 {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ core_arithmetic_eq_lem_244 P) :
    (fun p => ∑ i ∈ s, f i p) ∈ core_arithmetic_eq_lem_244 P := by
  rw [← Finset.sum_fn]
  exact Subalgebra.sum_mem _ h

theorem prod_mem_lem_82 {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ core_arithmetic_eq_lem_244 P) :
    (fun p => ∏ i ∈ s, f i p) ∈ core_arithmetic_eq_lem_244 P := by
  rw [← Finset.prod_fn]
  exact Subalgebra.prod_mem _ h

theorem det_mem_of_matrix_lem_46 {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ core_arithmetic_eq_lem_244 P) : (fun p => (M p).det) ∈ core_arithmetic_eq_lem_244 P := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact sum_mem_lem_36 _ (fun σ p => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M p (σ i) i) fun σ _ =>
    (core_arithmetic_eq_lem_244 P).mul_mem (artin_galois_mem_lem_718 _) (prod_mem_lem_82 _ (fun i p => M p (σ i) i) fun i _ => h _ _)

theorem artin_galois_le_lem_1782 {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ core_arithmetic_eq_lem_244 P) (i j : n) : (fun p => (M p).adjugate i j) ∈ core_arithmetic_eq_lem_244 P := by
  simp only [Matrix.adjugate_apply]
  apply det_mem_of_matrix_lem_46
  intro a b
  by_cases hab : a = j
  · simp only [Matrix.updateRow_apply, hab, if_true]
    exact artin_galois_mem_lem_718 _
  · simp only [Matrix.updateRow_apply, hab, if_false]
    exact h a b

abbrev ArtinGaloisNs1088 (ε : ℝ) : Type := {s : ℂ // s ∈ ball (0 : ℂ) ε ∧ s ≠ 0}

theorem sum_eq_lem_1842 {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) (k : ℕ)
    (hk : ∀ n < -(k : ℤ), y.coeff n = 0) :
    value_2 p y = ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * p l := by
  unfold value_2
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Function.mem_support] at hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by rw [hk _ (by omega), zero_mul])

theorem coeff_eq_zero_lem_342 {R : Type} [CommRing R] (y : R⸨X⸩) :
    ∃ k : ℕ, ∀ n < -(k : ℤ), y.coeff n = 0 :=
  ⟨(-y.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem artin_galois_eq_of_mvpoly_poly_lem_134 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (p : ℕ → R)
    (y : R⸨X⸩) : ρ (value_2 p y) = value_2 (ρ ∘ p) (y.map ρ) := by
  obtain ⟨k, hk⟩ := coeff_eq_zero_lem_342 y
  rw [sum_eq_lem_1842 p y k hk, sum_eq_lem_1842 _ _ k (fun n hn => by simp [hk n hn]), map_sum]
  simp [map_mul]

theorem map_mul' {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem core_arithmetic_eq_of_coeff_lem_6 {d : ℂˣ} {Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (y : ℂ⸨X⸩)
    (hΨ : ∀ n, (Ψ y).coeff n = ((d ^ n : ℂˣ) : ℂ) * y.coeff n) (p : ℕ → ℂ) :
    value_2 (fun l => (d : ℂ) ^ l * p l) (Ψ y) = value_2 p y := by
  unfold value_2
  refine finsum_congr fun l => ?_
  rw [hΨ, Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast]
  have h : (d : ℂ) ^ l ≠ 0 := pow_ne_zero _ d.ne_zero
  rw [show ((d : ℂ) ^ l)⁻¹ * y.coeff (-(l : ℤ)) * ((d : ℂ) ^ l * p l) =
    ((d : ℂ) ^ l)⁻¹ * (d : ℂ) ^ l * (y.coeff (-(l : ℤ)) * p l) by ring, inv_mul_cancel₀ h, one_mul]

theorem matrix_linear_exists_of_coeff_lem (hPL : CoreArithmeticStruct500) {g : ℕ} {C C' E : CoreArithmeticNs2430 ℂ g} {μ d : ℂˣ}
    {Φ Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h_eq_hyp_4094 : C'.CoreArithmeticModelNs) (h_step_hyp_61088 : E.CoreArithmeticModelNs) (hiso : C.MatrixLinearNs62 C' μ Φ)
    (h_eq_hyp_5708 : C'.MatrixLinearNs62 E d Ψ) (hΨ : ∀ y n, (Ψ y).coeff n = ((d ^ n : ℂˣ) : ℂ) * y.coeff n)
    (p p' : ℕ → ℂ) (hp' : IsWittSubspacePropPred52 C' p') (hrel : ∀ j, p j = value_2 p' (Φ (C.f j))) :
    ∃ q, IsWittSubspacePropPred52 E q ∧ (∀ j, p j = value_2 q ((Φ.trans Ψ) (C.f j))) ∧
      ∀ k, q k = value_2 (fun l => (d : ℂ) ^ l * p' l) (E.f k) := by
  have hL := ((hPL ℂ g C' h_eq_hyp_4094).2 p' hp').2.2.2.2.2 E d Ψ h_step_hyp_61088 h_eq_hyp_5708
  obtain ⟨q, ⟨hq, h_step_hyp_5556⟩, -⟩ := hL.1
  have core_arithmetic_eq_lem_7230 := hL.2 q hq h_step_hyp_5556
  refine ⟨q, hq, fun j => ?_, fun k => ?_⟩
  · rw [hrel j, AlgEquiv.trans_apply]
    apply core_arithmetic_eq_lem_7230
    rw [← hiso.2]
    exact Subalgebra.mem_map.2 ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  · have hk : E.f k ∈ E.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← h_eq_hyp_5708.2] at hk
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hk
    have h_step_hyp_29410 : Ψ y = E.f k := hyk
    have h1 : q k = value_2 q (E.f k) := (((hPL ℂ g E h_step_hyp_61088).2 q hq).2.1 k).symm
    rw [h1, ← h_step_hyp_29410, ← core_arithmetic_eq_lem_7230 y hy, core_arithmetic_eq_of_coeff_lem_6 y (hΨ y)]

theorem matrix_linear_prop_lem_524 {P : Type} {g : ℕ} (S : Subalgebra ℂ (P → ℂ)) (C₀ : CoreArithmeticNs2430 S g) (q : ℕ → S)
    (qp : P → ℕ → ℂ)
    (hp : ∀ x, IsWittSubspacePropPred52 (C₀.map ((Pi.evalRingHom (fun _ => ℂ) x).comp S.val.toRingHom)) (qp x))
    (hq : ∀ x l, (q l : P → ℂ) x = qp x l) : IsWittSubspacePropPred52 C₀ q := by
  refine ⟨?_, fun l hl => ?_, fun a b => ?_⟩
  · apply Subtype.ext; funext x
    rw [hq]; exact (hp x).1
  · apply Subtype.ext; funext x
    rw [hq]; exact (hp x).2.1 l hl
  · apply Subtype.ext; funext x
    have h := (hp x).2.2 a b
    set ρ := (Pi.evalRingHom (fun _ => ℂ) x).comp S.val.toRingHom with hρ
    have h_le_hyp_2926 : (ρ ∘ q) = qp x := funext fun l => hq x l
    show (q a : P → ℂ) x * (q b : P → ℂ) x = ρ (value_2 q (C₀.f a * C₀.f b))
    rw [artin_galois_eq_of_mvpoly_poly_lem_134, h_le_hyp_2926, hq, hq, h, map_mul']
    rfl


theorem ideal_exists_of_prime_lem (e : IsMvpolyPolyDegLtPred4) : MvpolyPolyCardStruct80 := by
  intro g n M M' μ r i j hg hr hdiff sumDef_588 matrix_linear_eq_of_mvpoly_poly_lem_12
  have val_fld_4704 := e.blocks.val_fld_2524
  have h_card_hyp_78 := e.blocks.val_fld_4804
  have prop_fld_480 := e.val_fld_4122
  have hPL := e.points
  have h_cont_hyp_206 : ∀ (l : ℕ) (w : ℤ),
      DifferentiableOn ℂ (fun s => (M' s).toCoreArithmeticNs2430.c l w) (ball 0 r) :=
    fun l w => hdiff (Sum.inl (l, w))
  have h_step_hyp_30890 : ∀ l : ℕ, DifferentiableOn ℂ (fun s => (M' s).val i l) (ball 0 r) :=
    fun l => hdiff (Sum.inr (i, l))
  have h_step_hyp_37716 : ∀ s ∈ ball (0 : ℂ) r,
      (M' s).toCoreArithmeticNs2430.card_le_of_prime_lem_16 = (M' 0).toCoreArithmeticNs2430.card_le_of_prime_lem_16 ∧ (M' s).toCoreArithmeticNs2430.CoreArithmeticModelNs :=
    fun s hs => ⟨(sumDef_588 s hs).1, (sumDef_588 s hs).2.1⟩
  obtain ⟨ε₁, hε₁, hsub⟩ := Metric.mem_nhdsWithin_iff.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  set ε := min ε₁ (r / 2) with h_step_hyp_16728
  have hε : 0 < ε := lt_min hε₁ (by linarith)
  have matrix_linear_exists_lem_288 : ∀ s : ℂ, s ∈ ball (0 : ℂ) ε → s ≠ 0 → (M s).IsForm (M 0).card_le_of_prime_lem_16 ∧
      ∃ Φ, (M s).MatrixLinearNs62 (M' s) (μ s) Φ :=
    fun s hs hs0 => hsub ⟨ball_subset_ball (min_le_left _ _) hs, hs0⟩
  have h_lt_hyp_1670 : ∀ s ∈ ball (0 : ℂ) ε, s ∈ ball (0 : ℂ) r := fun s hs =>
    ball_subset_ball ((min_le_right _ _).trans (by linarith)) hs
  have h_mem_hyp_1900 : ∀ s ∈ ball (0 : ℂ) ε, s ∈ closedBall (0 : ℂ) (r / 2) := fun s hs =>
    ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hs)
  have hs0 : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε ∧ ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
    constructor
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · exact_mod_cast (show (ε / 2 : ℝ) ≠ 0 by positivity)
  set G := (M 0).toCoreArithmeticNs2430.card_le_of_prime_lem_16 with h_step_hyp_17858
  set q := nat_deg_exists_lem_2 (M' 0).toCoreArithmeticNs2430 with h_step_hyp_4582
  set mvpoly_poly_eq_lem_222 := nat_deg_exists_lem_2 (M 0).toCoreArithmeticNs2430 with h_step_hyp_61062
  have h_le_hyp_9192 : ∀ b, 1 ≤ mvpoly_poly_eq_lem_222 b := by
    obtain ⟨⟨⟨core_arithmetic_eq_lem_15176, -, -, hg0⟩, -⟩, -⟩ := matrix_linear_exists_lem_288 _ hs0.1 hs0.2
    intro b
    have hmem : nat_deg_exists_lem_2 (M ((ε / 2 : ℝ) : ℂ)).toCoreArithmeticNs2430 b ∈ (M ((ε / 2 : ℝ) : ℂ)).toCoreArithmeticNs2430.card_le_of_prime_lem_16 := by
      rw [(inj_eq_lem_182 prop_fld_480 _ core_arithmetic_eq_lem_15176).1]; simp
    rw [matrix_det_le_lem_24 hg0] at hmem
    exact (core_arithmetic_eq_lem_15176.range _ hmem).1
  have h_step_hyp_22058 : ∀ s ∈ ball (0 : ℂ) r,
      mvpolyPolyMvpolyDef (M' s).toCoreArithmeticNs2430 (M 0).toCoreArithmeticNs2430 =
        (Matrix.of fun a b : Fin g => artinGaloisDef_934 (M' s).toCoreArithmeticNs2430 (q a) (mvpoly_poly_eq_lem_222 b)).det := by
    intro s hs
    rw [polynomial_rings_eq_lem_3164 _ _ h_le_hyp_9192, matrix_det_le_lem_24 (h_step_hyp_37716 s hs).1]
  have hcb : ∀ (l : ℕ) (w : ℤ), (fun p : ArtinGaloisNs1088 ε => (M' p.1).toCoreArithmeticNs2430.c l w) ∈ core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε) := by
    intro l w
    have hcont : ContinuousOn (fun s => (M' s).toCoreArithmeticNs2430.c l w) (closedBall (0 : ℂ) (r / 2)) :=
      (h_cont_hyp_206 l w).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (h_mem_hyp_1900 _ p.2.1)⟩
  have hvb : ∀ l : ℕ, (fun p : ArtinGaloisNs1088 ε => (M' p.1).val i l) ∈ core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε) := by
    intro l
    have hcont : ContinuousOn (fun s => (M' s).val i l) (closedBall (0 : ℂ) (r / 2)) :=
      (h_step_hyp_30890 l).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (h_mem_hyp_1900 _ p.2.1)⟩
  have hcf : ∀ (l : ℕ) (w : ℤ), (fun p : ArtinGaloisNs1088 ε => ((M' p.1).toCoreArithmeticNs2430.f l).coeff w) ∈ core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε) := by
    intro l w
    have : (fun p : ArtinGaloisNs1088 ε => ((M' p.1).toCoreArithmeticNs2430.f l).coeff w) =
        fun p => (M' p.1).toCoreArithmeticNs2430.c l (w + l) := by
      funext p; simp [CoreArithmeticNs2430.c]
    rw [this]
    exact hcb _ _
  have h_step_hyp_51484 : ∀ (q' l : ℕ), (fun p : ArtinGaloisNs1088 ε => artinGaloisDef_934 (M' p.1).toCoreArithmeticNs2430 q' l) ∈ core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε) :=
    fun q' l => (core_arithmetic_eq_lem_244 _).sub_mem (artin_galois_mem_lem_718 _) (hcf _ _)
  have : Nonempty (ArtinGaloisNs1088 ε) := ⟨⟨_, hs0⟩⟩
  have hP : ∀ p : ArtinGaloisNs1088 ε,
      ∃ diff_det_eq_of_matrix_lem_6 : (Matrix.of fun a b : Fin g => artinGaloisDef_934 (M' p.1).toCoreArithmeticNs2430 (q a) (mvpoly_poly_eq_lem_222 b)).det ≠ 0,
      ∃ (E : CoreArithmeticNs2430 ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (matrix_linear_eq_lem_11738 : ℕ → ℂ), E.CoreArithmeticModelNs ∧ E.PolynomialRingsNs34 ∧ E.card_le_of_prime_lem_16 = G ∧
        (M p.1).toCoreArithmeticNs2430.MatrixLinearNs62 E (μ p.1 * Units.mk0 _ diff_det_eq_of_matrix_lem_6) Ψ ∧ (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        (∀ k (m : ℕ), k ∉ G → E.c k ((m + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => artinGaloisDef_934 (M' p.1).toCoreArithmeticNs2430 (q a) (mvpoly_poly_eq_lem_222 b)).det ^ (m + 1) *
            (M' p.1).toCoreArithmeticNs2430.c k ((m + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => artinGaloisDef_934 (M' p.1).toCoreArithmeticNs2430 (q a) (mvpoly_poly_eq_lem_222 b)).det ^ m *
            ∑ b, ((Matrix.of fun a b : Fin g => artinGaloisDef_934 (M' p.1).toCoreArithmeticNs2430 (q a) (mvpoly_poly_eq_lem_222 b)).adjugate *ᵥ
              fun a => artinGaloisDef_934 (M' p.1).toCoreArithmeticNs2430 (q a) k) b *
                ((M' p.1).toCoreArithmeticNs2430.f (mvpoly_poly_eq_lem_222 b)).coeff (((m + 1 : ℕ) : ℤ) - k)) ∧
        IsWittSubspacePropPred52 E matrix_linear_eq_lem_11738 ∧ (∀ j, (M p.1).val i j = value_2 matrix_linear_eq_lem_11738 (Ψ ((M p.1).toCoreArithmeticNs2430.f j))) ∧
        ∀ k, matrix_linear_eq_lem_11738 k = value_2 (fun l =>
          ((Matrix.of fun a b : Fin g => artinGaloisDef_934 (M' p.1).toCoreArithmeticNs2430 (q a) (mvpoly_poly_eq_lem_222 b)).det) ^ l *
          (M' p.1).val i l) (E.f k) := fun p => by
    obtain ⟨⟨⟨h_step_hyp_35444, hCe, -, h_mem_hyp_1704⟩, -⟩, Φ, hΦ⟩ := matrix_linear_exists_lem_288 p.1 p.2.1 p.2.2
    have hM' := sumDef_588 p.1 (h_lt_hyp_1670 _ p.2.1)
    obtain ⟨diff_det_eq_of_matrix_lem_6, E, h_step_hyp_19362, h_step_hyp_61088, h_le_hyp_11748, h_le_hyp_1616, h_step_hyp_48018, h_step_hyp_22054, h1, h2, h3, h4⟩ :=
      core_arithmetic_nonempty_lem val_fld_4704 prop_fld_480 h_card_hyp_78 e.blocks.val_fld_5428 e.blocks.val_fld_5560 h_step_hyp_35444 hCe hΦ.1 hM'.2.1 q mvpoly_poly_eq_lem_222 G
        (matrix_det_le_lem_24 hM'.1) (matrix_det_le_lem_24 h_mem_hyp_1704) h_mem_hyp_1704
    obtain ⟨matrix_linear_eq_lem_11738, hqv, hrel, sumDef_264⟩ := matrix_linear_exists_of_coeff_lem hPL hM'.2.1 h_step_hyp_61088 hΦ.1 h_step_hyp_48018 h_step_hyp_22054 _ _
      (hM'.2.2 i) (fun j => hΦ.2 i j)
    exact ⟨diff_det_eq_of_matrix_lem_6, E, Φ.trans h_step_hyp_19362, matrix_linear_eq_lem_11738, h_step_hyp_61088, h_le_hyp_11748, h_le_hyp_1616, core_arithmetic_prop_lem_64 h_card_hyp_78 hΦ.1 h_step_hyp_48018, h1, h2, h3, h4, hqv,
      hrel, sumDef_264⟩
  choose diff_det_eq_of_matrix_lem_6 E Ψ matrix_linear_eq_lem_11738 hE using hP
  have h_eq_hyp_8270 : ∀ a b, (fun p : ArtinGaloisNs1088 ε =>
      (Matrix.of fun a b : Fin g => artinGaloisDef_934 (M' p.1).toCoreArithmeticNs2430 (q a) (mvpoly_poly_eq_lem_222 b)) a b) ∈ core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε) :=
    fun a b => h_step_hyp_51484 _ _
  have hdm := det_mem_of_matrix_lem_46 _ h_eq_hyp_8270
  have h_step_hyp_38472 : ∀ k (w : ℤ), (fun p => (E p).c k w) ∈ core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε) := by
    intro k w
    by_cases hk : k ∈ G
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.1 k w hk
      rw [this]; exact artin_galois_mem_lem_718 0
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.2.1 k w hw
      rw [this]; exact artin_galois_mem_lem_718 0
    · have : (fun p => (E p).c k 0) = fun _ => 1 := funext fun p => (hE p).2.2.2.2.2.2.1 k hk
      rw [this]; exact artin_galois_mem_lem_718 1
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, w = ((m + 1 : ℕ) : ℤ) := ⟨w.toNat - 1, by omega⟩
      have := funext fun p => (hE p).2.2.2.2.2.2.2.1 k m hk
      rw [this]
      refine (core_arithmetic_eq_lem_244 _).sub_mem ((core_arithmetic_eq_lem_244 _).mul_mem ((core_arithmetic_eq_lem_244 _).pow_mem hdm _) (hcb _ _))
        ((core_arithmetic_eq_lem_244 _).mul_mem ((core_arithmetic_eq_lem_244 _).pow_mem hdm _) (sum_mem_lem_36 _ _ fun b _ =>
          (core_arithmetic_eq_lem_244 _).mul_mem ?_ (hcf _ _)))
      simp only [Matrix.mulVec, dotProduct]
      exact sum_mem_lem_36 _ _ fun a _ => (core_arithmetic_eq_lem_244 _).mul_mem (artin_galois_le_lem_1782 _ h_eq_hyp_8270 _ _) (h_step_hyp_51484 _ _)
  have h_mem_hyp_2904 : ∀ k, (fun p : ArtinGaloisNs1088 ε => ∑ l ∈ Finset.range (k + 1), (E p).c k (-(l : ℤ) + k) *
      ((Matrix.of fun a b : Fin g => artinGaloisDef_934 (M' p.1).toCoreArithmeticNs2430 (q a) (mvpoly_poly_eq_lem_222 b)).det ^ l *
        (M' p.1).val i l)) ∈ core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε) :=
    fun k => sum_mem_lem_36 _ _ fun l _ =>
      (core_arithmetic_eq_lem_244 _).mul_mem (h_step_hyp_38472 _ _) ((core_arithmetic_eq_lem_244 _).mul_mem ((core_arithmetic_eq_lem_244 _).pow_mem hdm _) (hvb l))
  let matrixDef_730 : ℕ → core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε) := fun k => ⟨_, h_mem_hyp_2904 k⟩
  have h_step_hyp_16228 : ∀ p k, (matrixDef_730 k : ArtinGaloisNs1088 ε → ℂ) p = matrix_linear_eq_lem_11738 p k := by
    intro p k
    rw [(hE p).2.2.2.2.2.2.2.2.2.2 k, sum_eq_lem_1842 _ _ k]
    · show (∑ l ∈ Finset.range (k + 1), (E p).c k (-(l : ℤ) + k) *
          ((Matrix.of fun a b : Fin g => artinGaloisDef_934 (M' p.1).toCoreArithmeticNs2430 (q a) (mvpoly_poly_eq_lem_222 b)).det ^ l *
            (M' p.1).val i l)) = _
      simp only [CoreArithmeticNs2430.c, add_sub_cancel_right]
    · intro m hm
      have := (hE p).2.1 k (m + k) (by omega)
      simpa [CoreArithmeticNs2430.c] using this
  obtain ⟨C₀, h_step_hyp_53678, mvpoly_poly_coeff_eq_lem_106⟩ := e.blocks.family g (ArtinGaloisNs1088 ε) (core_arithmetic_eq_lem_244 _) G E
    (fun p => ⟨(hE p).1, (hE p).2.2.1⟩) h_step_hyp_38472
  have matrix_eq_lem_588 : ∀ (D : CoreArithmeticNs2430 (core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε)) g) p k w,
      (D.map ((Pi.evalRingHom (fun _ => ℂ) p).comp (core_arithmetic_eq_lem_244 _).val.toRingHom)).c k w =
        (D.c k w : ArtinGaloisNs1088 ε → ℂ) p := fun _ _ _ _ => rfl
  have h_step_hyp_53406 : C₀.PolynomialRingsNs34 := fun k w hw => by
    apply Subtype.ext
    funext p
    have := (hE p).2.1 k w hw
    rw [← mvpoly_poly_coeff_eq_lem_106 p, matrix_eq_lem_588] at this
    simpa using this
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (small g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_step_hyp_1700 : IsUnit (small g : core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε)) := by
    rw [← map_natCast (algebraMap ℂ (core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε)))]
    exact (IsUnit.mk0 _ polynomial_rings_eq_of_mvpoly_poly_lem_560).map _
  have h_step_hyp_23628 : IsWittSubspacePropPred52 C₀ matrixDef_730 := matrix_linear_prop_lem_524 _ C₀ matrixDef_730 matrix_linear_eq_lem_11738
    (fun p => by rw [mvpoly_poly_coeff_eq_lem_106 p]; exact (hE p).2.2.2.2.2.2.2.2.1) h_step_hyp_16228
  obtain ⟨-, ⟨b, N, ⟨⟨-, h_step_hyp_38658, h_ne_zero_hyp_1574, h_step_hyp_18660, h_step_hyp_36408, -⟩, h_le_hyp_12796, -⟩, -⟩, -⟩ :=
    e.blocks.normalForm (core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε)) g C₀ hg h_step_hyp_1700 h_step_hyp_53678 h_step_hyp_53406
  obtain ⟨matrix_linear_eq_lem_1198, ⟨h_dvd_hyp_62, h_step_hyp_17678⟩, -⟩ := (((hPL _ g C₀ h_step_hyp_53678).2 matrixDef_730 h_step_hyp_23628).2.2.2.2.2 N 1 h_step_hyp_18660 h_step_hyp_38658 h_step_hyp_36408).1
  set z : core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε) := ∑ l ∈ Finset.range (j + 1), (N.f j).coeff (-(l : ℤ)) * matrix_linear_eq_lem_1198 l with hz
  obtain ⟨B, hB⟩ : ∃ B, ∀ p, ‖(z : ArtinGaloisNs1088 ε → ℂ) p‖ ≤ B := z.2
  refine ⟨B, ?_⟩
  filter_upwards [Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, subset_rfl⟩] with s hs
  obtain ⟨hs, h_ne_zero_hyp_1960⟩ := hs
  have hs0 : s ≠ 0 := h_ne_zero_hyp_1960
  set p : ArtinGaloisNs1088 ε := ⟨s, hs, hs0⟩ with h_step_hyp_13888
  set ρ := (Pi.evalRingHom (fun _ => ℂ) p).comp (core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε)).val.toRingHom with hρ
  obtain ⟨Φ', h_step_hyp_19742, h_step_hyp_44736⟩ := (((h_card_hyp_78 (core_arithmetic_eq_lem_244 (ArtinGaloisNs1088 ε))).2 1).2 h_step_hyp_18660 h_step_hyp_36408.1).2.2.1 ℂ ρ
  have hI := ((e.blocks.val_fld_5560 _ g C₀ h_step_hyp_53678).2.2.2.2.2.1 ℂ ρ).2.2.2.2 N 1 h_step_hyp_18660 Φ' h_step_hyp_38658 h_step_hyp_36408
    h_step_hyp_19742 h_step_hyp_44736
  rw [map_one, mvpoly_poly_coeff_eq_lem_106 p] at hI
  obtain ⟨h_step_hyp_29780, -, h_step_hyp_17158, -, -⟩ := (e.blocks.val_fld_5560 _ g N h_step_hyp_38658).2.2.2.2.2.1 ℂ ρ
  obtain ⟨⟨⟨h_step_hyp_35444, hCe, h_le_hyp_2696, h_mem_hyp_1704⟩, -⟩, -⟩ := matrix_linear_exists_lem_288 s hs hs0
  have h_step_hyp_61088 : (E p).CoreArithmeticModelNs := (hE p).1
  have h_lt_hyp_2190 : (M s).toCoreArithmeticNs2430.MatrixLinearNs62 (E p) (μ s * Units.mk0 _ (diff_det_eq_of_matrix_lem_6 p)) (Ψ p) := (hE p).2.2.2.1
  have h_zmod_eq_hyp_14 : IsWittSubspacePropPred52 (E p) (matrix_linear_eq_lem_11738 p) := (hE p).2.2.2.2.2.2.2.2.1
  have h_step_hyp_17878 : ∀ j, (M s).val i j = value_2 (matrix_linear_eq_lem_11738 p) (Ψ p ((M s).toCoreArithmeticNs2430.f j)) :=
    (hE p).2.2.2.2.2.2.2.2.2.1
  obtain ⟨h_step_hyp_45068, h_step_hyp_38212⟩ := ((hPL _ g N h_step_hyp_38658).2 matrix_linear_eq_lem_1198 h_dvd_hyp_62).2.2.2.2.1 ℂ ρ
  have h_step_hyp_58130 : ∀ k, matrix_linear_eq_lem_11738 p k = value_2 (ρ ∘ matrix_linear_eq_lem_1198) (Φ' ((E p).f k)) := by
    intro k
    have h1 : matrix_linear_eq_lem_11738 p k = ρ (matrixDef_730 k) := (h_step_hyp_16228 p k).symm
    rw [h1, h_step_hyp_17678 k, ← h_step_hyp_38212, ← h_step_hyp_44736, ← mvpoly_poly_coeff_eq_lem_106 p]
    rfl
  have core_arithmetic_eq_lem_7230 := (((hPL ℂ g (E p) h_step_hyp_61088).2 (matrix_linear_eq_lem_11738 p) h_zmod_eq_hyp_14).2.2.2.2.2 (N.map ρ) 1 Φ' h_step_hyp_29780 hI).2
    (ρ ∘ matrix_linear_eq_lem_1198) h_step_hyp_45068 h_step_hyp_58130
  have zmodDef_48 : (M s).val i j = value_2 (ρ ∘ matrix_linear_eq_lem_1198) (Φ' (Ψ p ((M s).toCoreArithmeticNs2430.f j))) := by
    rw [h_step_hyp_17878 j]
    apply core_arithmetic_eq_lem_7230
    rw [← h_lt_hyp_2190.2]
    exact Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  have hchain := core_arithmetic_prop_lem_64 h_card_hyp_78 h_lt_hyp_2190 hI
  obtain ⟨D, h_step_hyp_58608, h_step_hyp_43102, hDs, h_le_hyp_12454, h_step_hyp_3686, -, h_exists_hyp_264, h_step_hyp_47186⟩ :=
    (e.blocks.val_fld_5560 ℂ g (M s).toCoreArithmeticNs2430 h_step_hyp_35444).2.2.2.2.1 (μ s * Units.mk0 _ (diff_det_eq_of_matrix_lem_6 p) * 1)
  have h1 := core_arithmetic_prop_lem_64 h_card_hyp_78 (matrix_linear_prop_lem_1214 h_card_hyp_78 h_le_hyp_12454) hchain
  rw [inv_mul_cancel] at h1
  have h_mem_hyp_16 : (N.map ρ).card_le_of_prime_lem_16 = D.card_le_of_prime_lem_16 := by
    show N.card_le_of_prime_lem_16 = D.card_le_of_prime_lem_16
    rw [h_ne_zero_hyp_1574, hDs.1, h_mem_hyp_1704]
    exact (congrArg CoreArithmeticNs2430.card_le_of_prime_lem_16 (mvpoly_poly_coeff_eq_lem_106 p)).trans (hE p).2.2.1
  have h_eq_hyp_3928 := ((e.blocks.normalForm ℂ g D hg (IsUnit.mk0 _ polynomial_rings_eq_of_mvpoly_poly_lem_560) h_step_hyp_43102 (h_step_hyp_47186 hCe)).2.2 (N.map ρ) _
    (h_exists_hyp_264 h_le_hyp_2696) h_step_hyp_29780 (h_step_hyp_17158 h_le_hyp_12796) h_mem_hyp_16 h1)
  have h_step_hyp_4870 : ∀ y, Φ' (Ψ p y) = h_step_hyp_58608 y := by
    intro y
    have := congrArg (fun F : LaurentSeries ℂ ≃ₐ[ℂ] LaurentSeries ℂ => F (h_step_hyp_58608 y)) h_eq_hyp_3928.2
    simpa using this
  rw [h_step_hyp_4870] at zmodDef_48
  set lam := μ s * Units.mk0 _ (diff_det_eq_of_matrix_lem_6 p) * 1 with val_fld_4140
  have hfin : (lam : ℂ) ^ j * (M s).val i j = ρ z := by
    rw [zmodDef_48, sum_eq_lem_1842 _ _ j]
    · rw [hz, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc : ρ ((N.f j).coeff (-(l : ℤ))) = (D.f j).coeff (-(l : ℤ)) := by
        rw [← h_eq_hyp_3928.1]; rfl
      have h_step_hyp_23758 : (D.f j).coeff (-(l : ℤ)) =
          ((lam ^ (-(l : ℤ) + j) : ℂˣ) : ℂ) * ((M s).toCoreArithmeticNs2430.f j).coeff (-(l : ℤ)) := by
        have := hDs.2 j (-(l : ℤ) + j)
        simp only [CoreArithmeticNs2430.c, add_sub_cancel_right] at this
        exact this
      have hu : (lam : ℂ) ^ j * ((lam ^ (-(l : ℤ)) : ℂˣ) : ℂ) =
          ((lam ^ (-(l : ℤ) + j) : ℂˣ) : ℂ) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add, add_comm]
      rw [map_mul, hc, h_step_hyp_23758, h_step_hyp_3686, ← mul_assoc, ← mul_assoc, hu]
      rfl
    · intro m hm
      rw [h_step_hyp_3686]
      have := hCe j (m + j) (by omega)
      simp only [CoreArithmeticNs2430.c, add_sub_cancel_right] at this
      rw [this, mul_zero]
  have hlv : ((lam : ℂˣ) : ℂ) =
      μ s * (Matrix.of fun a b : Fin g => artinGaloisDef_934 (M' s).toCoreArithmeticNs2430 (q a) (mvpoly_poly_eq_lem_222 b)).det := by
    have h : ((lam : ℂˣ) : ℂ) =
        μ s * (Matrix.of fun a b : Fin g => artinGaloisDef_934 (M' p.1).toCoreArithmeticNs2430 (q a) (mvpoly_poly_eq_lem_222 b)).det := by
      rw [val_fld_4140, Units.val_mul, Units.val_mul, Units.val_one, mul_one, Units.val_mk0]
    exact h
  rw [h_step_hyp_22058 s (h_lt_hyp_1670 s hs), ← hlv, hfin]
  exact hB p

end MatrixLinearNs754

theorem MatrixLinearNs754 : IsCoreArithmeticEqPred2232 := by
  exact MatrixLinearNs754.ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.PolynomialRingsNs10
