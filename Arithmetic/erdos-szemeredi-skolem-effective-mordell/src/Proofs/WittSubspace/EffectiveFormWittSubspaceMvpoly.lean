module
public import Proofs.WittSubspace.EffectiveFormMvpolyPolyPred106

public section

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [support_one] using Nat.one_le_two_pow⟩

private theorem witt_subspace_le_lem_286 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem discr_abs_le_lem_10 (F : Type) [Field F] [NumberField F] : 0 ≤ discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discrLogAbsDef_6
  linarith

private theorem witt_subspace_iff_of_mvpoly_poly_lem_6 {F ι : Type} [Field F] [NumberField F] (x : ι → 𝓞 F)
    (q : MvPolynomial ι ℤ) : aeval (fun l ↦ (x l : F)) q = 0 ↔ aeval x q = 0 := by
  rw [show (fun l ↦ (x l : F)) = algebraMap (𝓞 F) F ∘ x from rfl, aeval_algebraMap_apply]
  exact map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)

private theorem ideal_prop_of_mvpoly_poly_lem_14 {ι R : Type} [CommRing R] {S : Set (MvPolynomial ι ℤ)} {x : ι → R}
    (h : IsWittMvpolyPolyEqZeroPred2 S x) : Arithmetic2.CurveReduction.IsInfPlaceFinPlaceMvpolyEqZeroPred (Ideal.span S) x := fun _ hq ↦
  RingHom.mem_ker.mp (Ideal.span_le.mpr (fun q hq ↦ RingHom.mem_ker.mpr (h q hq)) hq)

theorem witt_subspace_eq_lem_2630 : IsWittSubspaceEqPred1082 := by
  classical
  intro _ G G' hL proj artin_galois_eq_lem_7100 diag ι ι' _ _ S u g hcard hS F _ _ hF J γ x t τ matrix_eq_zero_lem_168 witt_subspace_eq_zero_lem_174 hh hγ hM
  have hG := hL.1
  have coreArithmeticDef_2274 : id ≤ G := fun b ↦ (Nat.le_add_right b b).trans (witt_subspace_le_lem_286 hG b)
  have hle : ∀ n, g ≤ G^[n] g := fun n ↦ Function.id_le_iterate_of_id_le coreArithmeticDef_2274 n g
  have hg0 : 0 < g := (Fintype.card_pos_iff.mpr ⟨u⟩).trans_le (by omega)
  have h_card_le_hyp_198 : card ι + card (ι ⊕ ι') ≤ G g := by
    rw [Fintype.card_sum]; exact le_trans (by omega) (witt_subspace_le_lem_286 hG g)
  obtain ⟨S', D', hS', hD', hzero', hne', lift⟩ := proj ι (ι ⊕ ι') Sum.inl F (G g) S 1 _ h_card_le_hyp_198
    (fun q hq ↦ witt_subspace_prop_of_mvpoly_poly_lem_190 (hle 1) (hS q hq)) (mvpoly_poly_eq_lem_34 _) witt_subspace_eq_zero_lem_174 (by simp)
  obtain ⟨𝒟, hsize, h_step_hyp_13034⟩ := artin_galois_eq_lem_7100 ι F (G (G g)) S' D' (fun l ↦ (x l : F))
    (le_trans (by omega) (hle 2)) hS' hD' hzero' hne'
  have hG' : (G (G (G (G g))) : ℝ) ≤ G' g := by
    exact_mod_cast (Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (by norm_num : 4 ≤ 99) g).trans (hL.2 g)
  have hD0 := discr_abs_le_lem_10 F
  have h_lt_hyp_1466 : 0 ≤ J := (mul_nonneg (Nat.cast_nonneg _) hD0).trans matrix_eq_zero_lem_168
  have hg3 : (g : ℝ) ≤ G (G (G g)) := by exact_mod_cast hle 3
  have h_step_hyp_6248 : IsMvpolyPolyPropPred106 (Set.range 𝒟.rel) 𝒟.E u (G (G (G g))) τ γ := by
    have up : ∀ (p : ℕ) [Fact p.Prime] (y : ArtinGaloisNs1088 p ι (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)),
        IsWittMvpolyPropPred (Set.range 𝒟.rel) 𝒟.E y → ∃ z : ArtinGaloisNs1088 p (ι ⊕ ι') (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p),
          Arithmetic2.CurveReduction.IsInfPlaceFinPlaceMvpolyEqZeroPred (Ideal.span S) z ∧ z ∘ Sum.inl = y := by
      intro p _ y hy
      have hE : aeval y 𝒟.E ≠ 0 := fun h ↦ hy.2 (by rw [h, WittVector.zero_coeff])
      have h_step_hyp_13630 : (aeval y D').coeff 0 ≠ 0 := by
        obtain ⟨c, hc⟩ := h_step_hyp_13034.dvd
        intro h
        apply hy.2
        rw [hc, map_mul, WittVector.mul_coeff_zero, h, zero_mul]
      obtain ⟨z, hz, rfl⟩ := lift p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) y ⟨h_step_hyp_13034.inside _ y hy.1 hE, h_step_hyp_13630⟩
      exact ⟨z, ideal_prop_of_mvpoly_poly_lem_14 hz.1, rfl⟩
    intro p _ hp y hy
    obtain ⟨z, hz, rfl⟩ := up p y hy
    have hgp : g < p := (hle 3).trans_lt hp
    obtain ⟨P, R, h_mem_hyp_1184, hP, hR, hP0, hPR⟩ := hM p hgp z hz
    have mono : ∀ Q, Q ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 g →
        Q ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 (G (G (G g))) :=
      fun _ hQ ↦ supp_iff_lem_50.2 fun a ha ↦ (supp_iff_lem_50.1 hQ a ha).trans hg3
    refine ⟨P, R, h_mem_hyp_1184, mono P hP, mono R hR, hP0, fun y' hy' ↦ ?_⟩
    obtain ⟨z', hz', rfl⟩ := up p y' hy'
    exact hPR z' hz'
  have key := diag ι 𝒟 u _ hsize F (hF.trans (by exact_mod_cast hle 3)) J γ x τ
    ((mul_le_mul_of_nonneg_right hG' hD0).trans matrix_eq_zero_lem_168)
    (fun q hq ↦ (witt_subspace_iff_of_mvpoly_poly_lem_6 x q).1 (h_step_hyp_13034.zero q hq))
    (fun h ↦ h_step_hyp_13034.ne_zero ((witt_subspace_iff_of_mvpoly_poly_lem_6 x _).2 h))
    (fun l ↦ ⟨(hh l).1, (hh l).2.trans hg3⟩) hγ h_step_hyp_6248
  refine key.trans_le (mul_le_mul_of_nonneg_right ?_ h_lt_hyp_1466)
  gcongr

end Arithmetic2.CurveReduction.EffectiveForm
