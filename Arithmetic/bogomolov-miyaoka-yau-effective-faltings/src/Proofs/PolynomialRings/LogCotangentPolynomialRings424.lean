module
public import Proofs.MatrixLinear.LogCotangentMatrixLinearExists

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PolynomialRingsNs450
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem polynomial_rings_prop_lem_424 {T : PolynomialRingsNs1094 ρ} {t : ℕ} (E : PolynomialRingsNs1118 T t) {B : Type} [CommRing B]
    [Algebra k B] (P : E.ArtinGaloisNs1088 B)
    (diff_det_eq_of_matrix_lem_6 : ∀ b : B, (∀ (L : Type) [Field L] [Algebra k L] (ψ : B →ₐ[k] L), E.proj (E.map ψ P) = 0 →
      ψ b = 0) → b = 0)
    (h : B) [Nontrivial (Localization.Away h)] {j : Fin (r + 1)} {z : Fin (r + 1) → Localization.Away h}
    (hz : T.ArtinGaloisNs1958 (E.proj (E.map (IsScalarTower.toAlgHom k B (Localization.Away h)) P)) j z) :
    ∃ v : Fin t → (Localization.Away h)ˣ,
      E.map (IsScalarTower.toAlgHom k B (Localization.Away h)) P = E.convexMeasureDef_208 (.ofMul v) := by
  set ι := IsScalarTower.toAlgHom k B (Localization.Away h)
  have h_step_hyp_18522 : ∀ (L : Type) [Field L] [Algebra k L] (ψ : Localization.Away h →ₐ[k] L),
      E.proj (E.map (ψ.comp ι) P) = 0 → T.ArtinGaloisNs1958 (0 : T.ArtinGaloisNs1088 L) j fun l => ψ (z l) := by
    intro L _ _ ψ hψ
    have h1 := T.abelian_heights_iff_lem_144 ψ hz
    rwa [← E.proj_map, E.map_map, hψ] at h1
  have hlift : ∀ (L : Type) [Field L] [Algebra k L] (ψ : B →ₐ[k] L), ψ h ≠ 0 →
      ∃ ψ' : Localization.Away h →ₐ[k] L, ψ'.comp ι = ψ := by
    intro L _ _ ψ hh
    exact ⟨IsLocalization.Away.liftAlgHom (S := Localization.Away h) h (f := ψ) (isUnit_iff_ne_zero.2 hh),
      AlgHom.ext fun b => by simp [ι, IsLocalization.Away.lift_eq]⟩
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
    intro h0
    have : (0 : B) ∈ Submonoid.powers h := ⟨1, by simp [h0]⟩
    exact not_subsingleton _ (IsLocalization.subsingleton (S := Localization.Away h) this)
  obtain ⟨L, _, _, ψ, hψ, h_integrable_hyp_106⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ψ : B →ₐ[k] L),
      E.proj (E.map ψ P) = 0 ∧ ψ h ≠ 0 :=
    by_contra fun hno => infPlaceFinPlaceDiscrDef (diff_det_eq_of_matrix_lem_6 h fun L _ _ ψ hψ => by_contra fun coeff_ne_zero_of_val_lem =>
      hno ⟨L, inferInstance, inferInstance, ψ, hψ, coeff_ne_zero_of_val_lem⟩)
  obtain ⟨ψ', hψ'⟩ := hlift L ψ h_integrable_hyp_106
  have h_mem_hyp_3320 := h_step_hyp_18522 L ψ' (by rw [hψ']; exact hψ)
  have hj : T.IsChart j := T.schemes_curves_mem_lem_198 h_mem_hyp_3320
  obtain ⟨j₀, e, he⟩ := T.cover (0 : T.ArtinGaloisNs1088 k)
  have h_step_hyp_62094 : e j ≠ 0 := by
    intro h_step_hyp_62094
    have h_mem_hyp_3708 := T.abelian_heights_iff_lem_144 (Algebra.ofId k L) he
    rw [map_zero] at h_mem_hyp_3708
    have h2 := congrFun (T.prop_fld_2234 h_mem_hyp_3708 h_mem_hyp_3320) j₀
    have h3 := (T.matrix_linear_iff_lem_538 h_mem_hyp_3708).1
    simp only [Algebra.ofId_apply, h_step_hyp_62094, map_zero, Pi.smul_apply, smul_eq_mul, zero_mul] at h2 h3
    rw [h2] at h3
    exact zero_ne_one h3
  have matrix_linear_eq_zero_lem_1192 : T.ArtinGaloisNs1958 (0 : T.ArtinGaloisNs1088 k) j ((e j)⁻¹ • e) := T.smul hj he (inv_mul_cancel₀ h_step_hyp_62094)
  have h_log_height_finrank_le_hyp : ∀ l, z l = algebraMap k _ (((e j)⁻¹ • e) l) := by
    intro l
    obtain ⟨⟨a, ⟨_, N, rfl⟩⟩, ha⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers h) (z l - algebraMap k _ (((e j)⁻¹ • e) l))
    dsimp only at ha
    have h_mem_hyp_2864 : a * h = 0 := diff_det_eq_of_matrix_lem_6 _ fun L _ _ ψ hψ => by
      by_cases h_integrable_hyp_106 : ψ h = 0
      · rw [map_mul, h_integrable_hyp_106, mul_zero]
      obtain ⟨ψ', hψ'⟩ := hlift L ψ h_integrable_hyp_106
      have h_mem_hyp_3708 := T.abelian_heights_iff_lem_144 (Algebra.ofId k L) matrix_linear_eq_zero_lem_1192
      rw [map_zero] at h_mem_hyp_3708
      have h2 := congrFun (T.prop_fld_2234 (h_step_hyp_18522 L ψ' (by rw [hψ']; exact hψ)) h_mem_hyp_3708) l
      rw [(T.matrix_linear_iff_lem_538 hz).1, map_one, one_smul] at h2
      have h3 : ψ' (IsLocalization.mk' (Localization.Away h) a (⟨h ^ N, N, rfl⟩ : Submonoid.powers h)) = 0 := by
        rw [ha, map_sub, h2, AlgHom.commutes, Algebra.ofId_apply, sub_self]
      have h4 := congrArg ψ' (IsLocalization.mk'_spec (Localization.Away h) a
        (⟨h ^ N, N, rfl⟩ : Submonoid.powers h))
      rw [map_mul, h3, zero_mul] at h4
      rw [map_mul, ← hψ', AlgHom.comp_apply]
      change ψ' (algebraMap B _ a) * _ = 0
      rw [← h4, zero_mul]
    rw [← sub_eq_zero, ← ha, IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨h, Submonoid.mem_powers h⟩, by rw [mul_comm]; exact h_mem_hyp_2864⟩
  have h_mem_hyp_1260 : T.ArtinGaloisNs1958 (0 : T.ArtinGaloisNs1088 (Localization.Away h)) j z := by
    have h1 := T.abelian_heights_iff_lem_144 (Algebra.ofId k (Localization.Away h)) matrix_linear_eq_zero_lem_1192
    rw [map_zero] at h1
    rwa [show z = fun l => Algebra.ofId k _ (((e j)⁻¹ • e) l) from funext fun l => by
      rw [h_log_height_finrank_le_hyp l, Algebra.ofId_apply]]
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (E.exact _).1 (T.ext hz h_mem_hyp_1260)
  exact ⟨Additive.toMul v, core_arithmetic_eq_lem_15176.symm⟩

theorem MvpolyPolyStruct190 {T : PolynomialRingsNs1094 ρ} {t : ℕ} (E : PolynomialRingsNs1118 T t) {r' : ℕ} {ι' : Type}
    {ρ' : ι' → MvPolynomial (Fin (r' + 1)) k} (T' : PolynomialRingsNs1094 ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], E.ArtinGaloisNs1088 R ≃+ T'.ArtinGaloisNs1088 R)
    (hφ : ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : E.ArtinGaloisNs1088 R),
      φ S (E.map f P) = T'.map f (φ R P)) :
    ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
      (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ (u : Fin t → Lˣ) (o : Fin (r' + 1)) (y : Fin (r' + 1) → L),
      T'.ArtinGaloisNs1958 (φ L (E.convexMeasureDef_208 (.ofMul u))) o y → (∀ l, y l ∈ O) → ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O := by
  classical
  suffices H : ∀ o, ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
      (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.ArtinGaloisNs1958 (φ L (E.convexMeasureDef_208 (.ofMul u))) o y → (∀ l, y l ∈ O) → ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O by
    choose T₀ hT₀ using H
    exact ⟨Finset.univ.biUnion T₀, fun L _ _ O hO u o y hy h_mem_hyp_2612 => hT₀ o L O
      (fun c hc => hO c (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, hc⟩)) u y hy h_mem_hyp_2612⟩
  intro o
  by_cases ho : T'.IsChart o
  swap
  · exact ⟨∅, fun L _ _ O _ u y hy => absurd (T'.schemes_curves_mem_lem_198 hy) ho⟩
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : Ideal (MvPolynomial (Fin (r' + 1)) k), ∀ p, p ∈ J ↔
      ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
        T'.ArtinGaloisNs1958 (φ L (E.convexMeasureDef_208 (.ofMul u))) o y → aeval y p = 0 :=
    ⟨{ carrier := {p | ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
          T'.ArtinGaloisNs1958 (φ L (E.convexMeasureDef_208 (.ofMul u))) o y → aeval y p = 0}
       add_mem' := fun ha hb L _ _ u y hy => by rw [map_add, ha L u y hy, hb L u y hy, add_zero]
       zero_mem' := fun L _ _ u y hy => map_zero _
       smul_mem' := fun c p hp L _ _ u y hy => by rw [smul_eq_mul, map_mul, hp L u y hy, mul_zero] },
      fun _ => Iff.rfl⟩
  let π : MvPolynomial (Fin (r' + 1)) k →ₐ[k] MvPolynomial (Fin (r' + 1)) k ⧸ J := Ideal.Quotient.mkₐ k J
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k J
  have h_step_hyp_43024 : ∀ p, aeval (fun l => π (X l)) p = π p := fun p => (DFunLike.congr_fun (aeval_unique π) p).symm
  have h_step_hyp_14332 : ∀ p, π p = 0 ↔ ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.ArtinGaloisNs1958 (φ L (E.convexMeasureDef_208 (.ofMul u))) o y → aeval y p = 0 := fun p => by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, matrix_eq_zero_lem_168]
  obtain ⟨PB, h_le_hyp_15198⟩ := T'.schemes_curves_exists_lem_120 (x := fun l => π (X l)) ho
    (by
      rw [← sub_eq_zero, ← map_one π, ← map_sub, h_step_hyp_14332]
      intro L _ _ u y hy
      simp [(T'.matrix_linear_iff_lem_538 hy).1])
    (fun i => by
      rw [h_step_hyp_43024, h_step_hyp_14332]
      intro L _ _ u y hy
      exact (T'.matrix_linear_iff_lem_538 hy).2 i)
  set P := (φ _).symm PB
  have hψ : ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.ArtinGaloisNs1958 (φ L (E.convexMeasureDef_208 (.ofMul u))) o y →
      ∃ ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L, (∀ p, ψ (π p) = aeval y p) ∧
        E.map ψ P = E.convexMeasureDef_208 (.ofMul u) := by
    intro L _ _ u y hy
    let ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L :=
      Ideal.Quotient.liftₐ J (aeval y) fun p hp => (matrix_eq_zero_lem_168 p).1 hp L u y hy
    have h_ne_zero_hyp_992 : ∀ p, ψ (π p) = aeval y p := fun p =>
      DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp J (aeval y) fun p hp => (matrix_eq_zero_lem_168 p).1 hp L u y hy) p
    refine ⟨ψ, h_ne_zero_hyp_992, (φ L).injective ?_⟩
    rw [hφ, show φ _ P = PB from (φ _).apply_symm_apply PB]
    have h1 := T'.abelian_heights_iff_lem_144 ψ h_le_hyp_15198
    rw [show (fun l => ψ (π (X l))) = y from funext fun l => by rw [h_ne_zero_hyp_992, aeval_X]] at h1
    exact T'.ext h1 hy
  have diff_det_eq_of_matrix_lem_6 : ∀ b : MvPolynomial (Fin (r' + 1)) k ⧸ J, (∀ (L : Type) [Field L] [Algebra k L]
      (ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L), E.proj (E.map ψ P) = 0 → ψ b = 0) → b = 0 := by
    intro b hb
    obtain ⟨p, rfl⟩ := hπ b
    rw [h_step_hyp_14332]
    intro L _ _ u y hy
    obtain ⟨ψ, h_ne_zero_hyp_992, h_mem_hyp_2264⟩ := hψ L u y hy
    rw [← h_ne_zero_hyp_992]
    exact hb L ψ (by rw [h_mem_hyp_2264]; exact (E.exact _).2 ⟨_, rfl⟩)
  obtain ⟨n, c, h, j, hch, hz⟩ := core_arithmetic_prop_lem_2340 T (E.proj P)
  choose z hz using hz
  have core_arithmetic_eq_lem_15176 : ∀ i, ∃ v : Fin t → (Localization.Away (h i))ˣ, Nontrivial (Localization.Away (h i)) →
      E.map (IsScalarTower.toAlgHom k _ (Localization.Away (h i))) P = E.convexMeasureDef_208 (.ofMul v) := by
    intro i
    by_cases hn : Nontrivial (Localization.Away (h i))
    · haveI := hn
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_prop_lem_424 E P diff_det_eq_of_matrix_lem_6 (h i) (by rw [E.proj_map]; exact hz i)
      exact ⟨v, fun _ => core_arithmetic_eq_lem_15176⟩
    · exact ⟨fun _ => 1, fun h' => absurd h' hn⟩
  choose v core_arithmetic_eq_lem_15176 using core_arithmetic_eq_lem_15176
  choose a ha using fun i m => mvpoly_poly_exists_of_coeff_lem (C := Localization.Away (h i)) (h i) ((v i m : Localization.Away (h i)))
  choose a' ha' using fun i m => mvpoly_poly_exists_of_coeff_lem (C := Localization.Away (h i)) (h i)
    (((v i m)⁻¹ : (Localization.Away (h i))ˣ) : Localization.Away (h i))
  obtain ⟨T₀, hT₀⟩ := matrix_linear_mem_of_mvpoly_poly_lem_26 π hπ (Finset.univ.image c ∪ Finset.univ.image h ∪
    Finset.univ.biUnion fun i => Finset.univ.image (a i) ∪ Finset.univ.image (a' i))
  refine ⟨T₀, fun L _ _ O hO u y hy h_mem_hyp_2612 m => ?_⟩
  obtain ⟨ψ, h_ne_zero_hyp_992, h_mem_hyp_2264⟩ := hψ L u y hy
  have hF := hT₀ L O hO ψ (fun l => by rw [h_ne_zero_hyp_992, aeval_X]; exact h_mem_hyp_2612 l)
  have hc : ∀ i, ψ (c i) ∈ O := fun i => hF _ (by simp)
  have hh : ∀ i, ψ (h i) ∈ O := fun i => hF _ (by simp)
  have hai : ∀ i m, ψ (a i m) ∈ O ∧ ψ (a' i m) ∈ O := fun i m =>
    ⟨hF _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)),
     hF _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩))⟩
  obtain ⟨i, matrix_linear_eq_zero_lem_1390, h_step_hyp_10958⟩ := matrix_linear_exists_of_sum_lem_2 O hc hh (by simpa using congrArg ψ hch)
  let ψ' : Localization.Away (h i) →ₐ[k] L :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (h i)) (h i) (f := ψ) (isUnit_iff_ne_zero.2 matrix_linear_eq_zero_lem_1390)
  have hcomp : ∀ b, ψ' (algebraMap _ (Localization.Away (h i)) b) = ψ b := fun b => by
    simp [ψ', IsLocalization.Away.lift_eq]
  haveI : Nontrivial (Localization.Away (h i)) := ψ'.toRingHom.domain_nontrivial
  have hu : E.convexMeasureDef_208 (.ofMul u) = E.map ψ' (E.convexMeasureDef_208 (.ofMul (v i))) := by
    rw [← core_arithmetic_eq_lem_15176 i ‹_›, E.map_map, ← h_mem_hyp_2264,
      show ψ'.comp (IsScalarTower.toAlgHom k _ (Localization.Away (h i))) = ψ from AlgHom.ext fun b => hcomp b]
  rw [E.prop_fld_874] at hu
  have hum := congrFun (Additive.ofMul.injective (E.inj_eq_fld hu)) m
  have hv1 : ψ' (v i m : Localization.Away (h i)) ∈ O := ha i m L O ψ'.toRingHom
    (by simpa [hcomp] using (hai i m).1) (by simpa [hcomp] using h_step_hyp_10958)
  have matrix_linear_eq_lem_4296 : ψ' (((v i m)⁻¹ : (Localization.Away (h i))ˣ) : Localization.Away (h i)) ∈ O :=
    ha' i m L O ψ'.toRingHom (by simpa [hcomp] using (hai i m).2) (by simpa [hcomp] using h_step_hyp_10958)
  refine ⟨?_, ?_⟩
  · rw [hum]
    exact hv1
  · rw [← Units.val_inv_eq_inv_val, hum, Units.coe_map_inv]
    exact matrix_linear_eq_lem_4296

end PolynomialRingsNs450
end Corollaries.LogCotangent
