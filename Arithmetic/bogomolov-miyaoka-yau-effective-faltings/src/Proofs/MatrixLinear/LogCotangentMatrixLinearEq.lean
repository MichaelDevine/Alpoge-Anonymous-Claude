module
public import Proofs.MatrixLinear.LogCotangentConvexMeasureNs22
public import Proofs.ArtinGalois.ArtinGaloisNs1372ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1372MvpolyPolyExists
public import Proofs.MatrixLinear.LogCotangentSubmoduleSumIff

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

open ArtinGaloisLinearNs MatrixLinearNs2080 MatrixLinearNs1786 ArtinGaloisNs1372 in
theorem matrix_linear_eq_lem_9564 : ArtinGaloisNs1372 := by
  intro hCK h_subset_hyp_46 hSI h_eq_hyp_3928 _ S K _ _ _ _ P hP S₀ h_eq_hyp_2056 log_height_le_lem_26 F hF T A hA hx
  classical
  obtain ⟨o, ξ, h, h_step_hyp_44974, hξ⟩ := id hP
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have h_step_hyp_54974 : ∀ (D : Derivation S.E K K) a, S.artinGaloisDef_1510 D P a = S.ω.value_2 a o ξ D := fun D a =>
    S.G.zmod_eq_lem_400 S.homogeneous a (D.restrictScalars S.k) h_step_hyp_44974 h
  obtain ⟨⟨m, e, he⟩, C, hN, h_step_hyp_22746⟩ := hCK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o ξ h hξ
  have hN' : ∀ D : Derivation S.E K K, MatrixLinearNs836 (artinGaloisDef_1012 (E := S.E) S.ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have matrix_linear_eq_zero_lem_1192 : ∀ t, (∃ D, MatrixLinearNs836 (artinGaloisDef_1012 (E := S.E) S.ω o ξ) D ∧ artinGaloisDef_1012 S.ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e j a)) := he
  intro lam val_fld_4140 D
  have h_step_hyp_62094 : ∀ j, ∑ a, lam a * e j a = 0 := fun j => by
    obtain ⟨D₀, -, h_eq_hyp_3386⟩ := (matrix_linear_eq_zero_lem_1192 _).2 (Submodule.subset_span ⟨j, rfl⟩)
    exact val_fld_4140 (e j) ⟨D₀, funext fun a => (h_step_hyp_54974 D₀ a).trans (congrFun h_eq_hyp_3386 a)⟩
  have h_mem_hyp_2074 : ∀ t ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e j a)),
      ∑ a, lam a • t a = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j, rfl⟩ := ht
      have h1 := congrArg (algebraMap S.E K) (h_step_hyp_62094 j)
      simpa only [map_sum, map_mul, map_zero, Algebra.smul_def] using h1
    | zero => simp
    | add t t' _ _ ht ht' => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, ht, ht', add_zero]
    | smul c t _ ht =>
      have h1 : ∑ a, lam a • (c • t) a = c * ∑ a, lam a • t a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
        ring
      rw [h1, ht, mul_zero]
  suffices hst : MatrixLinearNs836 (artinGaloisDef_1012 (E := S.E) S.ω o ξ) D by
    have h1 := h_mem_hyp_2074 _ ((matrix_linear_eq_zero_lem_1192 _).1 ⟨D, hst, rfl⟩)
    simpa only [artin_galois_eq_lem_5058, h_step_hyp_54974] using h1
  by_contra h_step_hyp_39670
  have core_arithmetic_eq_lem_7230 : ∃ D' : Derivation S.E C C, D' ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    push_neg at core_arithmetic_eq_lem_7230
    refine h_step_hyp_39670 ((hN' D).2 fun f hf => ?_)
    obtain ⟨c, hc⟩ := matrix_linear_eq_lem_11204 (C := C)
      (MatrixLinearNs1930.matrix_linear_prop_lem_2136 (K := C) (x := ⟨f, hf⟩) fun D' => by rw [core_arithmetic_eq_lem_7230 D']; rfl)
    have hfc : f = algebraMap S.E K c := by
      rw [IsScalarTower.algebraMap_apply S.E C K, hc]
      rfl
    rw [hfc, D.map_algebraMap]
  obtain ⟨D', hD'⟩ := core_arithmetic_eq_lem_7230
  have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
    intro f hf
    refine ⟨⟨f, h_step_hyp_22746 f fun D hD => ?_⟩, rfl⟩
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (C := C) D fun c => (hN' D).1 hD _ c.2
    rw [← core_arithmetic_eq_lem_15176]
    exact hf v
  obtain ⟨polynomial_rings_exists_of_coeff_lem_6, h_step_hyp_28372, h_le_hyp_1944⟩ := submodule_sum_iff_lem_8 e
  have h_norm_lt_hyp_92 : ∀ t : Fin S.ω.g → K, (∀ i, ∑ a, h_step_hyp_28372 i a • t a = 0) →
      ∃ D, MatrixLinearNs836 (artinGaloisDef_1012 (E := S.E) S.ω o ξ) D ∧ artinGaloisDef_1012 S.ω o ξ D = t :=
    fun t ht => (matrix_linear_eq_zero_lem_1192 t).2 ((h_le_hyp_1944 K t).1 ht)
  have h_submodule_eq_hyp_12 : ∀ (v : Derivation C K K) i, ∑ a, h_step_hyp_28372 i a • S.ω.value_2 a o ξ v = 0 := by
    intro v i
    have h_card_hyp_180 : MatrixLinearNs836 (artinGaloisDef_1012 (E := S.E) S.ω o ξ) (v.restrictScalars S.E) :=
      (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
    exact (h_le_hyp_1944 K _).2 ((matrix_linear_eq_zero_lem_1192 _).1 ⟨_, h_card_hyp_180, rfl⟩) i
  have h_step_hyp_2904 : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, h_step_hyp_28372 i a * t a = 0) → t ∈ Submodule.span S.E (Set.range e) := by
    intro t ht
    have h1 := (h_le_hyp_1944 S.E t).1 fun i => by simpa [smul_eq_mul] using ht i
    simpa using h1
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ j, ∃ v : Derivation C K K, ∀ a, S.ω.value_2 a o ξ v = algebraMap S.E K (e j a) := by
    intro j
    obtain ⟨D, hD, h_step_hyp_47186⟩ := (matrix_linear_eq_zero_lem_1192 _).2 (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (C := C) D fun c => (hN' D).1 hD _ c.2
    refine ⟨v, fun a => ?_⟩
    rw [show (⇑v : K → K) = ⇑D from funext core_arithmetic_eq_lem_15176]
    exact (artin_galois_eq_lem_5058 S.ω o ξ D a).symm.trans (congrFun h_step_hyp_47186 a)
  obtain ⟨N, n, o', y, hy, hcov⟩ := h_subset_hyp_46 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed S.E C K o ξ h hξ
    hmax m polynomial_rings_exists_of_coeff_lem_6 e h_step_hyp_28372 h_step_hyp_2904 h_submodule_eq_hyp_12 matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨j₀, -⟩ := hcov ⊤ (fun _ => ValuationSubring.mem_top _)
    ⟨o, h.1, by rw [h.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
  set w : Derivation S.E C C → Fin polynomial_rings_exists_of_coeff_lem_6 → C :=
    fun D i => (n j₀ : C)⁻¹ * ∑ a, h_step_hyp_28372 i a • S.ω.value_2 a (o' j₀) (y j₀) D
  have hrel : ∀ (D : Derivation S.E K K) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
      ∀ i, algebraMap C K (w D' i) = 1 • ∑ a, h_step_hyp_28372 i a • S.ω.value_2 a o ξ D := by
    intro D D' hD i
    have h1 := (hy j₀).2.2 D D' hD i
    have core_arithmetic_le_lem_1142 : (n j₀ : K) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
    show algebraMap C K ((n j₀ : C)⁻¹ * ∑ a, h_step_hyp_28372 i a • S.ω.value_2 a (o' j₀) (y j₀) D') = _
    rw [map_mul, map_inv₀, map_natCast, h1, one_smul, nsmul_eq_mul, inv_mul_cancel_left₀ core_arithmetic_le_lem_1142]
  have h_step_hyp_32670 : ∀ j (D' : Derivation S.E C C) i,
      ∑ a, h_step_hyp_28372 i a • S.ω.value_2 a (o' j) (y j) D' = n j • w D' i := by
    intro j D' i
    apply (algebraMap C K).injective
    obtain ⟨D, hD⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (K := K) D'
    rw [(hy j).2.2 D D' hD i, map_nsmul, hrel D D' hD i, one_smul]
  have hY : ∀ s ∈ S₀, ∃ τ : K →ₐ[S.E] K, S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s ∧
      ∀ j l, τ (algebraMap C K (y j l)) = algebraMap C K (y j l) := by
    intro s hs
    obtain ⟨τ, hτ⟩ := MatrixLinearNs708.CoreArithmeticNs18.core_arithmetic_prop_lem_1742 S hP
    exact ⟨(τ (.ofAdd ⟨s, h_eq_hyp_2056 hs⟩) : K →ₐ[S.E] K), hτ _, fun j l =>
      artin_galois_prop_lem_900 S hP h_eq_hyp_2056 log_height_le_lem_26 h h_step_hyp_44974 C hN hs _ (hτ _) _ (y j l).2⟩
  obtain ⟨F', h_step_hyp_43890, h_step_hyp_2324⟩ :=
    artin_galois_prop_lem_918 S h_step_hyp_44974 h.2.1 hξ (fun j l => algebraMap C K (y j l)) hY F hF
  obtain ⟨T₂, hT₂⟩ := hSI S.r N S.ω.Λ S.E K (coreArithmeticDef_2378 ξ fun j l => algebraMap C K (y j l)) fun O hO hint =>
    hcov O hO hint
  obtain ⟨q, hq, h_step_hyp_57614⟩ := h_eq_hyp_3928 S.k S.r S.ι S.ρ S.homogeneous S.ω S.E C N polynomial_rings_exists_of_coeff_lem_6 n o' (fun i => y i.1 i.2) h_step_hyp_28372 w
    (fun j => ⟨(hy j).1, (hy j).2.1, h_step_hyp_32670 j⟩) ⟨D', hD'⟩
    (fun _ h0 => artin_galois_eq_zero_lem_100 (w' := w) hN' h_norm_lt_hyp_92 one_pos hrel S.spanning h hξ h0)
    (fun _ hs => artin_galois_eq_zero_lem_578 (w' := w) hN' h_norm_lt_hyp_92 one_pos hrel S.spanning S.closed h hξ hs) F' h_step_hyp_43890
    (T ∪ T₂)
  have h_eq_hyp_9790 : ∀ q₁ : MvPolynomial (Fin N × Fin (S.r + 1)) S.E,
      aeval (coreArithmeticDef_2378 ξ fun j l => algebraMap C K (y j l)) (rename (fun i => (some i.1, i.2)) q₁) =
        algebraMap C K (aeval (fun i => y i.1 i.2) q₁) := by
    intro q₁
    rw [aeval_rename, ← aeval_algebraMap_apply]
    rfl
  obtain ⟨q₀, hq₀, hx₀⟩ := h_step_hyp_2324 (rename (fun i => (some i.1, i.2)) q) (by
    rw [h_eq_hyp_9790]
    exact (map_ne_zero _).2 hq)
  obtain ⟨p, h_step_hyp_53576, x, hpx, hxo, hxq⟩ : ∃ p ∈ A, ∃ x, p.ConvexMeasureNs74 x ∧ x o = 1 ∧ eval x q₀ ≠ 0 := by
    by_contra hno
    push_neg at hno
    exact hq₀ (MatrixLinearNs286.matrix_linear_eq_zero_of_mvpoly_poly_lem_70 S hA.2 h_step_hyp_44974 h.2.1 q₀ fun p hp x hx hxo => by
      exact hno p hp x hx hxo)
  have h_mem_hyp_1888 : ∀ q' : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q' = 0 → eval x q' = 0 := fun q' hq' => by
    have h1 := (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_step_hyp_44974 hpx h.2.1 hxo).1 (hA.1 h_step_hyp_53576) q' hq'
    exact h1
  obtain ⟨x', h_step_hyp_16784, h_sum_eq_hyp_46, h_step_hyp_7388, h_step_hyp_36780, h_mem_hyp_3724⟩ := hx₀ p x hpx hxo h_mem_hyp_1888
    (fun σ hσ => by simpa only [one_smul] using (hx p h_step_hyp_53576).1 σ hσ) hxq
  obtain ⟨O, h_prod_mem_hyp_44, hnot⟩ := h_step_hyp_57614 (fun i => x' (some i.1, i.2)) (fun i => h_sum_eq_hyp_46 _ _)
    (fun q₁ hq₁ => by
      have h1 := h_step_hyp_7388 (rename (fun i => (some i.1, i.2)) q₁) (by rw [h_eq_hyp_9790, hq₁, map_zero])
      rw [aeval_rename] at h1
      exact h1)
    (by
      rw [aeval_rename] at h_mem_hyp_3724
      exact h_mem_hyp_3724)
  have hint : IntegralAt S.ω.Λ O x := (S.artin_galois_mem_lem_652 O hpx).1 (by
    simpa only [one_smul] using (hx p h_step_hyp_53576).2 O fun t ht => h_prod_mem_hyp_44 t (Finset.mem_union_left _ ht))
  have hint' : IntegralAt S.ω.Λ O fun l => x' (none, l) := by
    have h1 : (fun l => x' (none, l)) = x := funext h_step_hyp_16784
    rw [h1]
    exact hint
  obtain ⟨j, hj⟩ := hT₂ x' h_step_hyp_7388 h_step_hyp_36780 O (fun t ht => h_prod_mem_hyp_44 t (Finset.mem_union_right _ ht)) hint'
  exact hnot j hj

end Corollaries.LogCotangent
