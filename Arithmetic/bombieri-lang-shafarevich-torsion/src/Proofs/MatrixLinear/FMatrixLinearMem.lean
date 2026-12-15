import Proofs.PolynomialRings.FHom
import Proofs.MatrixLinear.CoreArithmeticNs3146AttributePrimeEventually
set_option autoImplicit false

namespace ProjectiveVarieties.F
open MvPolynomial ProjectiveVarieties.W.CoreArithmeticNs3146
theorem matrix_linear_mem_lem_1332 : PolynomialRingsStruct168 → IsPolynomialRingsEqPred1696 := fun o N n K _ _ O _ I val_iff_lem_160 _ matrix_linear_le_lem_2338 st _ h_sum_hyp_170 q G e k _ φ x hx => by
  have p2 : ∀ f, IsSaturated I f → f ∈ I := fun f m => st.le (show f ∈ IsAbsExistsPred10 I from m)
  have p1 : I.IsPrime := by
    obtain ⟨P, h2, h3, -⟩ := matrix_linear_le_lem_2338.integral K (RingHom.id K)
    rw [show (map (RingHom.id K) : CombinatoricsGraphNs8 N K →+* CombinatoricsGraphNs8 N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at h3
    exact (Ideal.ext fun f => (h3 f).trans ⟨p2 f, fun hf => CombinatoricsGraphNs6.ideal_le_lem_92 I hf⟩ : P = I) ▸ h2
  obtain ⟨L, _, ψ, ξ, hξ⟩ : ∃ (L : Type) (_ : Field L) (ψ : K →+* L) (ξ : Fin N → L), ∀ f, eval₂ ψ ξ f = 0 ↔ f ∈ I :=
    ⟨FractionRing (CombinatoricsGraphNs8 N K ⧸ I), inferInstance, ((algebraMap (CombinatoricsGraphNs8 N K ⧸ I) _).comp (Ideal.Quotient.mk I)).comp C, (algebraMap (CombinatoricsGraphNs8 N K ⧸ I) _).comp (Ideal.Quotient.mk I) ∘ X, fun f => by
      rw [← eval₂_comp_left, eval₂_eta, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]⟩
  obtain ⟨H, h, h1, h2, h3⟩ : ∃ (H : Fin (N - (n + 1)) → CombinatoricsGraphNs8 N K) (h : CombinatoricsGraphNs8 N K), (∀ t, H t ∈ I) ∧ h ∉ I ∧ ∀ f ∈ I, h * f ∈ gen H := by
    have on : ArtinGaloisNs2186 I ψ ξ := ⟨fun h0 => p1.ne_top ((Ideal.eq_top_iff_one _).2 (p2 1 fun l => ⟨1, (hξ _).1 (by simp [h0])⟩)), fun f => (hξ f).2⟩
    obtain ⟨m, H, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
    obtain rfl : gen H = I := e
    have fr : ∀ (k : Type) [Field k] (φ : K →+* k) x, ArtinGaloisNs2186 (gen H) φ x → (∃ (ι : Fin (N - (n + 1)) → Fin m) (κ : _), eval₂ φ x (mvpolyPolyMvpolyDef H ι κ) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1) + 1) → Fin m) (κ : _), eval₂ φ x (mvpolyPolyMvpolyDef H ι κ) = 0 := fun k _ φ x hx => by
      obtain ⟨w, h1, h2⟩ := matrix_linear_le_lem_2338.smooth k φ x hx.1 hx.2
      exact ((((o.gen N K _ H).1 k φ x).2 hx).2 n w ⟨h1, h2⟩).2
    obtain ⟨ι, κ, h, h1, h2⟩ := o.schemes_curves_ne_zero_lem_170 N _ K _ H (fun k _ φ x hx => (fr k φ x hx).1) (fun ι κ => CombinatoricsGraphNs6.ideal_le_lem_92 _ ((hξ _).1 ((fr L ψ ξ on).2 ι κ))) L ψ ξ on
    exact ⟨H ∘ ι, h, fun t => Ideal.subset_span ⟨ι t, rfl⟩, fun h0 => h2 ((hξ _).2 (Ideal.mul_mem_right _ _ h0)), fun f hf => ArtinGaloisNs1548.matrix_linear_mem_of_ideal_lem_16 h1 hf⟩
  have core_arithmetic_ne_zero_lem_70 : (gen G).IsPrime := e ▸ Ideal.comap_isPrime _ _
  have mG : ∀ f, f ∈ gen G ↔ map (algebraMap O K) f ∈ I := fun f => e ▸ Iff.rfl
  have h_mem_hyp_3874 : ∀ j, G j ∈ gen G := fun j => Ideal.subset_span ⟨j, rfl⟩
  rw [← e] at h_sum_hyp_170
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := h_sum_hyp_170 k φ x hx.1 hx.2
  obtain ⟨ι, κ, h0⟩ := ((((o.gen N O _ G).1 k φ x).2 hx).2 n w ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩).2.1
  obtain ⟨P, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := o.val_fld_2120 N _ O k φ (G ∘ ι) κ x (fun j => hx.2 _ (h_mem_hyp_3874 _)) h0
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (o.gen N O _ (G ∘ ι)).2.2.2 K (algebraMap O K)
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := swap ψ ξ H (complexAnalyticDef_134 (algebraMap O K) (G ∘ ι)) h κ (fun t => (hξ _).2 (h1 t)) (fun t => (hξ _).2 ((mG _).1 (h_mem_hyp_3874 _))) (fun e => h2 ((hξ _).1 e))
    (fun t => h3 _ ((mG _).1 (h_mem_hyp_3874 _))) fun e => h0 (hx.2 (mvpolyPolyMvpolyDef (G ∘ ι) id κ) ((mG _).2 (polynomial_rings_eq_lem_4406 _ id κ ▸ (hξ _).1 e)))
  obtain ⟨h₀, v, v0, e'⟩ := clear (A := O) (u * h)
  have n0 : h₀ ∉ P := fun m => by
    obtain ⟨g, matrixLinearDef_936, g1⟩ := (matrix_linear_ne_zero_lem_334 _).1 m
    have := (hξ _).2 ((mG _).1 ((core_arithmetic_ne_zero_lem_70.mem_or_mem (Ideal.span_mono (Set.range_comp_subset_range ι G) g1)).resolve_left fun z => matrixLinearDef_936 (hx.2 g z)))
    rw [e', eval₂_mul, eval₂_mul, eval₂_C] at this
    exact mul_ne_zero (mul_ne_zero u1 fun e => h2 ((hξ _).1 e)) ((map_ne_zero ψ).2 v0) this
  choose g matrixLinearDef_936 g1 using fun j => (matrix_linear_ne_zero_lem_334 (G j)).1 (by
    obtain ⟨a, a0, a1⟩ := abs_le_of_sum_lem (K := K) (gen (G ∘ ι)) (h₀ * G j) (by
      rw [← mvpoly_poly_eq_lem_1986, map_mul, e', mul_right_comm, mul_assoc u]
      exact Ideal.mul_mem_right _ _ (ArtinGaloisNs1548.matrix_linear_mem_of_ideal_lem_16 core_arithmetic_eq_lem_20322 (h3 _ ((mG _).1 (h_mem_hyp_3874 j)))))
    exact (witt_subspace_eq_lem_336.mem_or_mem ((witt_subspace_eq_lem_336.mem_or_mem ((matrix_linear_ne_zero_lem_334 _).2 ⟨1, by simp, by rwa [one_mul]⟩)).resolve_left fun z => a0 (core_arithmetic_exists_lem_182 a z))).resolve_left n0)
  refine ⟨ι, κ, ∏ j, g j, fun j => Ideal.mem_of_dvd _ (mul_dvd_mul_right (Finset.dvd_prod_of_mem g (Finset.mem_univ j)) _) (g1 j), ?_⟩
  rw [eval₂_mul, eval₂_prod]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => matrixLinearDef_936 j) h0
end ProjectiveVarieties.F
