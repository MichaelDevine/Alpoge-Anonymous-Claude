import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.ArtinGalois.EffectiveFormMvpolyPolyEq

noncomputable section

open MvPolynomial IntermediateField SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm
open Filter hiding map

namespace ProjectiveVarieties.E

namespace ArtinGaloisNs934
open SmoothHypersurfaces.EffectiveForm.ArtinGaloisNs714

theorem ideal_prime_eq_zero_lem (o : CoreArithmeticNs14) (gi : IsArtinGaloisIffPred82) (subsetLogPrice : IsArtinGaloisSubsetPred) (D : ArtinGaloisNs2300) (h : ∀ e, ConvexMeasureNs14 D.n D.d D.a D.b e D.G)
    (c : IsMatrixCoeffSumExistsPred2 (artinGaloisDef_934 D.y) (D.N - (D.n + 1)) D.e (idealMatrixDetDef D.G)) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra K ℂ) (z : Fin D.T → K) (F : PolynomialRingsNs1434 D.s D.N K),
      D.y = algebraMap K ℂ ∘ z ∧ adjoin ℚ (Set.range z) = ⊤ ∧ idealMatrixDetDef D.G = map (algebraMap K ℂ) F ∧ ComplexAnalyticNs74 D.n D.d D.a D.b F ∧
        ∀ O : ValuationSubring K, Set.range z ⊆ O → IsMvpolyPolyMvpolyExistsPred2 (D.N - (D.n + 1)) D.d O F := by
  obtain ⟨K, _, _, _, z, e, top⟩ := SmoothHypersurfaces.EffectiveForm.ArtinGaloisNs714.gen D.y
  have sub : ∀ O : ValuationSubring K, Set.range z ⊆ O → artinGaloisDef_934 D.y ⊆ algebraMap K ℂ '' O := fun O l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, O.zero_mem, map_zero _⟩, ⟨z i, l ⟨i, rfl⟩, (congrFun e i).symm⟩]
  obtain ⟨F, hF⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap K ℂ) (x := idealMatrixDetDef D.G)).2 fun a m => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 m
    exact Set.image_subset_range _ _ (sub ⊤ (fun _ _ => ValuationSubring.mem_top _) (c.1 α))
  have g := (gi _ _ _ _ _ _ D.G (h 0).2.1).2 h
  rw [← hF] at g c
  replace g := ((o.val_fld_1050 _ _ _ _ _ _ K F).2 ℂ _).1 g
  exact ⟨K, _, ‹_›, _, z, F, e, top, hF.symm, g, fun O l =>
    ⟨F, 1, (subsetLogPrice _ _ _ _ _ K ℂ _ F g.matrix_linear_eq_zero_lem_420).2 O _ (sub O l) c, (o.matrixSumMatrixDef_20 _ _ _ _).1.symm⟩⟩

theorem core_arithmetic_exists_lem_1016 (o : CoreArithmeticNs14) (sz : Sized2) {s N p : ℕ} {K ι : Type} [Field K] [CharZero K] [Algebra K ℂ] [Fintype ι] {z : ι → K}
    (top : adjoin ℚ (Set.range z) = ⊤) {F : PolynomialRingsNs1434 s N K} {τ : Fin p → K} {g : GL (Fin N) (AlgebraicClosure K)}
    {_ : Algebra ℚ (AlgebraicClosure K)} (ga : ∀ α, IsAlgebraic (adjoin ℚ (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((matrixSumMatrixDef_20 g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) :
    ∀ᶠ b in atTop, ConvexMeasureNs1152 b (map (algebraMap K ℂ) F) (algebraMap K ℂ ∘ z) (algebraMap K ℂ ∘ τ) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicClosure K →+* ℂ, ψ.comp (algebraMap K _) = algebraMap K ℂ :=
    ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩
  have e : matrixSumMatrixDef_20 (g.val.map ψ) (map (algebraMap K ℂ) F) = map ψ (matrixSumMatrixDef_20 g.val (map (algebraMap K _) F)) := by
    rw [((o.matrixSumMatrixDef_20 _ _ _ _).2.2.2.2.2.1 ℂ ψ).1, MvPolynomial.map_map, hψ]
  have a1 := eventually_all.2 fun i => eventually_all.2 fun j => ((sz _ ℂ (algebraMap K ℂ ∘ z) _).2 (mvpoly_poly_exists_of_ideal_prime_lem (K := K) ψ
    (fun a => (RingHom.congr_fun hψ a).symm ▸ convex_measure_mem_lem_12 (algebraMap K ℂ) (top.ge trivial)) (Algebra.IsAlgebraic.isAlgebraic (g.val i j)))).1
  have a2 := (eventually_all_finite (fin _)).2 (Set.forall_mem_range
    (p := fun c => ∀ᶠ b in atTop, WittSubspaceNs1056 b (algebraMap K ℂ ∘ τ) (ψ c)).2 fun α =>
      ((sz _ ℂ (algebraMap K ℂ ∘ τ) _).2 (mvpoly_poly_exists_of_ideal_prime_lem ψ (fun a => hψ ▸ convex_measure_mem_lem_12 ψ a.2) (ga α))).1)
  filter_upwards [a1, a2] with b u v
  exact ⟨g.val.map ψ, g⁻¹.val.map ψ, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ψ) (map_one ψ)], u,
    fun α => by rw [e, coeff_map]; exact v _ ⟨α, rfl⟩⟩

end ArtinGaloisNs934

theorem artin_galois_eq_lem_2398 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisIffPred82 → IsArtinGaloisSubsetPred → IsPolynomialRingsLtPred40 → CompleteVarieties IsAbelianHeightsExistsPred30 := by
  intro o e gi subsetLogPrice ⟨hm, cl, fib, linear_recurrence_eq_zero_of_submodule_matrix_lem_4⟩ D
  by_cases h : ∀ e, ConvexMeasureNs14 D.n D.d D.a D.b e D.G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ g => (hk (g k le_rfl)).elim⟩
  by_cases c : (0 < D.a ∧ D.b = 0) ∧ IsMatrixCoeffSumExistsPred2 (artinGaloisDef_934 D.y) (D.N - (D.n + 1)) D.e (idealMatrixDetDef D.G)
  swap
  · exact ⟨0, fun _ a _ b => (c ⟨a, b⟩).elim⟩
  obtain ⟨K, _, _, _, z, F, mvpolyPolyMvpolyDef_202, top, IsArtinGaloisLtPred82, polynomial_rings_eq_lem_2166, mod⟩ := ArtinGaloisNs934.ideal_prime_eq_zero_lem o gi subsetLogPrice D h c.2
  rw [c.1.2] at polynomial_rings_eq_lem_2166
  obtain ⟨c', θ, polynomial_rings_mem_lem_312, tor⟩ := hm D.a c.1.1 D.N D.n D.d (CoreArithmeticNs30 D.s D.N D.d)
  obtain ⟨𝒞, hC⟩ := cl _ _ _ _ _ _ θ tor
  obtain ⟨p, m, τ, f, g, polynomial_rings_eq_lem_3548, linear_recurrence_eq_lem_96, ga, fr⟩ := fib _ _ _ _ _ _ c' θ 𝒞 polynomial_rings_mem_lem_312 ℚ K F {Set.range z} ((hC K F).2 polynomial_rings_eq_lem_2166) (Set.finite_singleton _)
    fun T q O _ l => mod O (Set.mem_singleton_iff.1 q ▸ l)
  obtain ⟨k, l, u, v⟩ := ((eventually_ge_atTop p).and ((linear_recurrence_eq_zero_of_submodule_matrix_lem_4 _ K p m z τ f top polynomial_rings_eq_lem_3548 linear_recurrence_eq_lem_96 fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q).and
      (ArtinGaloisNs934.core_arithmetic_exists_lem_1016 o e.sized top ga))).exists
  refine ⟨k, fun E _ _ _ => ⟨p, l, algebraMap K ℂ ∘ τ, ?_⟩⟩
  rw [mvpolyPolyMvpolyDef_202, IsArtinGaloisLtPred82]
  exact ⟨((e.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, u E⟩, v⟩

end ProjectiveVarieties.E
