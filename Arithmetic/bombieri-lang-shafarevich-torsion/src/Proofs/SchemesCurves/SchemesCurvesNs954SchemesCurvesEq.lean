import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.SchemesCurves.SchemesCurvesNs954SchemeIff12
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.SchemesCurvesNs954
open CategoryTheory AlgebraicGeometry ArtinGaloisNs790 Additive
open Arithmetic2.AbelianHeights (AbelianVariety)
open Arithmetic2.AbelianHeights.AbelianVariety (sectionValue)
section
variable {R R' : Type} [Field R] [Field R'] {Y : Scheme} (P : Spec (.of R) ⟶ Y) {U : Y.Opens}
theorem schemes_curves_eq_zero_lem_168 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue P U s = ev P h s := by
  unfold sectionValue
  rw [dif_pos h, scheme_iff_lem_12]
theorem schemes_curves_eq_zero_lem_102 (h : ¬ ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue P U s = 0 := by
  unfold sectionValue
  rw [dif_neg h]
theorem schemes_curves_iff_lem_152 (ψ : R →+* R') (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue (Spec.map (CommRingCat.ofHom ψ) ≫ P) U s = ψ (sectionValue P U s) := by
  rw [schemes_curves_eq_zero_lem_168 _ ((polynomial_rings_iff_lem_6 P ψ).2 h), schemes_curves_eq_zero_lem_168 _ h, witt_subspace_eq_lem_746 P ψ h]
theorem sum_prod_iff_lem_4 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue P U s ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s := by
  rw [schemes_curves_eq_zero_lem_168 P h]
  exact abelian_heights_eventually_lem_10 P h s
theorem SumProdStruct16 (π : Y ⟶ Spec (.of R')) {m n : ℕ} (σ : Fin m → Γ(Y, U)) (p : (Fin n → Fin m) → R') : ∃ O ≤ U, ∀ (R : Type) [Field R] (e : R' →+* R) (P : Spec (.of R) ⟶ Y),
    P ≫ π = Spec.map (CommRingCat.ofHom e) → ⊤ ≤ P ⁻¹ᵁ U → (∑ w, e (p w) * ∏ s, sectionValue P U (σ (w s)) ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ O) := by
  obtain ⟨κ, hκ⟩ := IsAbelianHeightsLePred24 π U
  refine ⟨Y.basicOpen (∑ w, κ (p w) * ∏ s, σ (w s)), Y.basicOpen_le _, fun R _ e P w h => ?_⟩
  rw [← abelian_heights_eventually_lem_10 P h]
  simp only [map_sum, map_mul, map_prod, hκ R e P h w, schemes_curves_eq_zero_lem_168 P h]
end
variable {K : Ground} {A : AbelianVariety K} {m : ℕ} (c : AbelianHeightsNs2 A m) {R : Type} [Field R] {e : K →+* R}
def schemesCurvesDef_666 (P : A.points_2 e) (j : Fin m) : Fin m → R := fun i => sectionValue (toMul P).left _ (c.s j i)
theorem mvpoly_poly_eq_lem {P : A.points_2 e} {j : Fin m} (h : IsSumExistsPred2 P (c.U j)) : schemesCurvesDef_666 c P j j = 1 := by
  unfold schemesCurvesDef_666
  rw [c.self, schemes_curves_eq_zero_lem_168 _ h, map_one]
theorem matrix_linear_eq_of_matrix_lem_4 {P : A.points_2 e} {i j : Fin m} (h : IsSumExistsPred2 P (c.U i)) (h' : IsSumExistsPred2 P (c.U j)) : ∃ a : R, a ≠ 0 ∧ schemesCurvesDef_666 c P j = a • schemesCurvesDef_666 c P i :=
  ⟨schemesCurvesDef_666 c P j i, left_ne_zero_of_mul_eq_one ((c.mul R e P i j j h h').symm.trans (mvpoly_poly_eq_lem c h')), funext fun k => c.mul R e P i j k h h'⟩
theorem schemes_curves_eq_lem_1918 {P : A.points_2 e} {i j : Fin m} (h : IsSumExistsPred2 P (c.U j)) (n : schemesCurvesDef_666 c P j i ≠ 0) : IsSumExistsPred2 P (c.U i) :=
  mono (toMul P).left ((c.inf i j).ge.trans inf_le_right) ((sum_prod_iff_lem_4 (toMul P).left h (c.s j i)).1 n)
theorem schemes_curves_iff_lem_34 (P : WittSubspaceNs42 A) (U : A.toOver.left.Opens) : IsSumExistsPred2 (A := A) (i := algebraMap K Q) (up A P) U ↔ IsSumExistsPred2 P U := polynomial_rings_iff_lem_6 (toMul P).left (algebraMap K Q)
theorem schemes_curves_eq_lem_1594 {P : WittSubspaceNs42 A} {j : Fin m} (h : IsSumExistsPred2 P (c.U j)) : schemesCurvesDef_666 (e := algebraMap K Q) c (up A P) j = algebraMap K Q ∘ schemesCurvesDef_666 c P j :=
  funext fun i => schemes_curves_iff_lem_152 (toMul P).left (algebraMap K Q) h (c.s j i)
theorem matrix_linear_mem_lem_698 (s : CoreArithmeticNs92 K) (P : CoreArithmeticNs1034 A) (U : A.toOver.left.Opens) : IsSumExistsPred2 (A := A) (i := algebraMap K Q) (s • P : CoreArithmeticNs1034 A) U ↔ IsSumExistsPred2 (A := A) (i := algebraMap K Q) P U :=
  polynomial_rings_iff_lem_6 P.artinGaloisDef_16 (s.1 : Q →+* Q)
theorem schemes_curves_prop_lem_372 (s : CoreArithmeticNs92 K) {P : CoreArithmeticNs1034 A} {j : Fin m} (h : IsSumExistsPred2 (A := A) (i := algebraMap K Q) P (c.U j)) :
    schemesCurvesDef_666 (e := algebraMap K Q) c (s • P : CoreArithmeticNs1034 A) j = s.1 ∘ schemesCurvesDef_666 (e := algebraMap K Q) c P j :=
  funext fun i => schemes_curves_iff_lem_152 P.artinGaloisDef_16 (s.1 : Q →+* Q) h (c.s j i)
theorem inj {P P' : A.points_2 e} {i j : Fin m} (h : IsSumExistsPred2 P (c.U i)) (h' : IsSumExistsPred2 P' (c.U j)) {a : R} (q : schemesCurvesDef_666 c P i = a • schemesCurvesDef_666 c P' j) : P = P' := by
  have u := schemes_curves_eq_lem_1918 c h' (right_ne_zero_of_mul_eq_one ((congrFun q i).symm.trans (mvpoly_poly_eq_lem c h)))
  obtain ⟨b, -, r⟩ := matrix_linear_eq_of_matrix_lem_4 c u h'
  rw [r, smul_smul] at q
  have t := congrFun q i
  rw [Pi.smul_apply, mvpoly_poly_eq_lem c h, mvpoly_poly_eq_lem c u, smul_eq_mul, mul_one] at t
  rw [← t, one_smul] at q
  exact c.inj R e P P' i h u (congrFun q)
theorem sum_eq_lem_32 (j : Fin m) {n : ℕ} (p : (Fin n → Fin m) → K) : ∃ O ≤ c.U j, ∀ (R : Type) [Field R] (e : K →+* R) (P : A.points_2 e), IsSumExistsPred2 P (c.U j) →
    (∑ w, e (p w) * ∏ s, schemesCurvesDef_666 c P j (w s) ≠ 0 ↔ IsSumExistsPred2 P O) := by
  obtain ⟨O, l, h⟩ := SumProdStruct16 A.toOver.hom (c.s j) p
  exact ⟨O, l, fun R _ e P => h R e (toMul P).left (Over.w (toMul P))⟩
end CanonicalHeights.P.SchemesCurvesNs954

open CanonicalHeights.P.SchemesCurvesNs954 in
theorem CanonicalHeights.P.mvpolyPolySuppDef_10 (he : CanonicalHeights.wittDef) : CanonicalHeights.IsInjExistsPred36 := by
  intro K _ A m c
  refine ⟨?_, fun P P' q => ?_, fun y hy => ?_⟩
  · choose j hj using fun P : CoreArithmeticNs1034 A => polynomial_rings_iff_lem_290 P.artinGaloisDef_16 c.cover
    exact ⟨fun P => schemesCurvesDef_666 (e := algebraMap K Q) c P (j P), fun P => ⟨j P, hj P, rfl⟩⟩
  · obtain ⟨j, h⟩ : ∃ j, IsSumExistsPred2 P (c.U j) := polynomial_rings_iff_lem_290 (Additive.toMul P).left c.cover
    have h' : IsSumExistsPred2 P' (c.U j) := (schemes_curves_iff_lem_34 P' _).1 ((congrArg (fun Z : CoreArithmeticNs1034 A => IsSumExistsPred2 (A := A) (i := algebraMap K Q) Z (c.U j)) q).mp ((schemes_curves_iff_lem_34 P _).2 h))
    have := (schemes_curves_eq_lem_1594 c h).symm.trans ((congrArg (fun Z : CoreArithmeticNs1034 A => schemesCurvesDef_666 (e := algebraMap K Q) c Z j) q).trans (schemes_curves_eq_lem_1594 c h'))
    exact c.inj _ _ P P' j h h' fun i => (algebraMap K Q).injective (congrFun this i)
  replace hy : ∀ P : CoreArithmeticNs1034 A, ∃ j, IsSumExistsPred2 (A := A) (i := algebraMap K Q) P (c.U j) ∧ y P = schemesCurvesDef_666 (e := algebraMap K Q) c P j := hy
  choose j matrix_linear_mem_of_norm_lem_8 coreArithmeticDef_1900 using hy
  refine ⟨fun P z => one_ne_zero ((SchemesCurvesNs954.mvpoly_poly_eq_lem c (matrix_linear_mem_of_norm_lem_8 P)).symm.trans (congrFun ((coreArithmeticDef_1900 P).symm.trans z) _)), fun P P' ⟨a, _, q⟩ => ?_, fun s P => ?_, fun P => ?_,
    fun S hS P n p h => ?_⟩
  · exact inj c (matrix_linear_mem_of_norm_lem_8 P) (matrix_linear_mem_of_norm_lem_8 P') ((coreArithmeticDef_1900 P).symm.trans (q.trans (congrArg (a • ·) (coreArithmeticDef_1900 P'))))
  · obtain ⟨a, a0, q⟩ := matrix_linear_eq_of_matrix_lem_4 c ((matrix_linear_mem_lem_698 s P _).2 (matrix_linear_mem_of_norm_lem_8 P)) (matrix_linear_mem_of_norm_lem_8 (s • P))
    exact ⟨a, a0, (coreArithmeticDef_1900 _).trans (q.trans (congrArg (a • ·) ((schemes_curves_prop_lem_372 c s (matrix_linear_mem_of_norm_lem_8 P)).trans (congrArg (s.1 ∘ ·) (coreArithmeticDef_1900 P).symm))))⟩
  · have h := (schemes_curves_iff_lem_34 P _).1 (matrix_linear_mem_of_norm_lem_8 (up A P))
    have e1 : y (up A P) = algebraMap K Q ∘ schemesCurvesDef_666 c P (j (up A P)) := (coreArithmeticDef_1900 _).trans (schemes_curves_eq_lem_1594 c h)
    have e2 := abs_eq_lem_14 (schemesCurvesDef_666 c P) (j (up A P)) fun i => (em (IsSumExistsPred2 P (c.U i))).elim (fun u => .inr (matrix_linear_eq_of_matrix_lem_4 c h u))
      fun u => .inl (funext fun k => schemes_curves_eq_zero_lem_102 (Additive.toMul P).left u (c.s i k))
    rw [e1, he, ← e2]
    unfold AbelianHeightsNs2.height_2 schemesCurvesDef_666
    first | rfl | congr!
  · refine core_arithmetic_eq_lem_304 (K := K) p _ fun φ => by_contra fun z => ?_
    rw [coreArithmeticDef_1900] at z
    obtain ⟨O, l, hO⟩ := sum_eq_lem_32 c (j P) fun w => φ (p w)
    obtain ⟨a, polynomial_rings_mem_lem_360, coreArithmeticDef_1982⟩ := hS O (schemes_curves_nonempty_of_mvpoly_poly_lem P.artinGaloisDef_16 ((hO Q (algebraMap K Q) P (matrix_linear_mem_of_norm_lem_8 P)).1 z))
    have derivMvpolyPolyDef_2 : IsSumExistsPred2 a (c.U (j P)) := mono (Additive.toMul a).left l coreArithmeticDef_1982
    obtain ⟨t, t0, q⟩ := matrix_linear_eq_of_matrix_lem_4 c ((schemes_curves_iff_lem_34 a _).2 derivMvpolyPolyDef_2) (matrix_linear_mem_of_norm_lem_8 (up A a))
    have e1 : y (up A a) = t • (algebraMap K Q ∘ schemesCurvesDef_666 c a (j P)) := (coreArithmeticDef_1900 _).trans (q.trans (congrArg (t • ·) (schemes_curves_eq_lem_1594 c derivMvpolyPolyDef_2)))
    have := h _ ⟨a, polynomial_rings_mem_lem_360, rfl⟩
    rw [e1] at this
    exact (hO K (RingHom.id K) a derivMvpolyPolyDef_2).2 coreArithmeticDef_1982 (poly_tot_deg_mem_of_mvpoly_lem p t0 this φ)
