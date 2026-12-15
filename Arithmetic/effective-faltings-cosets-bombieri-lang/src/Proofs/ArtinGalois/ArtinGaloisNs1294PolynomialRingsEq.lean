module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs708
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs708.ArtinGaloisNs1294
open NumberField MvPolynomial PolynomialRingsNs1216
variable (S : MatrixLinearNs708) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_168 {A B : Type} [CommRing A] [Algebra S.E A] [CommRing B] [Algebra S.k B] [Algebra S.E B]
    [IsScalarTower S.k S.E B] (f : A →ₐ[S.E] B) (z w : Fin (S.r + 1) → A) (p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    f (aeval (Sum.elim z w) (MvPolynomial.map (algebraMap S.k S.E) p)) =
      aeval (Sum.elim (fun l => f (z l)) fun l => f (w l)) p := by
  have e : (fun s => f (Sum.elim z w s)) = Sum.elim (fun l => f (z l)) fun l => f (w l) := by
    funext s
    cases s <;> rfl
  rw [← MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32, aeval_map_algebraMap, e]

theorem convex_measure_eq_of_measurable_lem_46 {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K) (hi : Function.Injective i)
    (φ : A →ₐ[S.E] L) : ∃ J : AddSubgroup (S.G.CoreArithmeticNs62 K × S.G.CoreArithmeticNs62 L),
      (∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.ConvexMeasureNs74 (fun l => i (z l)) ∧ p.ConvexMeasureNs74 fun l => φ (z l)) ∧
      ∀ c, (S.const K c, S.const L c) ∈ J := by
  let s : Set (S.G.CoreArithmeticNs62 K × S.G.CoreArithmeticNs62 L) :=
    {x | ∃ z : Fin (S.r + 1) → A, x.1.ConvexMeasureNs74 (fun l => i (z l)) ∧ x.2.ConvexMeasureNs74 fun l => φ (z l)}
  have hc : ∀ c, (S.const K c, S.const L c) ∈ s := by
    intro c
    refine ⟨fun l => algebraMap S.E A (c.1.rep l), ?_, ?_⟩
    · have := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)
      simpa [MatrixLinearNs708.const, AlgHom.commutes] using this
    · have := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)
      simpa [MatrixLinearNs708.const, AlgHom.commutes] using this
  have hsub : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ s := by
    rintro ⟨P, p⟩ ⟨z, hPz, hpz⟩ ⟨Q, q⟩ ⟨w, h_mem_hyp_2872, hqw⟩
    obtain ⟨j, l, hjl⟩ := S.G.complete L p q _ _ hpz hqw
    let v : Fin (S.r + 1) → A := fun m => aeval (Sum.elim z w) (MvPolynomial.map (algebraMap S.k S.E) (S.G.law j m))
    have coeff_ne_zero_of_val_lem : aeval (Sum.elim (fun l => i (z l)) fun l => i (w l)) (S.G.law j l) ≠ 0 := by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_168]
      intro h0
      apply hjl
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_168, hi (h0.trans (map_zero i).symm), map_zero]
    refine ⟨v, ?_, ?_⟩
    · have := S.G.sound K P Q _ _ hPz h_mem_hyp_2872 j l coeff_ne_zero_of_val_lem
      simp only [← polynomial_rings_eq_of_mvpoly_poly_lem_168] at this
      exact this
    · have := S.G.sound L p q _ _ hpz hqw j l hjl
      simp only [← polynomial_rings_eq_of_mvpoly_poly_lem_168] at this
      exact this
  refine ⟨AddSubgroup.ofSub s ⟨_, hc 0⟩ fun x hx y hy => by rw [← sub_eq_add_neg]; exact hsub x hx y hy,
    fun P p => Iff.rfl, hc⟩

private theorem matrix_linear_mem_lem_382 {P : S.G.CoreArithmeticNs62 K} {p : S.G.CoreArithmeticNs62 L} (h : P.Specialises S.E p) :
    ∃ J : AddSubgroup (S.G.CoreArithmeticNs62 K × S.G.CoreArithmeticNs62 L), (P, p) ∈ J ∧ (∀ c, (S.const K c, S.const L c) ∈ J) ∧
      ∀ Q q, (Q, q) ∈ J → Q.Specialises S.E q := by
  obtain ⟨b, ξ, x, h_step_hyp_44974, hpx, -, -, hs⟩ := h.convex_measure_exists_lem_112 S.homogeneous
  obtain ⟨φ, hφ⟩ := MatrixLinearNs2620.mvpoly_poly_eq_lem_324 (E := S.E) ξ x hs
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨J, matrix_eq_zero_lem_168, hc⟩ := convex_measure_eq_of_measurable_lem_46 S A.val Subtype.val_injective φ
  refine ⟨J, (matrix_eq_zero_lem_168 P p).2 ⟨fun l => ⟨ξ l, X l, aeval_X ξ l⟩, h_step_hyp_44974, ?_⟩, hc, fun Q q hQ => ?_⟩
  · convert hpx using 1
    funext l
    exact hφ l
  · obtain ⟨z, h1, h2⟩ := (matrix_eq_zero_lem_168 Q q).1 hQ
    exact CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 A.val Subtype.val_injective φ z h1 h2

theorem matrix_linear_prop_lem_1904 {P : S.G.CoreArithmeticNs62 K} {p : S.G.CoreArithmeticNs62 L} (h : P.Specialises S.E p) (n : ℤ) :
    (n • P).Specialises S.E (n • p) := by
  obtain ⟨J, hP, -, matrix_eq_zero_lem_168⟩ := matrix_linear_mem_lem_382 S h
  exact matrix_eq_zero_lem_168 _ _ (J.zsmul_mem hP n)

theorem matrix_linear_prop_lem_350 {P : S.G.CoreArithmeticNs62 K} {p : S.G.CoreArithmeticNs62 L} (h : P.Specialises S.E p) (c : S.G.CoreArithmeticNs62 S.E) :
    (P + S.const K c).Specialises S.E (p + S.const L c) := by
  obtain ⟨J, hP, hc, matrix_eq_zero_lem_168⟩ := matrix_linear_mem_lem_382 S h
  exact matrix_eq_zero_lem_168 _ _ (J.add_mem hP (hc c))

private theorem artin_galois_iff_of_mvpoly_poly_lem_12 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.CoreArithmeticNs62 M}
    {x y : Fin (S.r + 1) → M} (hx : P.ConvexMeasureNs74 x) (hy : P.ConvexMeasureNs74 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.artin_galois_ne_zero_lem_280 hy
  rw [MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem matrix_linear_iff_lem_322 (P : S.G.CoreArithmeticNs62 K) (δ : S.G.CoreArithmeticNs62 L) :
    S.IsMvpolyPolyEqZeroPred46 (S.abelianHeightsDef_224 P) δ ↔ P.Specialises S.E δ := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  refine ⟨fun h q e hq h0 => h q e hq fun p hp => hp q e hq h0, fun h_step_hyp_54136 q e hq h_mem_hyp_1406 => h_step_hyp_54136 q e hq ?_⟩
  obtain ⟨o, ξ, ho, hξ⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous P
  rw [artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P) hξ hq]
  let I := RingHom.ker (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K)
  have hmem : q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    intro x hx
    have hxo : x o = 1 := by
      have := hx (X o - 1) (by simp [I, ho.2.1])
      simpa [sub_eq_zero] using this
    have hρ : ∀ i, aeval x (S.ρ i) = 0 := fun i => by
      have := hx (MvPolynomial.map (algebraMap S.k S.E) (S.ρ i))
        (by simp only [I, RingHom.mem_ker, AlgHom.coe_toRingHom, aeval_map_algebraMap]; exact ho.2.2 i)
      rwa [aeval_map_algebraMap] at this
    obtain ⟨p, hp⟩ := CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous hρ ⟨o, ho.1, by rw [hxo]; exact one_ne_zero⟩
    have hPp : P.Specialises S.E p :=
      (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 hξ hp ho.2.1 hxo).2 fun q' hq' => hx q' hq'
    exact (artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p) hp hq).1 (h_mem_hyp_1406 p hPp)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨n, hn⟩ := hmem
  have : (aeval ξ q) ^ n = 0 := by
    rw [← map_pow]
    exact hn
  exact IsReduced.eq_zero _ ⟨n, this⟩

theorem core_arithmetic_exists_lem_110 (P : S.G.CoreArithmeticNs62 K) : ∃ (K₀ : IntermediateField S.E K) (P₀ : S.G.CoreArithmeticNs62 K₀),
    S.CoreArithmeticNs18 P₀ ∧ S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀ = P := by
  obtain ⟨o, ξ, ho, hP⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous P
  let K₀ := IntermediateField.adjoin S.E (Set.range ξ)
  let h_poly_hyp_58 : Fin (S.r + 1) → K₀ := fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have h_step_hyp_55278 : S.ω.IsAbelianHeightsEqZeroPred8 o h_poly_hyp_58 := by
    refine ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.val_injective ?_⟩
    have := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (K₀.val.restrictScalars S.k) h_poly_hyp_58 (S.ρ i)
    exact this.symm.trans (ho.2.2 i)
  obtain ⟨P₀, hP₀⟩ := CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous h_step_hyp_55278.2.2 ⟨o, ho.1, by rw [h_step_hyp_55278.2.1]; exact one_ne_zero⟩
  refine ⟨K₀, P₀, ⟨o, h_poly_hyp_58, h_step_hyp_55278, hP₀, ?_⟩, CoreArithmeticNs62.ConvexMeasureNs74.ext (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hP₀) hP⟩
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem CoreArithmeticNs18.artin_galois_eq_lem_5068 {P : S.G.CoreArithmeticNs62 K} (h : S.CoreArithmeticNs18 P) {ξ : Fin (S.r + 1) → K} (hξ : P.ConvexMeasureNs74 ξ) :
    IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := by
  obtain ⟨o, η, ho, hη, htop⟩ := h
  obtain ⟨u, hu, h_mem_hyp_272⟩ := hξ.artin_galois_ne_zero_lem_280 hη
  have hu' : u = (ξ o)⁻¹ := by
    have := congrFun h_mem_hyp_272 o
    simp only [ho.2.1, Pi.smul_apply, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
  rintro _ ⟨l, rfl⟩
  rw [h_mem_hyp_272, Pi.smul_apply, smul_eq_mul, hu']
  exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩))
    (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)

theorem matrix_linear_eq_lem_944 (f : K →ₐ[S.E] L) (P : S.G.CoreArithmeticNs62 K) :
    S.abelianHeightsDef_224 (S.G.map S.homogeneous (f.restrictScalars S.k) P) = S.abelianHeightsDef_224 P := by
  have h1 : P.Specialises S.E (S.G.map S.homogeneous (f.restrictScalars S.k) P) :=
    CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 (AlgHom.id S.E K) Function.injective_id f P.1.rep (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
      (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P))
  have h2 : (S.G.map S.homogeneous (f.restrictScalars S.k) P).Specialises S.E P :=
    CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 f f.toRingHom.injective (AlgHom.id S.E K) P.1.rep
      (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
  ext p
  exact ⟨fun h => h1.trans h, fun h => h2.trans h⟩

theorem CoreArithmeticNs18.artin_galois_eq_lem_130 {P : S.G.CoreArithmeticNs62 K} (h : S.CoreArithmeticNs18 P) {f g : K →ₐ[S.E] L}
    (hfg : S.G.map S.homogeneous (f.restrictScalars S.k) P = S.G.map S.homogeneous (g.restrictScalars S.k) P) :
    f = g := by
  obtain ⟨o, ξ, ho, hξ, htop⟩ := h
  have h1 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (f.restrictScalars S.k) hξ
  have h2 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (g.restrictScalars S.k) hξ
  rw [hfg] at h1
  obtain ⟨u, -, he⟩ := h1.artin_galois_ne_zero_lem_280 h2
  have hu : u = 1 := by
    have := congrFun he o
    simp only [ho.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one] at this
    exact this.symm
  have h_step_hyp_44704 : ∀ l, f (ξ l) = g (ξ l) := fun l => by
    have := congrFun he l
    simp only [hu, one_smul] at this
    exact this.symm
  have hle : Algebra.adjoin S.E (Set.range ξ) ≤ AlgHom.equalizer f g :=
    Algebra.adjoin_le fun x hx => by obtain ⟨l, rfl⟩ := hx; exact h_step_hyp_44704 l
  ext z
  have hz : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  rw [map_div₀, map_div₀, (hle ha : f a = g a), (hle hb : f b = g b)]

theorem CoreArithmeticNs18.matrix_linear_eq_of_mvpoly_poly_lem_40 {P : S.G.CoreArithmeticNs62 K} (h : S.CoreArithmeticNs18 P) {Q : S.G.CoreArithmeticNs62 L} (hPQ : P.Specialises S.E Q)
    (hQP : Q.Specialises S.E P) : ∃ f : K →ₐ[S.E] L, S.G.map S.homogeneous (f.restrictScalars S.k) P = Q := by
  obtain ⟨o, ξ, ho, hξ, htop⟩ := h
  have hy0 : Q.1.rep o ≠ 0 := hQP.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Q) hξ (by rw [ho.2.1]; exact one_ne_zero)
  let y := (Q.1.rep o)⁻¹ • Q.1.rep
  have h_step_hyp_38968 : Q.ConvexMeasureNs74 y := (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Q).smul (inv_ne_zero hy0)
  have hyo : y o = 1 := by simp [y, hy0]
  have h1 := (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 hξ h_step_hyp_38968 ho.2.1 hyo).1 hPQ
  have h2 := (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_step_hyp_38968 hξ hyo ho.2.1).1 hQP
  obtain ⟨φ, hφ⟩ := MatrixLinearNs2620.mvpoly_poly_eq_lem_324 (E := S.E) ξ y h1
  let T := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  let gen : Fin (S.r + 1) → T := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, q, hq⟩ ha
    have artin_galois_eq_lem_782 : (⟨a, q, hq⟩ : T) = aeval gen q :=
      Subtype.ext (hq.symm.trans (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 T.val gen q))
    rw [artin_galois_eq_lem_782, ← MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32] at ha
    have hy : (fun l => φ (gen l)) = y := funext hφ
    have hq : aeval y q = 0 := by rw [← hy]; exact ha
    rw [artin_galois_eq_lem_782]
    exact Subtype.ext ((MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 T.val gen q).symm.trans (h2 q hq))
  haveI : IsFractionRing T K := IsFractionRing.of_field T K fun z => by
    have hz : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := htop ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨IsFractionRing.liftAlgHom (K := K) hinj, CoreArithmeticNs62.ConvexMeasureNs74.ext (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hξ) ?_⟩
  convert h_step_hyp_38968 using 1
  funext l
  exact (IsFractionRing.lift_algebraMap hinj (gen l)).trans (hφ l)

end Corollaries.LogCotangent.MatrixLinearNs708.ArtinGaloisNs1294
