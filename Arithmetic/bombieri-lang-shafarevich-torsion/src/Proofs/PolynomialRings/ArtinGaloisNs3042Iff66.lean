import Proofs.ArtinGalois.ArtinGaloisNs3042AbsExistsPred362
import Proofs.PolynomialRings.CPolynomialRingsLe
import Proofs.ArtinGalois.CArtinGaloisEqPart2
import Proofs.PolynomialRings.CPolynomialRingsEqPart3
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs ENNReal
noncomputable section

theorem val_iff_lem_66 {K : Type} [Field K] (V : ValuationSubring K) (a : K) : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V :=
  V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or
theorem val_iff_lem_462 {K L : Type} [Field K] [Field L] (V : ValuationSubring L) (f : K →+* L) (a : K) :
    (V.comap f).valuation a < 1 ↔ V.valuation (f a) < 1 := by
  simp [val_iff_lem_66]
theorem val_iff_lem_36 {I K : Type} [Field K] (U : Ultrafilter I) (V : ValuationSubring K) :
    ∃ V' : ValuationSubring (Germ (U : Filter I) K), ∀ a : I → K, ((a : Germ (U : Filter I) K) ∈ V' ↔ ∀ᶠ k in U, a k ∈ V) ∧
      (V'.valuation (a : Germ (U : Filter I) K) < 1 ↔ ∀ᶠ k in U, V.valuation (a k) < 1) := by
  let V' : ValuationSubring (Germ (U : Filter I) K) :=
    { carrier := {a | Germ.LiftPred (· ∈ V) a}
      mul_mem' := fun {a b} => Germ.inductionOn₂ a b fun f g hf hg => (Eventually.and hf hg).mono fun k h => V.mul_mem _ _ h.1 h.2
      add_mem' := fun {a b} => Germ.inductionOn₂ a b fun f g hf hg => (Eventually.and hf hg).mono fun k h => V.add_mem _ _ h.1 h.2
      one_mem' := Eventually.of_forall fun _ => V.one_mem
      zero_mem' := Eventually.of_forall fun _ => V.zero_mem
      neg_mem' := fun {a} => Germ.inductionOn a fun f hf => Eventually.mono hf fun k h => V.neg_mem _ h
      mem_or_inv_mem' := fun a => Germ.inductionOn a fun f =>
        Ultrafilter.eventually_or.1 (Eventually.of_forall fun k => V.mem_or_inv_mem (f k)) }
  refine ⟨V', fun a => ⟨Iff.rfl, ?_⟩⟩
  simp only [val_iff_lem_66, Ultrafilter.eventually_or, Ultrafilter.eventually_not]
  exact or_congr Germ.coe_eq Iff.rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_646 {ι R K : Type} [CommSemiring R] [CommSemiring K] [Algebra R K] {P : MvPolynomial ι R} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : K) (y : ι → K) : aeval (fun i => c * y i) P = c ^ m * aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hP (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one, Finsupp.sum] at hw
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring
theorem polynomial_rings_mem_of_mvpoly_poly_lem_80 {ι k : Type} [Field k] {I : Ideal (MvPolynomial ι k)} {P : MvPolynomial ι k}
    (h : ∀ m, homogeneousComponent m P ∈ I) : P ∈ I := by
  rw [← sum_homogeneousComponent P]
  exact I.sum_mem fun m _ => h m
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1032 {ι k A B : Type} [CommSemiring k] [CommSemiring A] [CommSemiring B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] (z : ι → A) (P : MvPolynomial ι k) :
    aeval (fun i => algebraMap A B (z i)) P = algebraMap A B (aeval z P) := aeval_algebraMap_apply B z P
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_36 {ι k F Ω : Type} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω] [Algebra F Ω]
    [IsScalarTower k F Ω] {c : Ω} (hc : Transcendental F c) (z : ι → F) {P : MvPolynomial ι k}
    (h : aeval (fun i => c * algebraMap F Ω (z i)) P = 0) (m : ℕ) : aeval z (homogeneousComponent m P) = 0 := by
  have : ∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (aeval z (homogeneousComponent i P)) = 0 := by
    refine transcendental_iff.1 hc _ ?_
    rw [← h]
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [map_sum, Polynomial.aeval_monomial, polynomial_rings_eq_of_mvpoly_poly_lem_646 (homogeneousComponent_isHomogeneous _ _),
      polynomial_rings_eq_of_mvpoly_poly_lem_1032, mul_comm]
  by_cases hm : m ∈ Finset.range (P.totalDegree + 1)
  · simpa [Polynomial.coeff_monomial, hm] using congrArg (Polynomial.coeff · m) this
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using hm), map_zero]
theorem polynomial_rings_mem_of_mvpoly_poly_lem_56 {ι k Ω : Type} [CommRing k] [CommRing Ω] [Algebra k Ω] (A : Subring Ω) {y : ι → Ω} (hy : ∀ i, y i ∈ A)
    {P : MvPolynomial ι k} (hP : ∀ α, algebraMap k Ω (P.coeff α) ∈ A) : aeval y P ∈ A := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun α _ => mul_mem (hP α) (prod_mem fun i _ => pow_mem (hy i) _)
theorem polynomial_rings_eq_of_mvpoly_poly_lem_572 {ι k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (ρ : A →+* B)
    (y : ι → A) {P : MvPolynomial ι k} (hP : ∀ α, ρ (algebraMap k A (P.coeff α)) = algebraMap k B (P.coeff α)) :
    ρ (aeval y P) = aeval (ρ ∘ y) P := by
  simp only [aeval_def, eval₂_eq, map_sum, map_mul, map_prod, map_pow, hP, Function.comp_apply]
theorem polynomial_rings_eq_lem_6090 {ι k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] (φ : K →ₐ[k] L) (y : ι → K) :
    polyIdealPrimeDef k (φ ∘ y) = polyIdealPrimeDef k y := by
  ext P
  exact (Eq.congr_left (comp_aeval_apply y φ P).symm).trans (map_eq_zero φ)
theorem polynomial_rings_le_lem_484 {ι k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (E : IntermediateField k Ω) (x : ι → Ω)
    (hx : AlgebraicIndependent k x) (h : ∀ i, IsAlgebraic E (x i)) : Cardinal.mk ι ≤ Algebra.trdeg k E := by
  have := C.artin_galois_eq_lem_1144 k E (algebraicClosure E Ω)
  rw [trdeg_eq_zero (R := E), add_zero] at this
  rw [this]
  exact AlgebraicIndependent.cardinalMk_le_trdeg (x := fun i => (⟨x i, mem_algebraicClosure_iff.2 (h i)⟩ : algebraicClosure E Ω))
    (AlgebraicIndependent.of_comp ((algebraicClosure E Ω).val.restrictScalars k) hx)
theorem polynomial_rings_le_lem_1426 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (s : Set Ω) : mvpoly_poly_eq_lem_4 k s ≤ Cardinal.mk s := by
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis k (adjoin k s)
  have h := (AlgebraicIndependent.matroid k Ω).cRk_le_cardinalMk s
  rw [← Matroid.cRk_closure] at h
  have h1 := hb.1.map' (f := (adjoin k s).val) Subtype.val_injective
  rw [mvpoly_poly_eq_lem_4, ← hb.cardinalMk_eq_trdeg, ← Cardinal.mk_range_eq _ h1.injective]
  refine le_trans (Matroid.Indep.cardinalMk_le_cRk_of_subset (AlgebraicIndependent.matroid_indep_iff.2 h1.to_subtype_range) ?_) h
  rintro _ ⟨i, rfl⟩
  rw [AlgebraicIndependent.matroid_closure_eq]
  exact isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (i : adjoin k s))
theorem polynomial_rings_mem_lem_598 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E Φ : IntermediateField k Ω} (h : E ≤ Φ) {t : ℕ}
    (h1 : Algebra.trdeg k E = t) (h2 : Algebra.trdeg k Φ = t) : ∀ a ∈ Φ, IsAlgebraic E a := C.artin_galois_le_lem_2058 h (by
  have := C.artin_galois_eq_zero_lem_142 h
  rw [h1, h2, add_comm] at this
  exact nonpos_iff_eq_zero.1 ((Cardinal.add_nat_le_add_nat_iff t).1 (by rw [zero_add, this])))
theorem polynomial_rings_prop_lem_1132 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E Φ : IntermediateField k Ω}
    (h : ∀ a ∈ Φ, IsAlgebraic E a) {a : Ω} (ha : IsAlgebraic Φ a) : IsAlgebraic E a := by
  have : IsAlgebraic (algebraicClosure E Ω) a := IsAlgebraic.tower_top_of_subalgebra_le (A := Φ.toSubalgebra)
    (B := ((algebraicClosure E Ω).restrictScalars k).toSubalgebra) (fun a h' => mem_algebraicClosure_iff.2 (h a h')) ha
  exact this.restrictScalars E
theorem abs_mem_lem_348 {s : Set ℕ} (h : ArtinGaloisNs1422 s) (b : ℤ) : ArtinGaloisNs1422 {k : ℕ | ((k : ℤ) + b).toNat ∈ s} := by
  obtain ⟨c, rfl | rfl⟩ := b.eq_nat_or_neg
  · exact (ncard_abs_sum_iff_lem s c).2 h
  · refine (ncard_abs_sum_iff_lem _ c).1 (h.mono fun k hk => ?_)
    simpa using hk
theorem coeff_eventually_lem_2 {W : Ultrafilter ℕ} (hW : ∀ s, ArtinGaloisNs1422 s → s ∉ W) (c : ℕ) : ∀ᶠ k in W, c ≤ k :=
  (Ultrafilter.eventually_not.2 (hW _ (ArtinGaloisNs1422.ncard_eq_lem_2 (Set.finite_lt_nat c)))).mono fun _ h => not_lt.1 h

section
variable {k : Type} [Field k] (S : ArtinGaloisNs1976 k) {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]
theorem polynomial_rings_eq_of_coeff_lem_6 (ρ : K →+* L) (h : ∀ i α, ρ (algebraMap k K ((S.F i).coeff α)) = algebraMap k L ((S.F i).coeff α))
    (J : ℕ) (y : S.ι → K) : S.matrix_linear_exists_lem_20^[J] (ρ ∘ y) = ρ ∘ S.matrix_linear_exists_lem_20^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (polynomial_rings_eq_of_mvpoly_poly_lem_572 ρ _ (h i)).symm
theorem polynomial_rings_eq_lem_3670 (φ : K →ₐ[k] L) (J : ℕ) (y : S.ι → K) : S.matrix_linear_exists_lem_20^[J] (φ ∘ y) = φ ∘ S.matrix_linear_exists_lem_20^[J] y :=
  polynomial_rings_eq_of_coeff_lem_6 S φ.toRingHom (fun _ _ => φ.commutes _) J y
theorem coeff_abs_mem_lem (w : ℕ → S.ι → K) (h : ∀ u, S.matrix_linear_exists_lem_20 (w (u + 1)) = w u) (u J : ℕ) : S.matrix_linear_exists_lem_20^[J] (w (u + J)) = w u := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, ← add_assoc, h, ih]
theorem polynomial_rings_mem_of_coeff_lem_10 (A : Subring K) (h : ∀ i α, algebraMap k K ((S.F i).coeff α) ∈ A) (J : ℕ) {y : S.ι → K}
    (hy : ∀ i, y i ∈ A) : ∀ i, S.matrix_linear_exists_lem_20^[J] y i ∈ A := by
  induction J with
  | zero => exact hy
  | succ J ih => rw [Function.iterate_succ_apply']; exact fun i => polynomial_rings_mem_of_mvpoly_poly_lem_56 A ih (h i)
variable [IsAlgClosed k]
theorem polynomial_rings_eq_lem_6926 {y : S.ι → K} (h : S.ArtinGaloisNs2186 y) (J : ℕ) : S.ArtinGaloisNs2186 (S.matrix_linear_exists_lem_20^[J] y) :=
  Function.Iterate.rec S.ArtinGaloisNs2186 h (fun _ h => h.matrix_linear_exists_lem_20) J
theorem polynomial_rings_eq_lem_5322 : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.prod_eq_zero_of_coeff_lem
  rw [← (S.prime_iff_lem_2 hy.ge).1 hy, D.card_exists_lem_116, show polyIdealPrimeDef k y = S.I from hy]
theorem polynomial_rings_mem_lem_272 (O : ValuationSubring K) (hO : Over k O) (J : ℕ) {y : S.ι → K} (h : S.ArtinGaloisNs2186 y)
    (hy : ∀ i, S.matrix_linear_exists_lem_20^[J] y i ∈ O) : ∀ i, y i ∈ O := by
  induction J generalizing y with
  | zero => exact hy
  | succ J ih =>
    refine fun i => (D.artin_galois_mem_lem_652 _ _).1 (S.polynomial_rings_eq_lem_5718 h i) O fun a ha => ?_
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    exact polynomial_rings_mem_of_mvpoly_poly_lem_56 O.toSubring (ih h.matrix_linear_exists_lem_20 hy) fun _ => hO _
end

section
variable {σ : CoreArithmeticNs3364} {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω]
theorem polynomial_rings_iff_of_mvpoly_poly_lem_126 {τ : Type} (y : τ → σ.Q) (P : MvPolynomial τ ArtinGaloisStruct462) :
    aeval y P = 0 ↔ ∀ᶠ i in σ.U, aeval (fun j => σ.rep (y j) i) P = 0 := by
  rw [← eventually_const (f := (σ.U : Filter σ.I)) (p := aeval y P = 0)]
  exact eventually_congr (((σ.artin_galois_iff_lem_80 (aeval y P) 0 0 0).and (σ.artin_galois_eventually_of_mvpoly_poly_lem_8 y P)).mono fun i h => by
    rw [← h.2, h.1.2.2.2.2.2])
theorem polynomial_rings_iff_lem_102 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x) (n : σ.I → ℕ) : ∀ᶠ i in σ.U, (fun j => σ.rep (σ.abelian_heights_le_lem_94 S x n j) i) = S.matrix_linear_exists_lem_20^[n i] x :=
  (eventually_all.2 fun j => σ.artin_galois_iff_lem_880 fun i => S.matrix_linear_exists_lem_20^[n i] x j).mono fun _ h => funext h
theorem polynomial_rings_iff_lem_14 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x) (n : σ.I → ℕ) (P : S.R) :
    aeval (σ.abelian_heights_le_lem_94 S x n) P = 0 ↔ ∀ᶠ i in σ.U, eval (S.matrix_linear_exists_lem_20^[n i] x) P = 0 :=
  (polynomial_rings_iff_of_mvpoly_poly_lem_126 _ P).trans (eventually_congr ((polynomial_rings_iff_lem_102 S x n).mono fun i h => by rw [h]; rfl))
theorem polynomial_rings_ne_zero_lem_484 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x) {n n' : σ.I → ℕ} (h : ∀ᶠ i in σ.U, n i = n' i) : σ.abelian_heights_le_lem_94 S x n = σ.abelian_heights_le_lem_94 S x n' :=
  funext fun _ => Germ.coe_eq.2 (h.mono fun i h => by simp only [h])
theorem polynomial_rings_ne_zero_lem_108 (S : WittSubspaceNs1120 ArtinGaloisStruct462) {x} (hx : S.ConvexMeasureNs58 x) (n : σ.I → ℕ) : σ.abelian_heights_le_lem_94 S x n ≠ 0 := fun h => by
  obtain ⟨i, hi⟩ := (eventually_all.2 fun j => (polynomial_rings_iff_lem_14 S x n (X j)).1 (by simp [h])).exists
  exact S.abs_ne_zero_lem_106 hx (n i) (funext fun j => by simpa using hi j)
theorem polynomial_rings_eventually_of_mvpoly_poly_lem_16 {τ : Type} [Finite τ] {D : Ideal (MvPolynomial τ ArtinGaloisStruct462)} {y : τ → σ.Q} (h : D ≤ polyIdealPrimeDef ArtinGaloisStruct462 y) :
    ∀ᶠ i in σ.U, D ≤ polyIdealPrimeDef ArtinGaloisStruct462 fun j => σ.rep (y j) i := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian D
  exact ((eventually_all_finset s).2 fun P hP => (polynomial_rings_iff_of_mvpoly_poly_lem_126 y P).1 (h (Submodule.subset_span hP))).mono fun i hi =>
    Submodule.span_le.2 hi
theorem polynomial_rings_eq_zero_lem_300 (e : σ.ArtinGaloisNs1088 Ω) : e.val 0 = 0 := (e.matrix_linear_eq_lem_10 0).trans (map_zero _)
theorem polynomial_rings_le_lem_150 (e : σ.ArtinGaloisNs1088 Ω) : e.val 1 = 1 := (e.matrix_linear_eq_lem_10 1).trans (map_one _)
theorem polynomial_rings_eq_zero_lem_452 (e : σ.ArtinGaloisNs1088 Ω) {τ : Type} {y : τ → Ω} (hy : ∀ i, y i ∈ e.O) : polyIdealPrimeDef ArtinGaloisStruct462 y ≤ polyIdealPrimeDef ArtinGaloisStruct462 (e.val ∘ y) :=
  fun P (h : aeval y P = 0) => ((e.mvpoly_poly_mem_lem_304 hy P).2.symm.trans (by rw [h, polynomial_rings_eq_zero_lem_300]) :)
theorem polynomial_rings_eq_lem_5388 (e : σ.ArtinGaloisNs1088 Ω) (S : WittSubspaceNs1120 ArtinGaloisStruct462) {y : S.ι → Ω} (hy : ∀ i, y i ∈ e.O) (J : ℕ) :
    S.matrix_linear_exists_lem_20^[J] (e.val ∘ y) = e.val ∘ S.matrix_linear_exists_lem_20^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (e.mvpoly_poly_mem_lem_304 (polynomial_rings_mem_of_coeff_lem_10 S.toArtinGaloisNs1976 e.O.toSubring (fun _ _ => e.matrix_linear_mem_lem_1994 _) J hy) _).2.symm
end

end
end ArtinGaloisNs3042
