import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom5
import Proofs.MvPolynomial.MvpolyIdealRingHomLe
import Proofs.IntermediateField.IntermediateFieldEq
import Proofs.MvPolynomial.MvpolyPolySubmoduleEqZero
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField Filter AuxNs ENNReal
noncomputable section

theorem aux_iff_lem_213 {K : Type} [Field K] (V : ValuationSubring K) (a : K) : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V :=
  V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or
theorem comap_iff_of_ring_hom_lem_30 {K L : Type} [Field K] [Field L] (V : ValuationSubring L) (f : K →+* L) (a : K) :
    (V.comap f).valuation a < 1 ↔ V.valuation (f a) < 1 := by
  simp [aux_iff_lem_213]
theorem eventually_filter_iff_lem {I K : Type} [Field K] (U : Ultrafilter I) (V : ValuationSubring K) :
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
  simp only [aux_iff_lem_213, Ultrafilter.eventually_or, Ultrafilter.eventually_not]
  exact or_congr Germ.coe_eq Iff.rfl

theorem aeval_eq_of_mvpoly_lem_110 {ι R K : Type} [CommSemiring R] [CommSemiring K] [Algebra R K] {P : MvPolynomial ι R} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : K) (y : ι → K) : aeval (fun i => c * y i) P = c ^ m * aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hP (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one, Finsupp.sum] at hw
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring
theorem mem_of_mvpoly_ideal_lem_12 {ι k : Type} [Field k] {I : Ideal (MvPolynomial ι k)} {P : MvPolynomial ι k}
    (h : ∀ m, homogeneousComponent m P ∈ I) : P ∈ I := by
  rw [← sum_homogeneousComponent P]
  exact I.sum_mem fun m _ => h m
theorem alg_hom_aeval_eq_of_mvpoly_lem_21 {ι k A B : Type} [CommSemiring k] [CommSemiring A] [CommSemiring B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] (z : ι → A) (P : MvPolynomial ι k) :
    aeval (fun i => algebraMap A B (z i)) P = algebraMap A B (aeval z P) := aeval_algebraMap_apply B z P
theorem aeval_eq_zero_of_mvpoly_alg_hom_lem_2 {ι k F Ω : Type} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω] [Algebra F Ω]
    [IsScalarTower k F Ω] {c : Ω} (hc : Transcendental F c) (z : ι → F) {P : MvPolynomial ι k}
    (h : aeval (fun i => c * algebraMap F Ω (z i)) P = 0) (m : ℕ) : aeval z (homogeneousComponent m P) = 0 := by
  have : ∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (aeval z (homogeneousComponent i P)) = 0 := by
    refine transcendental_iff.1 hc _ ?_
    rw [← h]
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [map_sum, Polynomial.aeval_monomial, aeval_eq_of_mvpoly_lem_110 (homogeneousComponent_isHomogeneous _ _),
      alg_hom_aeval_eq_of_mvpoly_lem_21, mul_comm]
  by_cases hm : m ∈ Finset.range (P.totalDegree + 1)
  · simpa [Polynomial.coeff_monomial, hm] using congrArg (Polynomial.coeff · m) this
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using hm), map_zero]
theorem aeval_mem_of_mvpoly_alg_hom_lem_2 {ι k Ω : Type} [CommRing k] [CommRing Ω] [Algebra k Ω] (A : Subring Ω) {y : ι → Ω} (hy : ∀ i, y i ∈ A)
    {P : MvPolynomial ι k} (hP : ∀ α, algebraMap k Ω (P.coeff α) ∈ A) : aeval y P ∈ A := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun α _ => mul_mem (hP α) (prod_mem fun i _ => pow_mem (hy i) _)
theorem aeval_eq_of_mvpoly_ring_hom_lem_18 {ι k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (ρ : A →+* B)
    (y : ι → A) {P : MvPolynomial ι k} (hP : ∀ α, ρ (algebraMap k A (P.coeff α)) = algebraMap k B (P.coeff α)) :
    ρ (aeval y P) = aeval (ρ ∘ y) P := by
  simp only [aeval_def, eval₂_eq, map_sum, map_mul, map_prod, map_pow, hP, Function.comp_apply]
theorem eq_of_alg_hom_lem_249 {ι k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] (φ : K →ₐ[k] L) (y : ι → K) :
    aux_sym_407 k (φ ∘ y) = aux_sym_407 k y := by
  ext P
  exact (Eq.congr_left (comp_aeval_apply y φ P).symm).trans (map_eq_zero φ)
theorem le_of_intermediate_field_lem_6 {ι k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (E : IntermediateField k Ω) (x : ι → Ω)
    (hx : AlgebraicIndependent k x) (h : ∀ i, IsAlgebraic E (x i)) : Cardinal.mk ι ≤ Algebra.trdeg k E := by
  have := C.aux_eq_lem_1974 k E (algebraicClosure E Ω)
  rw [trdeg_eq_zero (R := E), add_zero] at this
  rw [this]
  exact AlgebraicIndependent.cardinalMk_le_trdeg (x := fun i => (⟨x i, mem_algebraicClosure_iff.2 (h i)⟩ : algebraicClosure E Ω))
    (AlgebraicIndependent.of_comp ((algebraicClosure E Ω).val.restrictScalars k) hx)
theorem aux_le_lem_7841 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (s : Set Ω) : aux_sym_79 k s ≤ Cardinal.mk s := by
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis k (adjoin k s)
  have h := (AlgebraicIndependent.matroid k Ω).cRk_le_cardinalMk s
  rw [← Matroid.cRk_closure] at h
  have h1 := hb.1.map' (f := (adjoin k s).val) Subtype.val_injective
  rw [aux_sym_79, ← hb.cardinalMk_eq_trdeg, ← Cardinal.mk_range_eq _ h1.injective]
  refine le_trans (Matroid.Indep.cardinalMk_le_cRk_of_subset (AlgebraicIndependent.matroid_indep_iff.2 h1.to_subtype_range) ?_) h
  rintro _ ⟨i, rfl⟩
  rw [AlgebraicIndependent.matroid_closure_eq]
  exact isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (i : adjoin k s))
theorem mem_of_intermediate_field_lem_22 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E Φ : IntermediateField k Ω} (h : E ≤ Φ) {t : ℕ}
    (h1 : Algebra.trdeg k E = t) (h2 : Algebra.trdeg k Φ = t) : ∀ a ∈ Φ, IsAlgebraic E a := C.aux_mem_lem_1510 h (by
  have := C.aux_eq_lem_2881 h
  rw [h1, h2, add_comm] at this
  exact nonpos_iff_eq_zero.1 ((Cardinal.add_nat_le_add_nat_iff t).1 (by rw [zero_add, this])))
theorem of_intermediate_field_lem_31 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E Φ : IntermediateField k Ω}
    (h : ∀ a ∈ Φ, IsAlgebraic E a) {a : Ω} (ha : IsAlgebraic Φ a) : IsAlgebraic E a := by
  have : IsAlgebraic (algebraicClosure E Ω) a := IsAlgebraic.tower_top_of_subalgebra_le (A := Φ.toSubalgebra)
    (B := ((algebraicClosure E Ω).restrictScalars k).toSubalgebra) (fun a h' => mem_algebraicClosure_iff.2 (h a h')) ha
  exact this.restrictScalars E
theorem aux_mem_lem_2235 {s : Set ℕ} (h : AuxNs3220 s) (b : ℤ) : AuxNs3220 {k : ℕ | ((k : ℤ) + b).toNat ∈ s} := by
  obtain ⟨c, rfl | rfl⟩ := b.eq_nat_or_neg
  · exact (aux_iff_lem_1455 s c).2 h
  · refine (aux_iff_lem_1455 _ c).1 (h.mono fun k hk => ?_)
    simpa using hk
theorem eventually_le_lem_55 {W : Ultrafilter ℕ} (hW : ∀ s, AuxNs3220 s → s ∉ W) (c : ℕ) : ∀ᶠ k in W, c ≤ k :=
  (Ultrafilter.eventually_not.2 (hW _ (AuxNs3220.aux_lem_565 (Set.finite_lt_nat c)))).mono fun _ h => not_lt.1 h

section
variable {k : Type} [Field k] (S : AuxStruct217 k) {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]
theorem eq_of_ring_hom_alg_hom_lem_13 (ρ : K →+* L) (h : ∀ i α, ρ (algebraMap k K ((S.F i).coeff α)) = algebraMap k L ((S.F i).coeff α))
    (J : ℕ) (y : S.ι → K) : S.aux_sym_387^[J] (ρ ∘ y) = ρ ∘ S.aux_sym_387^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (aeval_eq_of_mvpoly_ring_hom_lem_18 ρ _ (h i)).symm
theorem eq_of_alg_hom_lem_157 (φ : K →ₐ[k] L) (J : ℕ) (y : S.ι → K) : S.aux_sym_387^[J] (φ ∘ y) = φ ∘ S.aux_sym_387^[J] y :=
  eq_of_ring_hom_alg_hom_lem_13 S φ.toRingHom (fun _ _ => φ.commutes _) J y
theorem aux_eq_lem_10886 (w : ℕ → S.ι → K) (h : ∀ u, S.aux_sym_387 (w (u + 1)) = w u) (u J : ℕ) : S.aux_sym_387^[J] (w (u + J)) = w u := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, ← add_assoc, h, ih]
theorem mem_of_alg_hom_subring_lem_2 (A : Subring K) (h : ∀ i α, algebraMap k K ((S.F i).coeff α) ∈ A) (J : ℕ) {y : S.ι → K}
    (hy : ∀ i, y i ∈ A) : ∀ i, S.aux_sym_387^[J] y i ∈ A := by
  induction J with
  | zero => exact hy
  | succ J ih => rw [Function.iterate_succ_apply']; exact fun i => aeval_mem_of_mvpoly_alg_hom_lem_2 A ih (h i)
variable [IsAlgClosed k]
theorem aux_lem_31110 {y : S.ι → K} (h : S.aux_sym_7508 y) (J : ℕ) : S.aux_sym_7508 (S.aux_sym_387^[J] y) :=
  Function.Iterate.rec S.aux_sym_7508 h (fun _ h => h.aux_sym_387) J
theorem aux_eq_lem_11896 : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.aux_lem_7490
  rw [← (S.aux_iff_lem_112 hy.ge).1 hy, D.aux_lem_30529, show aux_sym_407 k y = S.I from hy]
theorem aux_mem_lem_1138 (O : ValuationSubring K) (hO : Over k O) (J : ℕ) {y : S.ι → K} (h : S.aux_sym_7508 y)
    (hy : ∀ i, S.aux_sym_387^[J] y i ∈ O) : ∀ i, y i ∈ O := by
  induction J generalizing y with
  | zero => exact hy
  | succ J ih =>
    refine fun i => (D.aux_iff_lem_1041 _ _).1 (S.aux_lem_25600 h i) O fun a ha => ?_
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    exact aeval_mem_of_mvpoly_alg_hom_lem_2 O.toSubring (ih h.aux_sym_387 hy) fun _ => hO _
end

section
variable {σ : AuxStruct286} {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω]
theorem eventually_aeval_iff_of_mvpoly_lem {τ : Type} (y : τ → σ.Q) (P : MvPolynomial τ aux_sym_7787) :
    aeval y P = 0 ↔ ∀ᶠ i in σ.U, aeval (fun j => σ.rep (y j) i) P = 0 := by
  rw [← eventually_const (f := (σ.U : Filter σ.I)) (p := aeval y P = 0)]
  exact eventually_congr (((σ.alg_hom_eventually_iff_lem (aeval y P) 0 0 0).and (σ.aeval_lem_41 y P)).mono fun i h => by
    rw [← h.2, h.1.2.2.2.2.2])
theorem eventually_eq_lem_15 (S : aux_sym_10109 aux_sym_7787) (x) (n : σ.I → ℕ) : ∀ᶠ i in σ.U, (fun j => σ.rep (σ.aux_sym_1032 S x n j) i) = S.aux_sym_387^[n i] x :=
  (eventually_all.2 fun j => σ.aux_eq_lem_16547 fun i => S.aux_sym_387^[n i] x j).mono fun _ h => funext h
theorem eventually_aeval_iff_lem (S : aux_sym_10109 aux_sym_7787) (x) (n : σ.I → ℕ) (P : S.R) :
    aeval (σ.aux_sym_1032 S x n) P = 0 ↔ ∀ᶠ i in σ.U, eval (S.aux_sym_387^[n i] x) P = 0 :=
  (eventually_aeval_iff_of_mvpoly_lem _ P).trans (eventually_congr ((eventually_eq_lem_15 S x n).mono fun i h => by rw [h]; rfl))
theorem eq_of_eventually_lem_5 (S : aux_sym_10109 aux_sym_7787) (x) {n n' : σ.I → ℕ} (h : ∀ᶠ i in σ.U, n i = n' i) : σ.aux_sym_1032 S x n = σ.aux_sym_1032 S x n' :=
  funext fun _ => Germ.coe_eq.2 (h.mono fun i h => by simp only [h])
theorem aux_ne_zero_lem_247 (S : aux_sym_10109 aux_sym_7787) {x} (hx : S.AuxNs235 x) (n : σ.I → ℕ) : σ.aux_sym_1032 S x n ≠ 0 := fun h => by
  obtain ⟨i, hi⟩ := (eventually_all.2 fun j => (eventually_aeval_iff_lem S x n (X j)).1 (by simp [h])).exists
  exact S.aux_ne_zero_lem_375 hx (n i) (funext fun j => by simpa using hi j)
theorem eventually_le_of_mvpoly_ideal_lem {τ : Type} [Finite τ] {D : Ideal (MvPolynomial τ aux_sym_7787)} {y : τ → σ.Q} (h : D ≤ aux_sym_407 aux_sym_7787 y) :
    ∀ᶠ i in σ.U, D ≤ aux_sym_407 aux_sym_7787 fun j => σ.rep (y j) i := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian D
  exact ((eventually_all_finset s).2 fun P hP => (eventually_aeval_iff_of_mvpoly_lem y P).1 (h (Submodule.subset_span hP))).mono fun i hi =>
    Submodule.span_le.2 hi
theorem aux_eq_zero_lem_1183 (e : σ.aux_sym_3628 Ω) : e.val 0 = 0 := (e.aux_sym_12 0).trans (map_zero _)
theorem aux_eq_lem_1274 (e : σ.aux_sym_3628 Ω) : e.val 1 = 1 := (e.aux_sym_12 1).trans (map_one _)
theorem aux_le_lem_9332 (e : σ.aux_sym_3628 Ω) {τ : Type} {y : τ → Ω} (hy : ∀ i, y i ∈ e.O) : aux_sym_407 aux_sym_7787 y ≤ aux_sym_407 aux_sym_7787 (e.val ∘ y) :=
  fun P (h : aeval y P = 0) => ((e.aux_sym_10227 hy P).2.symm.trans (by rw [h, aux_eq_zero_lem_1183]) :)
theorem aux_eq_lem_12035 (e : σ.aux_sym_3628 Ω) (S : aux_sym_10109 aux_sym_7787) {y : S.ι → Ω} (hy : ∀ i, y i ∈ e.O) (J : ℕ) :
    S.aux_sym_387^[J] (e.val ∘ y) = e.val ∘ S.aux_sym_387^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (e.aux_sym_10227 (mem_of_alg_hom_subring_lem_2 S.toAuxStruct217 e.O.toSubring (fun _ _ => e.aux_sym_7916 _) J hy) _).2.symm
end

end
end aux_sym_10583
