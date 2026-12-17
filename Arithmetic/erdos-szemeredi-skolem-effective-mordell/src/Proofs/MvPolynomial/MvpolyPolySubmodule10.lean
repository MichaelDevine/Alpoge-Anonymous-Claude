module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly12
public import Proofs.Ideal.IdealLocalizationAlgHom
public import Proofs.MvPolynomial.MvpolyPolyMatrix39
public import Proofs.MvPolynomial.MvpolyIdealRingHom9
public import Proofs.Submodule.SubmoduleLinearMapIdealNeZero
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial
open scoped TensorProduct Pointwise

variable {g M : ℕ}

namespace AuxNs3551

variable (P : AuxNs3551 g M)

private theorem aux_lem_25643 : P.aux_decl_323.IsPrime := RingHom.ker_isPrime _

attribute [local instance] aux_lem_25643

private def aux_sym_137 : P.aux_decl_310 →ₐ[ℤ] aux_sym_10545 g :=
  Ideal.Quotient.liftₐ P.aux_decl_323 (aeval P.auxDef_10981) fun G hG => (P.aeval_iff_of_mvpoly_lem_2 G).1 hG

private theorem aux_eq_lem_3004 (G : MvPolynomial P.AuxNs73 ℤ) :
    P.aux_sym_137 (Ideal.Quotient.mk P.aux_decl_323 G) = aeval P.auxDef_10981 G := rfl

private theorem aux_injective_lem_95 : Function.Injective P.aux_sym_137 :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((P.aeval_iff_of_mvpoly_lem_2 G).2 hx)

private instance h_step_10469 : CharZero (aux_sym_10545 g) := algebraRat.charZero _

private instance h_step_53981 : CharZero P.aux_decl_310 :=
  charZero_of_injective_algebraMap (R := ℤ) fun a b h => by
    have := congrArg P.aux_sym_137 h
    rwa [AlgHom.commutes, AlgHom.commutes, algebraMap_int_eq, eq_intCast, eq_intCast, Int.cast_inj] at this

private abbrev zeta : P.aux_decl_310 := Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inr P.root))

private theorem alg_hom_complex_eq_lem_28 : P.aux_sym_137 P.zeta = algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M) := by
  rw [aux_eq_lem_3004, aeval_X, auxDef_10981, Sum.elim_inr, P.aux_sym_1871]

private theorem aux_lem_5248 (hM : M ≠ 0) :
    IsPrimitiveRoot (P.aux_sym_137 P.zeta) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  rw [alg_hom_complex_eq_lem_28, auxDef_11426]
  exact h.map_of_injective (algebraMap ℂ (aux_sym_10545 g)).injective

private theorem aux_lem_30583 (hM : M ≠ 0) : IsIntegral ℤ P.zeta :=
  (isIntegral_algHom_iff P.aux_sym_137 P.aux_injective_lem_95).1
    ((P.aux_lem_5248 hM).isIntegral (by positivity))

private theorem poly_eq_lem_188 (hM : M ≠ 0) : minpoly ℤ P.zeta = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [← minpoly.algHom_eq P.aux_sym_137 P.aux_injective_lem_95]
  exact (Polynomial.cyclotomic_eq_minpoly (P.aux_lem_5248 hM) (by positivity)).symm

private abbrev auxDef_6733 : P.idealSubalgebraDef_7 := ⟨P.zeta, Algebra.self_mem_adjoin_singleton ℤ _⟩

private def aux_decl_11 (hM : M ≠ 0) : PowerBasis ℤ P.idealSubalgebraDef_7 := Algebra.adjoin.powerBasis' (P.aux_lem_30583 hM)

private theorem aux_eq_lem_4609 (hM : M ≠ 0) : (P.aux_decl_11 hM).gen = P.auxDef_6733 := by
  rw [aux_decl_11, Algebra.adjoin.powerBasis'_gen]

private theorem poly_eq_lem_44 (hM : M ≠ 0) :
    minpoly ℤ (P.aux_decl_11 hM).gen = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [aux_decl_11, ← Algebra.adjoin.powerBasis'_minpoly_gen, P.poly_eq_lem_188 hM]

private def algHomAevalDef_4 (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.idealSubalgebraDef_7 →ₐ[ℤ] k :=
  (P.aux_decl_11 hM).lift ω (by rw [P.poly_eq_lem_44 hM]; exact hω)

private theorem eq_of_poly_aeval_lem_5 (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.algHomAevalDef_4 hM ω hω P.auxDef_6733 = ω := by
  rw [← P.aux_eq_lem_4609 hM, algHomAevalDef_4, PowerBasis.lift_gen]

private theorem aux_ne_zero_lem_341 (hM : M ≠ 0) {f : P.idealSubalgebraDef_7} (hf : f ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ f ∣ (n : P.idealSubalgebraDef_7) := by
  have := (P.aux_decl_11 hM).finite
  have hI : IsIntegral ℤ f := Algebra.IsIntegral.isIntegral f
  obtain ⟨n, hn, aux_sym_1930⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem hf (Ideal.mem_span_singleton_self f) hI)
  exact ⟨n, aux_sym_1930, by simpa using Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hn)⟩

private theorem aux_ne_zero_lem_982 {k : Type} [Field k] {p : ℕ} [CharP k p] {n : ℤ} (h : ¬p ∣ n.natAbs) :
    (n : k) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff k p, Int.natCast_dvd]
  exact h

private theorem alg_hom_lem_100 {k : Type} [Field k] [Algebra P.idealSubalgebraDef_7 k] {f : P.idealSubalgebraDef_7} {n : ℤ}
    (aux_sym_875 : f ∣ (n : P.idealSubalgebraDef_7)) (hn : (n : k) ≠ 0) : IsUnit (algebraMap P.idealSubalgebraDef_7 k f) := by
  have h := map_dvd (algebraMap P.idealSubalgebraDef_7 k) aux_sym_875
  rw [map_intCast] at h
  exact isUnit_of_dvd_unit h (Ne.isUnit hn)

private theorem eq_of_ring_hom_lem_193 {S : Type*} [Ring S] {f₁ f₂ : P.idealSubalgebraDef_7 →+* S}
    (h : f₁ P.auxDef_6733 = f₂ P.auxDef_6733) : f₁ = f₂ := by
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  | algebraMap r =>
    change f₁ (algebraMap ℤ P.idealSubalgebraDef_7 r) = f₂ (algebraMap ℤ P.idealSubalgebraDef_7 r)
    rw [eq_intCast, map_intCast, map_intCast]
  | add x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ + ⟨y, hy⟩) = f₂ (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ * ⟨y, hy⟩) = f₂ (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]

private def auxDef_7928 (k : Type) [Field k] (ω : k) : Ideal (MvPolynomial P.AuxNs73 k) :=
  P.aux_decl_323.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}

section aux_sym_2892

variable {k : Type} [Field k] [Algebra P.idealSubalgebraDef_7 k]

private def mvpolyIdealRingHomDef_20 (ω : k) : P.aux_decl_310 →+* MvPolynomial P.AuxNs73 k ⧸ P.auxDef_7928 k ω :=
  Ideal.Quotient.lift P.aux_decl_323 ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem alg_hom_eq_lem_76 (ω : k) (hω : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω) (d : P.idealSubalgebraDef_7) :
    P.mvpolyIdealRingHomDef_20 ω (algebraMap P.idealSubalgebraDef_7 P.aux_decl_310 d) = algebraMap P.idealSubalgebraDef_7 _ d := by
  have h := P.eq_of_ring_hom_lem_193 (f₁ := (P.mvpolyIdealRingHomDef_20 ω).comp (algebraMap P.idealSubalgebraDef_7 P.aux_decl_310))
    (f₂ := algebraMap P.idealSubalgebraDef_7 (MvPolynomial P.AuxNs73 k ⧸ P.auxDef_7928 k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.idealSubalgebraDef_7 k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def mvpolyAlgHomDef_5 (ω : k) (hω : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω) :
    k ⊗[P.idealSubalgebraDef_7] P.aux_decl_310 →ₐ[k] MvPolynomial P.AuxNs73 k ⧸ P.auxDef_7928 k ω :=
  Algebra.TensorProduct.lift (Algebra.ofId k _)
    { P.mvpolyIdealRingHomDef_20 ω with commutes' := P.alg_hom_eq_lem_76 ω hω } fun _ _ => Commute.all _ _

private abbrev idealDef_76 (i : P.AuxNs73) : k ⊗[P.idealSubalgebraDef_7] P.aux_decl_310 := (1 : k) ⊗ₜ Ideal.Quotient.mk P.aux_decl_323 (X i)

private theorem mvpoly_ideal_lem_19 (G : MvPolynomial P.AuxNs73 ℤ) :
    aeval (P.idealDef_76 (k := k)) (MvPolynomial.map (Int.castRingHom k) G) =
      (1 : k) ⊗ₜ Ideal.Quotient.mk P.aux_decl_323 G := by
  set f := (aeval (P.idealDef_76 (k := k))).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (Algebra.TensorProduct.includeRight (R := P.idealSubalgebraDef_7) (A := k)).toRingHom.comp
    (Ideal.Quotient.mk P.aux_decl_323)
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by simp [f, f']
  exact RingHom.congr_fun h G

private theorem ring_hom_aeval_le_of_alg_hom_lem_2 (ω : k) (hω : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω) :
    P.auxDef_7928 k ω ≤ RingHom.ker (aeval (P.idealDef_76 (k := k))) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, P.mvpoly_ideal_lem_19,
      Ideal.Quotient.eq_zero_iff_mem.2 hG, TensorProduct.tmul_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub,
      P.mvpoly_ideal_lem_19, aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, sub_eq_zero]
    have h1 : Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inr P.root)) = algebraMap P.idealSubalgebraDef_7 P.aux_decl_310 P.auxDef_6733 := rfl
    refine (congrArg (fun x => (1 : k) ⊗ₜ[P.idealSubalgebraDef_7] x) h1).trans ?_
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, hω]

private def mvpolyIdealAlgHomDef_12 (ω : k) (hω : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω) :
    MvPolynomial P.AuxNs73 k ⧸ P.auxDef_7928 k ω →ₐ[k] k ⊗[P.idealSubalgebraDef_7] P.aux_decl_310 :=
  Ideal.Quotient.liftₐ _ (aeval (P.idealDef_76 (k := k))) fun _ hG => P.ring_hom_aeval_le_of_alg_hom_lem_2 ω hω hG

private theorem ideal_aeval_eq_of_mvpoly_lem_2 (ω : k) (hω : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω) (F : MvPolynomial P.AuxNs73 k) :
    P.mvpolyIdealAlgHomDef_12 ω hω (Ideal.Quotient.mk _ F) = aeval (P.idealDef_76 (k := k)) F := rfl

private theorem mvpoly_ideal_lem_9 (ω : k) (hω : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω) (a : k)
    (G : MvPolynomial P.AuxNs73 ℤ) : P.mvpolyAlgHomDef_5 ω hω (a ⊗ₜ Ideal.Quotient.mk P.aux_decl_323 G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def auxDef_8279 (ω : k) (hω : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω) :
    k ⊗[P.idealSubalgebraDef_7] P.aux_decl_310 ≃ₐ[k] MvPolynomial P.AuxNs73 k ⧸ P.auxDef_7928 k ω :=
  AlgEquiv.ofAlgHom (P.mvpolyAlgHomDef_5 ω hω) (P.mvpolyIdealAlgHomDef_12 ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.mvpoly_ideal_lem_9 ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [ideal_aeval_eq_of_mvpoly_lem_2, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [mvpoly_ideal_lem_9, ideal_aeval_eq_of_mvpoly_lem_2, P.mvpoly_ideal_lem_19, Algebra.TensorProduct.tmul_mul_tmul])

private theorem mvpoly_ideal_of_alg_hom_lem (ω : k) (hω : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω) (G : MvPolynomial P.AuxNs73 ℤ) :
    P.auxDef_8279 ω hω ((1 : k) ⊗ₜ Ideal.Quotient.mk P.aux_decl_323 G) =
      Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := by
  simp [auxDef_8279, mvpoly_ideal_lem_9]

end aux_sym_2892

private theorem aeval_eq_zero_of_mvpoly_lem_36 {σ R : Type*} [CommRing R] (w : σ → ℕ) (F : MvPolynomial σ R) :
    aeval (fun i => if w i = 0 then X i else 0) F = weightedHomogeneousComponent w 0 F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [aeval_monomial, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w u c rfl)]
    have hsum : Finsupp.weight w u = ∑ i ∈ u.support, u i * w i := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      rfl
    split_ifs with h
    · rw [monomial_eq, algebraMap_eq]
      congr 1
      refine Finsupp.prod_congr fun i hi => ?_
      have aux_sym_8999 : u i * w i = 0 := (Finset.sum_eq_zero_iff.1 (hsum ▸ h.symm)) i hi
      simp [(mul_eq_zero.1 aux_sym_8999).resolve_left (Finsupp.mem_support_iff.1 hi)]
    · obtain ⟨i, hi, hw⟩ : ∃ i ∈ u.support, u i * w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (hsum ▸ (Finset.sum_eq_zero hcon).symm)
      rw [Finsupp.prod, Finset.prod_eq_zero hi (by
        simp [right_ne_zero_of_mul hw, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem aux_lem_21706 (s : P.AuxNs73) : AuxNs4854 (P.aux_sym_257 s) (P.auxDef_10981 s) := by
  cases s with
  | inl a => exact alg_hom_lem_9 (aux_lem_8698 M a)
  | inr y => exact P.fld_2574 y

private def mvpolyAlgHomAevalDef_14 (R : Type) [CommRing R] : MvPolynomial P.AuxNs73 R →ₐ[R] MvPolynomial P.AuxNs73 R :=
  aeval fun i => if P.aux_sym_257 i = 0 then X i else 0

private theorem mem_of_mvpoly_lem_108 {G : MvPolynomial P.AuxNs73 ℤ} (hG : G ∈ P.aux_decl_323) : P.mvpolyAlgHomAevalDef_14 ℤ G ∈ P.aux_decl_323 := by
  rw [mvpolyAlgHomAevalDef_14, aeval_eq_zero_of_mvpoly_lem_36, P.aeval_iff_of_mvpoly_lem_2]
  exact aeval_eq_zero_of_mvpoly_lem_25 P.aux_lem_21706 ((P.aeval_iff_of_mvpoly_lem_2 G).1 hG) 0

private theorem eq_zero_of_mvpoly_lem_34 {G : MvPolynomial P.AuxNs73 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.aux_sym_257 d) : P.mvpolyAlgHomAevalDef_14 ℤ G = 0 := by
  classical
  rw [mvpolyAlgHomAevalDef_14, aeval_eq_zero_of_mvpoly_lem_36, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem mvpoly_lem_172 (k : Type) [CommRing k] (G : MvPolynomial P.AuxNs73 ℤ) :
    P.mvpolyAlgHomAevalDef_14 k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (P.mvpolyAlgHomAevalDef_14 ℤ G) := by
  set f := (P.mvpolyAlgHomAevalDef_14 k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (P.mvpolyAlgHomAevalDef_14 ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', mvpolyAlgHomAevalDef_14, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem ideal_of_mvpoly_lem_3 {G : MvPolynomial P.AuxNs73 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.aux_sym_257 d) {n : ℤ} (hn : n ≠ 0) :
    ¬Ideal.Quotient.mk P.aux_decl_323 G ∣ (n : P.aux_decl_310) := by
  rintro ⟨c, hc⟩
  let π := Ideal.quotientMap P.aux_decl_323 (P.mvpolyAlgHomAevalDef_14 ℤ).toRingHom fun _ h => P.mem_of_mvpoly_lem_108 h
  have h := congrArg π hc
  simp only [π, map_intCast, map_mul, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    P.eq_zero_of_mvpoly_lem_34 hd hG, map_zero, zero_mul] at h
  exact hn (Int.cast_eq_zero.1 h)

private theorem comap_le_lem_9 {k : Type} [Field k] (ω : k) :
    P.auxDef_7928 k ω ≤ (P.auxDef_7928 k ω).comap (P.mvpolyAlgHomAevalDef_14 k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, P.mvpoly_lem_172]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (P.mem_of_mvpoly_lem_108 hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : P.mvpolyAlgHomAevalDef_14 k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [mvpolyAlgHomAevalDef_14, aux_sym_257, P.fld_2542]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem mvpoly_ideal_ne_lem {k : Type} [Field k] (ω : k) [Nontrivial (MvPolynomial P.AuxNs73 k ⧸ P.auxDef_7928 k ω)]
    {G₁ G₂ : MvPolynomial P.AuxNs73 ℤ} (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.aux_sym_257 d₁ ∧
      G₂.IsWeightedHomogeneous P.aux_sym_257 d₂) :
    Ideal.span {Ideal.Quotient.mk (P.auxDef_7928 k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.auxDef_7928 k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  obtain ⟨d₁, d₂, h₁, h₂, hG₁, hG₂⟩ := hpos
  let π := Ideal.quotientMap (P.auxDef_7928 k ω) (P.mvpolyAlgHomAevalDef_14 k).toRingHom (P.comap_le_lem_9 ω)
  have aux_sym_5181 : ∀ (G : MvPolynomial P.AuxNs73 ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.aux_sym_257 d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, P.mvpoly_lem_172,
      P.eq_zero_of_mvpoly_lem_34 hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (P.auxDef_7928 k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.auxDef_7928 k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact aux_sym_5181 G₁ d₁ h₁ hG₁; exact aux_sym_5181 G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.AuxNs73 k ⧸ P.auxDef_7928 k ω) ∈ RingHom.ker π := hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private def idealRingHomDef : P.aux_decl_310 →+* P.ring :=
  (P.aux_sym_137 : P.aux_decl_310 →+* aux_sym_10545 g).codRestrict P.ring fun x => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact P.aeval_mem_of_mvpoly_lem G

private theorem aux_injective_lem_6 : Function.Injective P.idealRingHomDef := fun _ _ h =>
  P.aux_injective_lem_95 (congrArg Subtype.val h)

theorem mvpoly_aeval_ne_zero_lem {z : aux_sym_10545 g} (hz : z ∈ P.ring) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ G : MvPolynomial P.AuxNs73 ℤ, (n : aux_sym_10545 g) * z = aeval P.auxDef_10981 G := by
  rw [ring] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_ne_zero, X i, by simp⟩
  | algebraMap q =>
    refine ⟨q.den, by exact_mod_cast q.den_nz, C q.num, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast, Rat.cast_def]
    push_cast
    field_simp
  | add x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, C n₂ * G₁ + C n₁ * G₂, ?_⟩
    simp only [map_add, map_mul, map_intCast, eq_intCast]
    rw [← h₁, ← h₂]
    push_cast
    ring
  | mul x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, G₁ * G₂, ?_⟩
    rw [map_mul, ← h₁, ← h₂]
    push_cast
    ring

private theorem ring_hom_eq_lem_55 (hM : M ≠ 0) (K : Type) [Field K] [Algebra P.idealSubalgebraDef_7 K]
    [IsFractionRing P.idealSubalgebraDef_7 K] :
    ∃ e : K ⊗[P.idealSubalgebraDef_7] P.aux_decl_310 ≃+* P.ring, ∀ a : P.aux_decl_310, e ((1 : K) ⊗ₜ a) = P.idealRingHomDef a := by
  let : Algebra P.aux_decl_310 P.ring := P.idealRingHomDef.toAlgebra
  let S := Algebra.algebraMapSubmonoid P.aux_decl_310 (nonZeroDivisors P.idealSubalgebraDef_7)
  have hloc : IsLocalization S P.ring := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, d, hd, rfl⟩
      obtain ⟨n, hn, c, hc⟩ := P.aux_ne_zero_lem_341 hM (nonZeroDivisors.ne_zero hd)
      have hmul : algebraMap P.aux_decl_310 P.ring (algebraMap P.idealSubalgebraDef_7 P.aux_decl_310 d) *
          algebraMap P.aux_decl_310 P.ring (algebraMap P.idealSubalgebraDef_7 P.aux_decl_310 c) = (n : P.ring) := by
        rw [← map_mul, ← map_mul, ← hc, map_intCast, map_intCast]
      have hu : IsUnit (n : P.ring) := by
        rw [← map_intCast (algebraMap ℚ P.ring)]
        exact (Ne.isUnit (Int.cast_ne_zero.2 hn)).map _
      exact isUnit_of_mul_isUnit_left (hmul ▸ hu)
    · intro z
      obtain ⟨n, hn, G, hG⟩ := P.mvpoly_aeval_ne_zero_lem z.2
      have h_step_25156 : (n : P.idealSubalgebraDef_7) ≠ 0 := fun h => hn (by
        have h' := congrArg (algebraMap P.idealSubalgebraDef_7 P.aux_decl_310) h
        rw [map_intCast, map_zero] at h'
        exact_mod_cast h')
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, (n : P.idealSubalgebraDef_7), mem_nonZeroDivisors_of_ne_zero h_step_25156, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change (z : aux_sym_10545 g) * P.aux_sym_137 (algebraMap P.idealSubalgebraDef_7 P.aux_decl_310 (n : P.idealSubalgebraDef_7)) =
        P.aux_sym_137 (Ideal.Quotient.mk _ G)
      rw [map_intCast, map_intCast, mul_comm, hG]
      rfl
    · intro x y h
      exact ⟨1, by rw [P.aux_injective_lem_6 h]⟩
  let : Algebra P.aux_decl_310 (K ⊗[P.idealSubalgebraDef_7] P.aux_decl_310) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization S (K ⊗[P.idealSubalgebraDef_7] P.aux_decl_310) := IsLocalization.tensorRight K (nonZeroDivisors P.idealSubalgebraDef_7)
  let e := IsLocalization.algEquiv S (K ⊗[P.idealSubalgebraDef_7] P.aux_decl_310) P.ring
  refine ⟨e.toRingEquiv, fun a => ?_⟩
  have h := e.commutes a
  rw [Algebra.TensorProduct.right_algebraMap_apply] at h
  exact h

private theorem of_ideal_lem_12 {R : Type*} [CommRing R] {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (hxy : Ideal.span {x, y} ≠ ⊤) :
    RingTheory.Sequence.IsRegular R [x, y] where
  toIsWeaklyRegular := by
    have h_step_26873 : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hx, ((Submodule.quotEquivOfEq _ _ h_step_26873).isSMulRegular_congr y).2 hy⟩
  top_ne_smul h := by
    apply hxy
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [Ideal.span_insert]
    exact h.symm

private theorem of_ring_hom_lem_3 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {r : R}
    (h : IsSMulRegular R r) : IsSMulRegular S (e r) := fun x y hxy => by
  have h' : r • e.symm x = r • e.symm y := by
    simp only [smul_eq_mul] at hxy ⊢
    rw [← e.symm_apply_apply r, ← map_mul, ← map_mul, hxy]
  exact e.symm.injective (h h')

private theorem of_ideal_ring_hom_lem_15 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R)
    {r : R} (h : IsSMulRegular (R ⧸ I) r) : IsSMulRegular (S ⧸ I.map e) (e r) := by
  let q := Ideal.quotientEquiv I (I.map e) e rfl
  have key : ∀ z, e r • q z = q (r • z) := fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [q, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
    rfl
  intro x y hxy
  obtain ⟨x, rfl⟩ := q.surjective x
  obtain ⟨y, rfl⟩ := q.surjective y
  change e r • q x = e r • q y at hxy
  rw [key, key] at hxy
  rw [h (q.injective hxy)]

private theorem ideal_eq_of_ring_hom_lem_7 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (r : R) :
    (Ideal.span {r}).map e = Ideal.span {e r} := by
  rw [Ideal.map_span, Set.image_singleton]

private theorem aux_lem_13560 {R : Type*} [CommRing R] [IsDomain R] {x : R} (hx : x ≠ 0) :
    IsSMulRegular R x := fun _ _ h => mul_left_cancel₀ hx h

private theorem complex_lem_250 (aux_sym_8683 : intermediateFieldLinIndepComplexDef g M) [inst : Algebra P.idealSubalgebraDef_7 ℂ] :
    IsDomain (ℂ ⊗[P.idealSubalgebraDef_7] P.aux_decl_310) := by
  have h := P.of_ring_hom_complex_lem_69 aux_sym_8683 (algebraMap P.idealSubalgebraDef_7 ℂ)
  rwa [show (algebraMap P.idealSubalgebraDef_7 ℂ).toAlgebra = inst from Algebra.algebra_ext _ _ fun _ => rfl] at h

private theorem aux_lem_5800 (hM : M ≠ 0) (h_step_33053 : AuxNs109.idealAlgHomDef_5) (K : Type) [Field K]
    [Algebra P.idealSubalgebraDef_7 K] [IsFractionRing P.idealSubalgebraDef_7 K] {G₁ G₂ : MvPolynomial P.AuxNs73 ℤ}
    (hG₁ : G₁ ∉ P.aux_decl_323)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : aux_sym_10545 g) = aeval P.auxDef_10981 G₁ → (x₂ : aux_sym_10545 g) = aeval P.auxDef_10981 G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    {d₁ : ℕ} (hd₁ : 0 < d₁) (h_step_47807 : G₁.IsWeightedHomogeneous P.aux_sym_257 d₁) :
    ∃ f : P.idealSubalgebraDef_7, f ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra P.idealSubalgebraDef_7 F],
      IsUnit (algebraMap P.idealSubalgebraDef_7 F f) →
        IsSMulRegular (F ⊗[P.idealSubalgebraDef_7] P.aux_decl_310) ((1 : F) ⊗ₜ[P.idealSubalgebraDef_7] Ideal.Quotient.mk P.aux_decl_323 G₁) ∧
        IsSMulRegular (F ⊗[P.idealSubalgebraDef_7] P.aux_decl_310) ((1 : F) ⊗ₜ[P.idealSubalgebraDef_7] Ideal.Quotient.mk P.aux_decl_323 G₂) ∧
        IsSMulRegular ((F ⊗[P.idealSubalgebraDef_7] P.aux_decl_310) ⧸
            Ideal.span {(1 : F) ⊗ₜ[P.idealSubalgebraDef_7] Ideal.Quotient.mk P.aux_decl_323 G₁})
          ((1 : F) ⊗ₜ[P.idealSubalgebraDef_7] Ideal.Quotient.mk P.aux_decl_323 G₂) := by
  have := (P.aux_decl_11 hM).finite
  have : Algebra.FiniteType P.idealSubalgebraDef_7 P.aux_decl_310 := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : IsNoetherianRing P.idealSubalgebraDef_7 := Algebra.FiniteType.isNoetherianRing ℤ _
  obtain ⟨E, hE⟩ := P.ring_hom_eq_lem_55 hM K
  have h_step_42058 : ∀ a, E.symm (P.idealRingHomDef a) = (1 : K) ⊗ₜ a := fun a =>
    E.symm_apply_eq.2 (hE a).symm
  have h_step_30317 := hreg (P.idealRingHomDef (Ideal.Quotient.mk _ G₁)) (P.idealRingHomDef (Ideal.Quotient.mk _ G₂)) rfl rfl
  have hx₁ : P.idealRingHomDef (Ideal.Quotient.mk _ G₁) ≠ 0 := fun h =>
    hG₁ (Ideal.Quotient.eq_zero_iff_mem.1 (P.aux_injective_lem_6 (h.trans (map_zero _).symm)))
  have hx₂ : P.idealRingHomDef (Ideal.Quotient.mk _ G₂) ≠ 0 := by
    intro h
    rw [h] at h_step_30317
    have h_step_42554 : (1 : P.ring ⧸ Ideal.span {P.idealRingHomDef (Ideal.Quotient.mk _ G₁)}) = 0 :=
      h_step_30317 (a₁ := 1) (a₂ := 0) (by simp)
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h_step_42554
    obtain ⟨v, aux_sym_6589⟩ := h_step_42554
    obtain ⟨n, hn, H, hH⟩ := P.mvpoly_aeval_ne_zero_lem v.2
    refine P.ideal_of_mvpoly_lem_3 hd₁ h_step_47807 hn ⟨Ideal.Quotient.mk _ H, P.aux_injective_lem_95 ?_⟩
    have hv' := congrArg (fun w : P.ring => (n : aux_sym_10545 g) * (w : aux_sym_10545 g)) aux_sym_6589
    simp only [Subalgebra.coe_one, mul_one, Subalgebra.coe_mul] at hv'
    rw [map_intCast, map_mul, hv', P.aux_eq_lem_3004 H, ← hH]
    change (n : aux_sym_10545 g) * (P.aux_sym_137 (Ideal.Quotient.mk _ G₁) * v) =
      P.aux_sym_137 (Ideal.Quotient.mk _ G₁) * ((n : aux_sym_10545 g) * v)
    ring
  have r₁ := of_ring_hom_lem_3 E.symm (aux_lem_13560 hx₁)
  have r₂ := of_ring_hom_lem_3 E.symm (aux_lem_13560 hx₂)
  have r₃ := of_ideal_ring_hom_lem_15 E.symm _ h_step_30317
  rw [ideal_eq_of_ring_hom_lem_7, h_step_42058] at r₃
  rw [h_step_42058] at r₁ r₂ r₃
  exact h_step_33053 P.idealSubalgebraDef_7 K P.aux_decl_310 _ _ r₁ r₂ r₃

end AuxNs3551

theorem AuxNs3551.aux_lem_28257 (h_step_33053 : AuxNs109.idealAlgHomDef_5) (aux_sym_8683 : intermediateFieldLinIndepComplexDef g M)
    (P : AuxNs3551 g M) (s : Finset (MvPolynomial P.AuxNs73 ℤ)) (hs : ∀ G ∈ s, G ∉ P.aux_decl_323)
    (G₁ G₂ : MvPolynomial P.AuxNs73 ℤ) (hG₁ : G₁ ∉ P.aux_decl_323)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : aux_sym_10545 g) = aeval P.auxDef_10981 G₁ → (x₂ : aux_sym_10545 g) = aeval P.auxDef_10981 G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.aux_sym_257 d₁ ∧
      G₂.IsWeightedHomogeneous P.aux_sym_257 d₂) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        let J : Ideal (MvPolynomial P.AuxNs73 k) := P.aux_decl_323.map (MvPolynomial.map (Int.castRingHom k)) ⊔
          Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}
        J.IsPrime ∧ (∀ G ∈ s, MvPolynomial.map (Int.castRingHom k) G ∉ J) ∧
          RingTheory.Sequence.IsRegular (MvPolynomial P.AuxNs73 k ⧸ J)
            [Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₁),
              Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₂)] := by
  classical
  rcases eq_or_ne M 0 with rfl | hM
  · refine ⟨1, one_pos, fun p _ _ => ⟨?_, fun k _ _ ω hω => ?_⟩⟩
    · simp
    · simp at hω
  have := P.aux_lem_25643
  have := (P.aux_decl_11 hM).finite
  have : Algebra.FiniteType P.idealSubalgebraDef_7 P.aux_decl_310 := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨a₀, ha₀, hdom⟩ := AuxNs5190.alg_hom_ne_zero_lem_46.{0, 0, 0, 0, 0} ℤ P.idealSubalgebraDef_7 P.aux_decl_310 ℂ
    fun {_} _ => P.complex_lem_250 aux_sym_8683
  have hs' : ∀ G ∈ s, ∃ n : ℤ, n ≠ 0 ∧ ∀ (k : Type) [Field k] [Algebra P.idealSubalgebraDef_7 k], (n : k) ≠ 0 →
      (1 : k) ⊗ₜ[P.idealSubalgebraDef_7] Ideal.Quotient.mk P.aux_decl_323 G ∈ nonZeroDivisors (k ⊗[P.idealSubalgebraDef_7] P.aux_decl_310) := by
    intro G hG
    have hnz : Ideal.Quotient.mk P.aux_decl_323 G ∈ nonZeroDivisors P.aux_decl_310 :=
      mem_nonZeroDivisors_of_ne_zero fun h => hs G hG (Ideal.Quotient.eq_zero_iff_mem.1 h)
    obtain ⟨f, hf, H⟩ := AuxNs5190.alg_hom_ne_zero_lem_27 (A := P.idealSubalgebraDef_7) hnz
    obtain ⟨n, hn, aux_sym_875⟩ := P.aux_ne_zero_lem_341 hM hf
    exact ⟨n, hn, fun k _ _ hk => H k (P.alg_hom_lem_100 aux_sym_875 hk)⟩
  choose! h_step_2443 h_step_22317 aux_sym_4730 using hs'
  obtain ⟨d₁, d₂, hd₁, hd₂, h_step_47807, h_step_25316⟩ := hpos
  obtain ⟨f, hf, aux_sym_7051⟩ := P.aux_lem_5800 hM h_step_33053 (FractionRing P.idealSubalgebraDef_7) hG₁ hreg hd₁ h_step_47807
  obtain ⟨aux_sym_1319, aux_sym_6672, h_step_12384⟩ := P.aux_ne_zero_lem_341 hM hf
  refine ⟨8 * M ^ 2 * a₀.natAbs * (∏ G ∈ s, (h_step_2443 G).natAbs) * aux_sym_1319.natAbs, ?_, fun p hp h_step_13302 => ?_⟩
  · refine Nat.pos_of_ne_zero ?_
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, pow_eq_zero_iff', hM, false_and, Int.natAbs_eq_zero,
      ha₀, aux_sym_6672, Finset.prod_eq_zero_iff, false_or, or_false, not_exists, not_and]
    exact fun G hG => h_step_22317 G hG
  have hp0 : ¬p ∣ 8 * M ^ 2 := fun h => h_step_13302 (((h.mul_right _).mul_right _).mul_right _)
  have hpa : ¬p ∣ a₀.natAbs := fun h => h_step_13302 (((h.mul_left _).mul_right _).mul_right _)
  have h_step_7780 : ∀ G ∈ s, ¬p ∣ (h_step_2443 G).natAbs := fun G hG h =>
    h_step_13302 (((h.trans (Finset.dvd_prod_of_mem (fun G => (h_step_2443 G).natAbs) hG)).mul_left _).mul_right _)
  have hpf : ¬p ∣ aux_sym_1319.natAbs := fun h => h_step_13302 (h.mul_left _)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  intro J
  let : Algebra P.idealSubalgebraDef_7 k := (P.algHomAevalDef_4 hM ω hω).toRingHom.toAlgebra
  have h_step_14005 : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω := P.eq_of_poly_aeval_lem_5 hM ω hω
  let e := (P.auxDef_8279 ω h_step_14005).toRingEquiv
  have he : ∀ G, e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.aux_decl_323 G) =
      Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G) := P.mvpoly_ideal_of_alg_hom_lem ω h_step_14005
  have hT : IsDomain (k ⊗[P.idealSubalgebraDef_7] P.aux_decl_310) := hdom k (by
    rw [eq_intCast, map_intCast]
    exact AuxNs3551.aux_ne_zero_lem_982 hpa)
  have : Nontrivial (k ⊗[P.idealSubalgebraDef_7] P.aux_decl_310) := hT.toNontrivial
  have : IsDomain (MvPolynomial P.AuxNs73 k ⧸ P.auxDef_7928 k ω) := MulEquiv.isDomain _ e.symm.toMulEquiv
  refine ⟨(Ideal.Quotient.isDomain_iff_prime (P.auxDef_7928 k ω)).1 this, fun G hG hmem => ?_, ?_⟩
  · have h0 : e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.aux_decl_323 G) = 0 := by
      rw [he]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
    exact nonZeroDivisors.ne_zero (aux_sym_4730 G hG k (AuxNs3551.aux_ne_zero_lem_982 (h_step_7780 G hG)))
      (e.injective (h0.trans (map_zero e).symm))
  · obtain ⟨s₁, -, s₃⟩ := aux_sym_7051 k (P.alg_hom_lem_100 h_step_12384 (AuxNs3551.aux_ne_zero_lem_982 hpf))
    refine of_ideal_lem_12 ?_ ?_ (P.mvpoly_ideal_ne_lem ω ⟨d₁, d₂, hd₁, hd₂, h_step_47807, h_step_25316⟩)
    · rw [← he]
      exact of_ring_hom_lem_3 e s₁
    · have h := of_ideal_ring_hom_lem_15 e _ s₃
      rwa [ideal_eq_of_ring_hom_lem_7, he, he] at h

end aux_sym_5167.aux_sym_6953
