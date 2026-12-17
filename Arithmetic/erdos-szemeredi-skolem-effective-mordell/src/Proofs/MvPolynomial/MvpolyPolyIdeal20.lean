module
public import Proofs.Derivation.DerivationKaehlerMvpoly7
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3551

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ} (P : AuxNs3551 g M)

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

section aux_sym_2892

variable {k : Type} [Field k] [Algebra P.idealSubalgebraDef_7 k]

private def mvpolyIdealRingHomDef_20 (ω : k) : P.aux_decl_310 →+* MvPolynomial P.AuxNs73 k ⧸ AuxNs5683.mvpolyIdealDef_47 P k ω :=
  Ideal.Quotient.lift P.aux_decl_323 ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem alg_hom_eq_lem_76 (ω : k) (hω : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω) (d : P.idealSubalgebraDef_7) :
    P.mvpolyIdealRingHomDef_20 ω (algebraMap P.idealSubalgebraDef_7 P.aux_decl_310 d) = algebraMap P.idealSubalgebraDef_7 _ d := by
  have h := P.eq_of_ring_hom_lem_193 (f₁ := (P.mvpolyIdealRingHomDef_20 ω).comp (algebraMap P.idealSubalgebraDef_7 P.aux_decl_310))
    (f₂ := algebraMap P.idealSubalgebraDef_7 (MvPolynomial P.AuxNs73 k ⧸ AuxNs5683.mvpolyIdealDef_47 P k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.idealSubalgebraDef_7 k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def mvpolyAlgHomDef_5 (ω : k) (hω : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω) :
    k ⊗[P.idealSubalgebraDef_7] P.aux_decl_310 →ₐ[k] MvPolynomial P.AuxNs73 k ⧸ AuxNs5683.mvpolyIdealDef_47 P k ω :=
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

private theorem ring_hom_aeval_le_of_alg_hom_lem (ω : k) (hω : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω) :
    AuxNs5683.mvpolyIdealDef_47 P k ω ≤ RingHom.ker (aeval (P.idealDef_76 (k := k))) := by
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
    MvPolynomial P.AuxNs73 k ⧸ AuxNs5683.mvpolyIdealDef_47 P k ω →ₐ[k] k ⊗[P.idealSubalgebraDef_7] P.aux_decl_310 :=
  Ideal.Quotient.liftₐ _ (aeval (P.idealDef_76 (k := k))) fun _ hG => P.ring_hom_aeval_le_of_alg_hom_lem ω hω hG

private theorem ideal_aeval_eq_of_mvpoly_lem_2 (ω : k) (hω : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω)
    (F : MvPolynomial P.AuxNs73 k) :
    P.mvpolyIdealAlgHomDef_12 ω hω (Ideal.Quotient.mk _ F) = aeval (P.idealDef_76 (k := k)) F := rfl

private theorem mvpoly_ideal_lem_9 (ω : k) (hω : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω) (a : k)
    (G : MvPolynomial P.AuxNs73 ℤ) : P.mvpolyAlgHomDef_5 ω hω (a ⊗ₜ Ideal.Quotient.mk P.aux_decl_323 G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def auxDef_8279 (ω : k) (hω : algebraMap P.idealSubalgebraDef_7 k P.auxDef_6733 = ω) :
    k ⊗[P.idealSubalgebraDef_7] P.aux_decl_310 ≃ₐ[k] MvPolynomial P.AuxNs73 k ⧸ AuxNs5683.mvpolyIdealDef_47 P k ω :=
  AlgEquiv.ofAlgHom (P.mvpolyAlgHomDef_5 ω hω) (P.mvpolyIdealAlgHomDef_12 ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.mvpoly_ideal_lem_9 ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [ideal_aeval_eq_of_mvpoly_lem_2, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [mvpoly_ideal_lem_9, ideal_aeval_eq_of_mvpoly_lem_2, P.mvpoly_ideal_lem_19, Algebra.TensorProduct.tmul_mul_tmul])

end aux_sym_2892

end aux_sym_5167.aux_sym_6953.AuxNs3551

namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped TensorProduct

variable {g M : ℕ}

theorem complex_of_poly_aeval_lem (h_step_52168 : auxDef_2144 g M) (P : AuxNs3551 g M) (ω : ℂ)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : (mvpolyIdealDef_47 P ℂ ω).IsPrime := by
  have hM : M ≠ 0 := h_step_52168.2.1.ne'
  have aux_sym_8683 : intermediateFieldLinIndepComplexDef g M := h_step_52168.2.2.2.2.2.2.1
  let : Algebra P.idealSubalgebraDef_7 ℂ := (P.algHomAevalDef_4 hM ω hω).toRingHom.toAlgebra
  have h_step_14005 : algebraMap P.idealSubalgebraDef_7 ℂ P.auxDef_6733 = ω := P.eq_of_poly_aeval_lem_5 hM ω hω
  have hT : IsDomain (ℂ ⊗[P.idealSubalgebraDef_7] P.aux_decl_310) := P.of_ring_hom_complex_lem_69 aux_sym_8683 (algebraMap P.idealSubalgebraDef_7 ℂ)
  have : IsDomain (MvPolynomial P.AuxNs73 ℂ ⧸ mvpolyIdealDef_47 P ℂ ω) :=
    MulEquiv.isDomain _ (P.auxDef_8279 ω h_step_14005).toRingEquiv.symm.toMulEquiv
  exact (Ideal.Quotient.isDomain_iff_prime _).1 this

theorem aeval_mem_of_mvpoly_alg_hom_lem_4 {P : AuxNs3551 g M} {σ₀ : aux_sym_10374 g 2 → aux_sym_10374 g M}
    {n₂ : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ} (h_step_16059 : aux_decl_732 P σ₀ n₂) (G₁ G₂ : MvPolynomial P.AuxNs73 ℤ)
    (h₁ : aeval P.auxDef_10981 G₁ = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ₀).1)
    (h₂ : aeval P.auxDef_10981 G₂ = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n₂)) :
    ∀ x ∈ subalgebraDef_35 fun l => localizationRingHomDef_4 g (P.auxDef_10981 l),
      aeval (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) G₂ * x / aeval (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) G₁ ∈
        subalgebraDef_35 (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) →
      x / aeval (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) G₁ ∈ subalgebraDef_35 fun l => localizationRingHomDef_4 g (P.auxDef_10981 l) := by
  let φ : aux_sym_10545 g →+* auxDef_9557 g := localizationRingHomDef_4 g
  let f : aux_sym_10545 g →ₐ[ℚ] auxDef_9557 g := { toRingHom := φ, commutes' := φ.map_rat_algebraMap }
  have hfi : Function.Injective f := φ.injective
  have aux_sym_1515 : ∀ G : MvPolynomial P.AuxNs73 ℤ,
      aeval (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) G = f (aeval P.auxDef_10981 G) := fun G => by
    change _ = (f.restrictScalars ℤ) _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have h_step_35653 : subalgebraDef_35 (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) = P.ring.map f := by
    rw [AuxNs3551.ring, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  obtain ⟨-, -, -, -, hreg⟩ := h_step_16059
  intro x hx aux_sym_2075
  rw [aux_sym_1515, aux_sym_1515] at aux_sym_2075
  rw [aux_sym_1515]
  rw [h_step_35653] at hx aux_sym_2075 ⊢
  by_cases h0 : f (aeval P.auxDef_10981 G₁) = 0
  · rw [h0, div_zero]
    exact zero_mem _
  obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
  obtain ⟨b, hb, hbx⟩ := Subalgebra.mem_map.1 aux_sym_2075
  have hab : aeval P.auxDef_10981 G₂ * a = aeval P.auxDef_10981 G₁ * b := by
    apply hfi
    rw [map_mul, map_mul, hbx, mul_div_cancel₀ _ h0]
  let x₁ : P.ring := ⟨_, P.aeval_mem_of_mvpoly_lem G₁⟩
  let x₂ : P.ring := ⟨_, P.aeval_mem_of_mvpoly_lem G₂⟩
  have hq : Ideal.Quotient.mk (Ideal.span {x₁}) ⟨a, ha⟩ = 0 := by
    refine hreg x₁ x₂ h₁ h₂ ?_
    beta_reduce
    rw [smul_zero, smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨⟨b, hb⟩, Subtype.ext hab⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hq)
  have ha' : a = aeval P.auxDef_10981 G₁ * z := congrArg Subtype.val hz
  rw [ha', map_mul, mul_div_cancel_left₀ _ h0]
  exact Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩

end aux_sym_5167.aux_sym_6953.AuxNs5683
