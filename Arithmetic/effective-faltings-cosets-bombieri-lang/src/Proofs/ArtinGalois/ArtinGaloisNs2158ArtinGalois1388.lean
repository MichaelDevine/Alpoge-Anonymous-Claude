module
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe
public import Proofs.ArtinGalois.ArtinGaloisNs2158PolynomialRingsEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Mathlib.FieldTheory.AlgebraicClosure
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.PolynomialRings.ArtinGaloisNs2158PolynomialRingsInj

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2158
open MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs1216

variable (S : MatrixLinearNs708) {K₀ L Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]


def artinGaloisDef_1388 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {τ : Type} (u : τ → Ω) : IntermediateField S.E Ω :=
  (_root_.algebraicClosure (gen u) Ω).toSubfield.toIntermediateField fun e => by
    haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
    show algebraMap S.E Ω e ∈ _root_.algebraicClosure (gen u) Ω
    rw [mem_algebraicClosure_iff]
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algebraMap (A := Ω)).tower_top (gen u)

theorem artin_galois_iff_lem_650 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {τ : Type} (u : τ → Ω) (z : Ω) : z ∈ artinGaloisDef_1388 S u ↔ IsAlgebraic (gen u) z :=
  mem_algebraicClosure_iff

theorem artin_galois_prop_lem_28 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] {τ : Type} {v : τ → Ω}
    (core_arithmetic_eq_lem_15176 : AlgebraicIndependent ℚ v) {x : Ω} (h : IsAlgebraic (IntermediateField.adjoin S.E (Set.range v)) x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff] at h ⊢
  by_contra hx
  have h1 : AlgebraicIndependent ℚ (fun o : Option τ => o.elim x v) := (core_arithmetic_eq_lem_15176.option_iff_transcendental x).2 hx
  have h2 := (MatrixLinearNs708.artin_galois_iff_lem_510 S (L := Ω) _).2 h1
  exact ((((MatrixLinearNs708.artin_galois_iff_lem_510 S (L := Ω) v).2 core_arithmetic_eq_lem_15176).option_iff_transcendental x).1 h2) h

theorem poly_mem_lem_28 {Ω : Type} [Field Ω] (K : Subfield Ω) {σ : Type} (y : σ → Ω) (hy : ∀ s, y s ∈ K)
    (p : MvPolynomial σ ℤ) : aeval y p ∈ K := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem K a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy s)

theorem combinatorics_graph_eq_lem_2268 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) : f (aeval x p) = aeval (fun s => f (x s)) p :=
  (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 f.toIntAlgHom x p).symm

theorem mvpoly_poly_eq_lem_1850 {σ τ : Type} (f : σ → τ) (p : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ τ (rename (Option.map f) p) = Polynomial.map (rename f : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial τ ℤ).toRingHom (optionEquivLeft ℤ σ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem polynomial_rings_exists_lem_798 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (h_eq_hyp_2758 : PolynomialRingsNs1250 G) {g : ℕ} {θ : S.k}
    (hS : S.PolynomialRingsNs1340 g θ) (Z : S.G.CoreArithmeticNs62 K₀) (h_eq_hyp_7248 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (IsConvexMeasureExistsPred82 : S.PolynomialRingsNs1212 g Z h_eq_hyp_7248 ζ T₀) (δ : S.G.CoreArithmeticNs62 L) (o : Fin (S.r + 1))
    (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1))) (hδ : S.PolynomialRingsNs1212 g δ o b T)
    (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω) (wittSubspaceDef_1026 : Fin (S.r + 1) → Ω) (t : Finset (Fin (S.r + 1)))
    (hxh : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).ConvexMeasureNs74 wittSubspaceDef_1026) (hxo : wittSubspaceDef_1026 h_eq_hyp_7248 = 1)
    (h_step_hyp_9010 : PolynomialRingsNs808 S.E ζ wittSubspaceDef_1026) (h_step_hyp_54612 : PolynomialRingsNs808 S.E wittSubspaceDef_1026 ζ) (h_subset_hyp_256 : t ⊆ T₀)
    (h_eq_hyp_7176 : AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => wittSubspaceDef_1026 s) fun s : t => i₀ (ζ s)))
    (hva : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => wittSubspaceDef_1026 s) fun s : t => i₀ (ζ s)))) (i₀ (ζ l)) ∧
        IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => wittSubspaceDef_1026 s) fun s : t => i₀ (ζ s)))) (i₁ (b l)))
    (hyi : AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s))) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra S.k C) (_ : Algebra S.E C) (_ : IsScalarTower S.k S.E C)
      (_ : Algebra C Ω) (_ : IsScalarTower S.E C Ω) (_ : IsScalarTower S.k C Ω) (κ : S.G.CoreArithmeticNs62 C)
      (IsNormNormLePred : Fin (S.r + 1) → C) (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)),
      κ.ConvexMeasureNs74 IsNormNormLePred ∧ IsNormNormLePred h_eq_hyp_7248 = 1 ∧ (∀ l, PolynomialRingsNs1488 (G^[40] g) (R l)) ∧ (∀ l, aeval ζ (R l).leadingCoeff ≠ 0) ∧
      (∀ l, (R l).eval₂ (aeval wittSubspaceDef_1026).toRingHom (algebraMap C Ω (IsNormNormLePred l)) = 0) ∧
      (∀ l, IsAlgebraic (IntermediateField.adjoin S.E (IsNormNormLePred '' ↑(T₀ \ t))) (IsNormNormLePred l)) ∧
      δ.Specialises S.E ((S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ) -
        S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ) := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.k Ω).injective
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hZc := IsConvexMeasureExistsPred82.1
  have h_step_hyp_5646 := IsConvexMeasureExistsPred82.2.1
  have h_step_hyp_14122 := IsConvexMeasureExistsPred82.2.2.1
  have hbc := hδ.1
  have h_tendsto_hyp_68 := hδ.2.1
  have h_step_hyp_53530 : S.r + 1 ≤ g := by obtain ⟨_, hd, -⟩ := hS; exact hd.2.2.2.1
  choose H h_ne_zero_hyp_280 h_step_hyp_60686 h_step_hyp_24646 using IsConvexMeasureExistsPred82.2.2.2
  let lead : Fin (S.r + 1) → MvPolynomial T₀ ℤ := fun l => (optionEquivLeft ℤ T₀ (H l)).leadingCoeff
  have h_ne_zero_hyp_1492 : ∀ l, lead l ≠ 0 := fun l => by
    simp only [lead, ne_eq, Polynomial.leadingCoeff_eq_zero]
    exact fun h => h_ne_zero_hyp_280 l ((optionEquivLeft ℤ T₀).injective (h.trans (map_zero _).symm))
  have h_step_hyp_11796 : ∀ l, Bounded2 g (lead l) := fun l => (h_step_hyp_60686 l).coeff_eq_of_mvpoly_poly_lem_288 _
  let ζ' : Fin (S.r + 1) → Ω := fun l => i₀ (ζ l)
  let b₁ : Fin (S.r + 1) → Ω := fun l => i₁ (b l)
  have hi₀ : Function.Injective i₀ := i₀.toRingHom.injective
  have h_step_hyp_25234 : ∀ l, aeval (fun s : T₀ => ζ' s) (lead l) ≠ 0 := fun l => by
    have h := artin_galois_ne_zero_of_mvpoly_poly_lem_22 h_step_hyp_14122 (h_ne_zero_hyp_1492 l)
    intro h0
    apply h
    apply hi₀
    rw [map_zero, ← h0]
    exact (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (i₀.restrictScalars ℤ) _ _).symm
  let u₀ : T₀ → Ω := fun s => wittSubspaceDef_1026 s
  have hxi : AlgebraicIndependent S.E u₀ := h_eq_hyp_7176.comp Sum.inl Sum.inl_injective
  have h_step_hyp_29674 : AlgebraicIndependent ℚ u₀ := (MatrixLinearNs708.artin_galois_iff_lem_510 S u₀).1 hxi
  have hxs : ∀ l, AlgOfSize g u₀ (wittSubspaceDef_1026 l) := fun l => by
    refine ⟨H l, h_ne_zero_hyp_280 l, h_step_hyp_60686 l, ?_⟩
    have e : ∀ {K : Type} [CommRing K] (f : Fin (S.r + 1) → K),
        (fun o : Option T₀ => o.elim (f l) fun s : T₀ => f s) =
          f ∘ fun o : Option T₀ => o.elim l Subtype.val := fun f => by
      funext o
      cases o <;> rfl
    have h1 := h_step_hyp_9010 (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun o : Option T₀ => o.elim l Subtype.val) (H l)))
      (by rw [aeval_map_algebraMap, aeval_rename, ← e ζ]; exact h_step_hyp_24646 l)
    rw [aeval_map_algebraMap, aeval_rename, ← e wittSubspaceDef_1026] at h1
    exact h1
  let MatrixLinearNs730 : IntermediateField S.E Ω := artinGaloisDef_1388 S u₀
  haveI det_ne_zero_fld : IsScalarTower S.k MatrixLinearNs730 Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hxC : ∀ l, wittSubspaceDef_1026 l ∈ MatrixLinearNs730 := fun l => (artin_galois_iff_lem_650 S u₀ _).2 (artin_galois_prop_lem_1890 h_step_hyp_29674 (hxs l))
  let u : T₀ → MatrixLinearNs730 := fun s => ⟨wittSubspaceDef_1026 s, hxC s⟩
  let tt : t → Ω := fun s => ζ' s
  let w : Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1) → Ω :=
    Sum.elim ζ' (Sum.elim b₁ fun l => (aeval (fun s : T₀ => ζ' s) (lead l))⁻¹)
  let y : T₀ ⊕ T → Ω := Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)
  have h_step_hyp_7528 : AlgebraicIndependent ℚ y := (MatrixLinearNs708.artin_galois_iff_lem_510 S y).1 hyi
  obtain ⟨h_eq_hyp_3936, artin_galois_le_lem_2234, matrixLinearDef_1608, h_step_hyp_56670⟩ := polynomial_rings_prop_lem_602 S hG hT hS Z h_eq_hyp_7248 ζ T₀ IsConvexMeasureExistsPred82 δ o b T hδ i₀ i₁ wittSubspaceDef_1026 hxh hxo h_step_hyp_7528
  let v : T₀ ⊕ t → Ω := Sum.elim (fun s => algebraMap MatrixLinearNs730 Ω (u s)) tt
  have h_step_hyp_46874 : AlgebraicIndependent ℚ v := (MatrixLinearNs708.artin_galois_iff_lem_510 S v).1 h_eq_hyp_7176
  have hT₀ : Fintype.card T₀ ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T₀).trans (by simp)
  have h_mem_hyp_1064 : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T).trans (by simp)
  have htc : Fintype.card t ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ t).trans (by simp)
  have h5 : 5 * g ≤ G^[4] g := by
    have h1 := hG.core_arithmetic_le_lem_2840 g
    have h2 := hG.core_arithmetic_le_lem_262 2 g
    have := hG.tensor_liouville_le_lem_8 (i := 2) (b := g) (x := 5) (y := g) (by omega) h2
    exact this.trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  have hσ : Fintype.card (T₀ ⊕ T) ≤ G^[4] g := by rw [Fintype.card_sum]; omega
  have hτ : Fintype.card (T₀ ⊕ t) + 1 ≤ G^[4] g := by rw [Fintype.card_sum]; omega
  have hvs : ∀ i, AlgOfSize (G^[4] g) y (v i) := by
    rintro (s | s)
    · exact matrixLinearDef_1608 s
    · exact h_eq_hyp_3936 s
  let F : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range v)
  have hwa : ∀ j, IsAlgebraic F (w j) := by
    have hmem : ∀ l, ζ' l ∈ _root_.algebraicClosure F Ω := fun l => mem_algebraicClosure_iff.2 (hva l).1
    rintro (l | l | l)
    · exact (hva l).1
    · exact (hva l).2
    · refine mem_algebraicClosure_iff.1 (inv_mem ?_)
      exact poly_mem_lem_28 (_root_.algebraicClosure F Ω).toSubfield (fun s : T₀ => ζ' s) (fun s => hmem s) (lead l)
  have log_height_finrank_log_le_lem_8 : ∀ j, AlgOfSize (G (G^[4] g)) v (w j) := by
    rintro (l | l | l)
    · exact artin_galois_prop_of_card_lem_20 hT.1.2.2.1 h_step_hyp_7528 hσ hτ hvs (h_eq_hyp_3936 l) (artin_galois_prop_lem_28 S h_step_hyp_46874 (hwa (.inl l)))
    · exact artin_galois_prop_of_card_lem_20 hT.1.2.2.1 h_step_hyp_7528 hσ hτ hvs (artin_galois_le_lem_2234 l) (artin_galois_prop_lem_28 S h_step_hyp_46874 (hwa (.inr (.inl l))))
    · exact artin_galois_prop_of_card_lem_20 hT.1.2.2.1 h_step_hyp_7528 hσ hτ hvs (h_step_hyp_56670 (lead l) (h_step_hyp_11796 l) (h_step_hyp_25234 l))
        (artin_galois_prop_lem_28 S h_step_hyp_46874 (hwa (.inr (.inr l))))
  have h_card_hyp_26 : Fintype.card T₀ + Fintype.card t +
      Fintype.card (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) ≤ G (G^[4] g) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have := hG.core_arithmetic_le_lem_36 (G^[4] g)
    omega
  have h_mem_hyp_2968 : ∀ z, z ∈ (algebraMap MatrixLinearNs730 Ω).range ↔ IsAlgebraic (gen fun i => algebraMap MatrixLinearNs730 Ω (u i)) z := by
    intro z
    constructor
    · rintro ⟨z', rfl⟩
      exact (artin_galois_iff_lem_650 S u₀ _).1 z'.2
    · intro h
      exact ⟨⟨z, (artin_galois_iff_lem_650 S u₀ z).2 h⟩, rfl⟩
  obtain ⟨a, ha0, h_tot_deg_le_hyp_24, h_step_hyp_31558⟩ := h_eq_hyp_2758 (G (G^[4] g)) Ω MatrixLinearNs730 T₀ t _ u tt w h_card_hyp_26 h_step_hyp_46874 h_mem_hyp_2968 log_height_finrank_log_le_lem_8
  obtain ⟨c, hcle, hc0⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 ha0
  obtain ⟨w', h_step_hyp_9588, hspec⟩ := h_step_hyp_31558 (G (G (G^[4] g))) c (hG.core_arithmetic_le_lem_36 _).le (fun i => (hcle i).trans h_tot_deg_le_hyp_24) hc0
  let absDef_436 : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → Ω := Sum.elim tt w
  let h_step_hyp_2298 : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → Ω :=
    fun j => algebraMap MatrixLinearNs730 Ω (Sum.elim (fun i => (c i : MatrixLinearNs730)) w' j)
  have h_step_hyp_30448 : ∀ q : MvPolynomial (t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1))) MatrixLinearNs730, aeval absDef_436 q = 0 → aeval h_step_hyp_2298 q = 0 := by
    intro q hq
    exact (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (IsScalarTower.toAlgHom MatrixLinearNs730 MatrixLinearNs730 Ω) _ q).trans (by rw [hspec q hq, map_zero])
  obtain ⟨φ, hφ⟩ := MatrixLinearNs2620.mvpoly_poly_eq_lem_324 (E := MatrixLinearNs730) absDef_436 h_step_hyp_2298 h_step_hyp_30448
  let A : Subalgebra MatrixLinearNs730 Ω :=
    (aeval absDef_436 : MvPolynomial (t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1))) MatrixLinearNs730 →ₐ[MatrixLinearNs730] Ω).range
  let el : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → A := fun j => ⟨absDef_436 j, X j, aeval_X absDef_436 j⟩
  let h_step_hyp_43428 : A →ₐ[S.E] Ω := A.val.restrictScalars S.E
  let h_step_hyp_10372 : A →ₐ[S.E] Ω := φ.restrictScalars S.E
  have h_lt_hyp_1496 : Function.Injective h_step_hyp_43428 := Subtype.val_injective
  letI : Algebra S.k A := ((algebraMap S.E A).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h_step_hyp_7094 : Fin (S.r + 1) → A := fun l => el (.inr (.inl l))
  let artin_galois_le_lem_2990 : Fin (S.r + 1) → A := fun l => el (.inr (.inr (.inl l)))
  let IsNormNormLePred : Fin (S.r + 1) → MatrixLinearNs730 := fun l => w' (.inl l)
  have h_step_hyp_21298 : ∀ l, φ (h_step_hyp_7094 l) = algebraMap MatrixLinearNs730 Ω (IsNormNormLePred l) := fun l => hφ _
  have h_eq_hyp_1516 : ∀ {σ : Type} (e : σ → A) (p : MvPolynomial σ S.k),
      φ (aeval e p) = aeval (fun s => φ (e s)) p := fun e p =>
    (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (h_step_hyp_10372.restrictScalars S.k) e p).symm
  have h_step_hyp_17572 : ∀ {σ : Type} (e : σ → A) (p : MvPolynomial σ S.k),
      ((aeval e p : A) : Ω) = aeval (fun s => (e s : Ω)) p := fun e p =>
    (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (h_step_hyp_43428.restrictScalars S.k) e p).symm
  have h_step_hyp_59830 : ∀ i, aeval h_step_hyp_7094 (S.ρ i) = 0 := fun i => Subtype.ext (by
    rw [h_step_hyp_17572]
    exact (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (i₀.restrictScalars S.k) ζ (S.ρ i)).trans
      (by simp [hZc.2.2 i]))
  have h_step_hyp_44466 : ∀ i, aeval artin_galois_le_lem_2990 (S.ρ i) = 0 := fun i => Subtype.ext (by
    rw [h_step_hyp_17572]
    exact (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (i₁.restrictScalars S.k) b (S.ρ i)).trans
      (by simp [hbc.2.2 i]))
  have h_step_hyp_39216 : ∀ i, aeval IsNormNormLePred (S.ρ i) = 0 := fun i => by
    apply (algebraMap MatrixLinearNs730 Ω).injective
    rw [map_zero]
    refine (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (IsScalarTower.toAlgHom S.k MatrixLinearNs730 Ω) IsNormNormLePred (S.ρ i)).symm.trans ?_
    have e : (fun l => IsScalarTower.toAlgHom S.k MatrixLinearNs730 Ω (IsNormNormLePred l)) = fun l => φ (h_step_hyp_7094 l) :=
      funext fun l => (h_step_hyp_21298 l).symm
    rw [e, ← h_eq_hyp_1516, h_step_hyp_59830 i, map_zero]
  have h_step_hyp_11470 : h_step_hyp_7094 h_eq_hyp_7248 = 1 := Subtype.ext (by show i₀ (ζ h_eq_hyp_7248) = 1; rw [hZc.2.1, map_one])
  have h_step_hyp_49120 : IsNormNormLePred h_eq_hyp_7248 = 1 := (algebraMap MatrixLinearNs730 Ω).injective (by rw [← h_step_hyp_21298, h_step_hyp_11470, map_one, map_one])
  obtain ⟨κ, hκ⟩ : ∃ κ : S.G.CoreArithmeticNs62 MatrixLinearNs730, κ.ConvexMeasureNs74 IsNormNormLePred :=
    CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous h_step_hyp_39216 ⟨h_eq_hyp_7248, hZc.1, by rw [h_step_hyp_49120]; exact one_ne_zero⟩
  have h_step_hyp_13026 : artin_galois_le_lem_2990 o = 1 := Subtype.ext (by show i₁ (b o) = 1; rw [hbc.2.1, map_one])
  obtain ⟨h_step_hyp_33366, h_step_hyp_36762⟩ : ∃ p : S.G.CoreArithmeticNs62 Ω, p.ConvexMeasureNs74 fun l => φ (artin_galois_le_lem_2990 l) :=
    CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous (fun i => by rw [← h_eq_hyp_1516, h_step_hyp_44466 i, map_zero])
      ⟨o, hbc.1, by show φ (artin_galois_le_lem_2990 o) ≠ 0; rw [h_step_hyp_13026, map_one]; exact one_ne_zero⟩
  obtain ⟨J, matrix_eq_zero_lem_168, -⟩ := S.convex_measure_eq_of_measurable_lem_46 h_step_hyp_43428 h_lt_hyp_1496 h_step_hyp_10372
  have hZ' : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).ConvexMeasureNs74 fun l => h_step_hyp_43428 (h_step_hyp_7094 l) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ h_step_hyp_5646
  have prop_fld_1140 : (S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).ConvexMeasureNs74 fun l => h_step_hyp_43428 (artin_galois_le_lem_2990 l) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ h_tendsto_hyp_68
  have hka : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k MatrixLinearNs730 Ω) κ).ConvexMeasureNs74 fun l => h_step_hyp_10372 (h_step_hyp_7094 l) := by
    have e : (fun l => h_step_hyp_10372 (h_step_hyp_7094 l)) = fun l => IsScalarTower.toAlgHom S.k MatrixLinearNs730 Ω (IsNormNormLePred l) := funext h_step_hyp_21298
    rw [e]
    exact S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hκ
  have h1 := J.add_mem ((matrix_eq_zero_lem_168 _ _).2 ⟨h_step_hyp_7094, hZ', hka⟩) ((matrix_eq_zero_lem_168 _ _).2 ⟨artin_galois_le_lem_2990, prop_fld_1140, h_step_hyp_36762⟩)
  obtain ⟨z₂, hz₂, h_step_hyp_22034⟩ := (matrix_eq_zero_lem_168 _ _).1 h1
  let z₃ : Fin (S.r + 1) → A := fun l => algebraMap MatrixLinearNs730 A ⟨wittSubspaceDef_1026 l, hxC l⟩
  have h_eq_hyp_4970 : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).ConvexMeasureNs74 fun l => h_step_hyp_43428 (z₃ l) := hxh
  have h_step_hyp_55450 : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).ConvexMeasureNs74 fun l => h_step_hyp_10372 (z₃ l) := by
    have e : (fun l => h_step_hyp_10372 (z₃ l)) = wittSubspaceDef_1026 := funext fun l => φ.commutes _
    rw [e]
    exact hxh
  have hsum := artin_galois_eq_of_mvpoly_poly_lem_146 (h_step_hyp_43428.restrictScalars S.k) h_lt_hyp_1496 (h_step_hyp_10372.restrictScalars S.k) z₂ z₃ hz₂ h_eq_hyp_4970 h_step_hyp_22034 h_step_hyp_55450
  have core_arithmetic_eq_lem_17526 : ∀ (s : T₀) (hs : (s : Fin (S.r + 1)) ∈ t), IsNormNormLePred s = (c ⟨s, hs⟩ : MatrixLinearNs730) := fun s hs => by
    apply (algebraMap MatrixLinearNs730 Ω).injective
    rw [← h_step_hyp_21298]
    have e : h_step_hyp_7094 s = el (.inl ⟨s, hs⟩) := Subtype.ext rfl
    rw [e]
    exact hφ _
  have h_sum_mem_hyp_16 : ∀ l, aeval (fun o : Option T₀ => o.elim (h_step_hyp_7094 l) fun s : T₀ => h_step_hyp_7094 s) (H l) = 0 := fun l => by
    apply h_lt_hyp_1496
    rw [map_zero]
    refine (combinatorics_graph_eq_lem_2268 h_step_hyp_43428.toRingHom _ _).trans ?_
    have e : (fun o : Option T₀ => h_step_hyp_43428.toRingHom (o.elim (h_step_hyp_7094 l) fun s : T₀ => h_step_hyp_7094 s)) =
        fun o => i₀.toRingHom (o.elim (ζ l) fun s : T₀ => ζ s) := by
      funext o
      cases o <;> rfl
    rw [e, ← combinatorics_graph_eq_lem_2268, h_step_hyp_24646 l, map_zero]
  have hka : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (IsNormNormLePred '' ↑(T₀ \ t))) (IsNormNormLePred l) := by
    intro l
    refine artin_galois_prop_of_mvpoly_poly_lem_314 _ (fun s : T₀ => IsNormNormLePred s) (fun s => ?_) (IsNormNormLePred l) (H l) ?_ ?_
    · by_cases hs : (s : Fin (S.r + 1)) ∈ t
      · rw [core_arithmetic_eq_lem_17526 s hs]
        exact natCast_mem _ _
      · exact IntermediateField.subset_adjoin _ _ ⟨s, by simp [s.2, hs], rfl⟩
    · apply (algebraMap MatrixLinearNs730 Ω).injective
      rw [map_zero, combinatorics_graph_eq_lem_2268]
      have e : (fun o : Option T₀ => algebraMap MatrixLinearNs730 Ω (o.elim (IsNormNormLePred l) fun s : T₀ => IsNormNormLePred s)) =
          fun o => φ.toRingHom (o.elim (h_step_hyp_7094 l) fun s : T₀ => h_step_hyp_7094 s) := by
        funext o
        cases o <;> simp [h_step_hyp_21298]
      rw [e, ← combinatorics_graph_eq_lem_2268, h_sum_mem_hyp_16 l, map_zero]
    · intro h0
      have core_arithmetic_eq_lem_15176 : aeval (fun s : T₀ => h_step_hyp_7094 s) (lead l) * el (.inr (.inr (.inr l))) = 1 := by
        apply h_lt_hyp_1496
        rw [map_mul, map_one]
        refine Eq.trans ?_ (mul_inv_cancel₀ (h_step_hyp_25234 l))
        congr 1
        exact (combinatorics_graph_eq_lem_2268 h_step_hyp_43428.toRingHom _ _)
      have h2 := congrArg φ core_arithmetic_eq_lem_15176
      rw [map_mul, map_one] at h2
      have h3 : φ (aeval (fun s : T₀ => h_step_hyp_7094 s) (lead l)) = 0 := by
        rw [show φ (aeval (fun s : T₀ => h_step_hyp_7094 s) (lead l)) = φ.toRingHom (aeval (fun s : T₀ => h_step_hyp_7094 s) (lead l)) from rfl,
          combinatorics_graph_eq_lem_2268]
        have e : (fun s : T₀ => φ.toRingHom (h_step_hyp_7094 s)) = fun s : T₀ => algebraMap MatrixLinearNs730 Ω (IsNormNormLePred s) :=
          funext fun s => h_step_hyp_21298 s
        rw [e, ← combinatorics_graph_eq_lem_2268, h0, map_zero]
      rw [h3, zero_mul] at h2
      exact zero_ne_one h2
  choose H' prop_fld_520 h_step_hyp_38632 h_step_hyp_26904 using fun l => h_step_hyp_9588 (Sum.inl l)
  let R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ) :=
    fun l => optionEquivLeft ℤ (Fin (S.r + 1)) (rename (Option.map Subtype.val) (H' l))
  have hle : G (G (G (G^[4] g))) ≤ G^[40] g := hG.core_arithmetic_le_lem_2330 (i := 7) (j := 40) (by norm_num) le_rfl
  have hRb : ∀ l, PolynomialRingsNs1488 (G^[40] g) (R l) := fun l => by
    have hb := (h_step_hyp_38632 l).rename (Option.map Subtype.val)
    refine ⟨?_, fun k => (hb.coeff_eq_of_mvpoly_poly_lem_288 k).mono hle⟩
    rw [natDegree_optionEquivLeft]
    exact ((degreeOf_le_totalDegree _ _).trans hb.1).trans hle
  have h_step_hyp_27298 : ∀ l, aeval ζ (R l).leadingCoeff ≠ 0 := fun l => by
    have h_ne_zero_hyp_608 : (optionEquivLeft ℤ T₀ (H' l)).leadingCoeff ≠ 0 := by
      rw [ne_eq, Polynomial.leadingCoeff_eq_zero]
      exact fun h => prop_fld_520 l ((optionEquivLeft ℤ T₀).injective (h.trans (map_zero _).symm))
    simp only [R, mvpoly_poly_eq_lem_1850]
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ Subtype.val_injective)]
    erw [aeval_rename]
    exact artin_galois_ne_zero_of_mvpoly_poly_lem_22 h_step_hyp_14122 h_ne_zero_hyp_608
  have hR : ∀ l, (R l).eval₂ (aeval wittSubspaceDef_1026).toRingHom (algebraMap MatrixLinearNs730 Ω (IsNormNormLePred l)) = 0 := fun l => by
    simp only [R]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_666, aeval_rename]
    have e : (fun o : Option (Fin (S.r + 1)) => o.elim (algebraMap MatrixLinearNs730 Ω (IsNormNormLePred l)) wittSubspaceDef_1026) ∘ Option.map Subtype.val =
        fun o : Option T₀ => (algebraMap MatrixLinearNs730 Ω) (o.elim (w' (.inl l)) u) := by
      funext o
      cases o <;> rfl
    rw [e, ← combinatorics_graph_eq_lem_2268, h_step_hyp_26904 l, map_zero]
  have hδδ' : δ.Specialises S.E (S.G.map S.homogeneous (i₁.restrictScalars S.k) δ) := by
    refine (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_tendsto_hyp_68 (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ h_tendsto_hyp_68) hbc.2.1
      (by simp [hbc.2.1])).2 fun q hq => ?_
    exact (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 i₁ b q).trans (by rw [hq, map_zero])
  have h_eq_hyp_5234 := CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 h_step_hyp_43428 h_lt_hyp_1496 h_step_hyp_10372 artin_galois_le_lem_2990 prop_fld_1140 h_step_hyp_36762
  refine ⟨MatrixLinearNs730, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, det_ne_zero_fld, κ, IsNormNormLePred,
    R, hκ, h_step_hyp_49120, hRb, h_step_hyp_27298, hR, hka, ?_⟩
  rw [← hsum, add_sub_cancel_left]
  exact hδδ'.trans h_eq_hyp_5234

end Corollaries.LogCotangent.ArtinGaloisNs2158
