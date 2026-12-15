module
public import Proofs.PolynomialRings.PolynomialRingsNs1208MatrixLinear18
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat Pointwise

variable {g M : ℕ}

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {a b : ℕ} (hab : a ≤ b) {F : MvPolynomial σ ℤ} (h : Bounded2 a F) :
    Bounded2 b F :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded2 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hab hb, hz⟩

private theorem poly_coeff_le_lem_4 {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ((Polynomial.cyclotomic n ℤ).coeff i).natAbs ≤ 2 ^ n := by
  have hm := Polynomial.cyclotomic.monic n ℤ
  have hroots : ∀ z ∈ ((Polynomial.cyclotomic n ℤ).map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 1 := by
    intro z hz
    rw [Polynomial.map_cyclotomic] at hz
    have : NeZero (n : ℂ) := ⟨by exact_mod_cast hn.ne'⟩
    rw [Polynomial.mem_roots (Polynomial.cyclotomic_ne_zero n ℂ), Polynomial.isRoot_cyclotomic_iff] at hz
    exact (hz.norm'_eq_one hn.ne').le
  have h := Polynomial.coeff_le_of_roots_le i hm (IsAlgClosed.splits _) hroots
  rw [Polynomial.coeff_map, one_pow, one_mul, eq_intCast, Complex.norm_intCast] at h
  have h2 : (((Polynomial.cyclotomic n ℤ).natDegree.choose i : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num)
      ((Polynomial.natDegree_cyclotomic n ℤ).le.trans (Nat.totient_le n)))
  have h3 : (((Polynomial.cyclotomic n ℤ).coeff i).natAbs : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans h2
  exact_mod_cast h3

private def wittSubspaceDef_670 (g : ℕ) : WittSubspaceStruct322 g →+* CoreArithmeticStruct348 g := coreArithmeticDef_1292 g

private theorem polynomial_rings_eq_lem_4228 (P : PolynomialRingsNs1208 g M) :
    primePrimeDef (fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)) = P.mvpolyPolyIdealDef_2 := by
  ext G
  have h : aeval (fun l => wittSubspaceDef_670 g (P.wittSubspaceDef_824 l)) G = wittSubspaceDef_670 g (aeval P.wittSubspaceDef_824 G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]
  change aeval (fun l => wittSubspaceDef_670 g (P.wittSubspaceDef_824 l)) G = 0 ↔ _
  rw [h, map_eq_zero_iff _ (wittSubspaceDef_670 g).injective, P.polynomial_rings_iff_of_mvpoly_poly_lem_6]

private theorem witt_subspace_eq_lem_114 (P : PolynomialRingsNs1208 g M) (k : Type) [Field k] (ω : k) :
    abs_le_lem_6 (fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)) (X (Sum.inr P.root)) ω = mvpolyPolyIdealDef_202 P k ω := by
  rw [abs_le_lem_6, polynomial_rings_eq_lem_4228]
  rfl

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_52 {σ R : Type*} [CommRing R] (w : σ → ℕ) (F : MvPolynomial σ R) :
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
      have matrix_linear_eq_zero_lem_1390 : u i * w i = 0 := (Finset.sum_eq_zero_iff.1 (hsum ▸ h.symm)) i hi
      simp [(mul_eq_zero.1 matrix_linear_eq_zero_lem_1390).resolve_left (Finsupp.mem_support_iff.1 hi)]
    · obtain ⟨i, hi, hw⟩ : ∃ i ∈ u.support, u i * w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (hsum ▸ (Finset.sum_eq_zero hcon).symm)
      rw [Finsupp.prod, Finset.prod_eq_zero hi (by
        simp [right_ne_zero_of_mul hw, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem mvpoly_poly_abs_eq_lem_48 (P : PolynomialRingsNs1208 g M) (s : P.WittSubspaceNs16) :
    WittSubspaceNs854 (P.mvpolyPolyIdealDef s) (P.wittSubspaceDef_824 s) := by
  cases s with
  | inl a => exact witt_subspace_prop_lem_36 (matrix_linear_eq_lem_3666 M a)
  | inr y => exact P.prop_fld_2058 y

private def mvpolyPolyDef_608 (P : PolynomialRingsNs1208 g M) (R : Type) [CommRing R] :
    MvPolynomial P.WittSubspaceNs16 R →ₐ[R] MvPolynomial P.WittSubspaceNs16 R :=
  aeval fun i => if P.mvpolyPolyIdealDef i = 0 then X i else 0

private theorem mvpoly_poly_weighted_homog_eq_zero_lem_8 (P : PolynomialRingsNs1208 g M) {G : MvPolynomial P.WittSubspaceNs16 ℤ} (hG : G ∈ P.mvpolyPolyIdealDef_2) :
    mvpolyPolyDef_608 P ℤ G ∈ P.mvpolyPolyIdealDef_2 := by
  rw [mvpolyPolyDef_608, witt_subspace_eq_zero_of_mvpoly_poly_lem_52, P.polynomial_rings_iff_of_mvpoly_poly_lem_6]
  exact witt_subspace_eq_zero_of_mvpoly_poly_lem_34 (mvpoly_poly_abs_eq_lem_48 P) ((P.polynomial_rings_iff_of_mvpoly_poly_lem_6 G).1 hG) 0

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_58 (P : PolynomialRingsNs1208 g M) {G : MvPolynomial P.WittSubspaceNs16 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.mvpolyPolyIdealDef d) : mvpolyPolyDef_608 P ℤ G = 0 := by
  classical
  rw [mvpolyPolyDef_608, witt_subspace_eq_zero_of_mvpoly_poly_lem_52, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem mvpoly_poly_eq_lem_1482 (P : PolynomialRingsNs1208 g M) (k : Type) [CommRing k] (G : MvPolynomial P.WittSubspaceNs16 ℤ) :
    mvpolyPolyDef_608 P k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (mvpolyPolyDef_608 P ℤ G) := by
  set f := (mvpolyPolyDef_608 P k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (mvpolyPolyDef_608 P ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', mvpolyPolyDef_608, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem witt_subspace_le_lem_1274 (P : PolynomialRingsNs1208 g M) {k : Type} [Field k] (ω : k) :
    mvpolyPolyIdealDef_202 P k ω ≤ (mvpolyPolyIdealDef_202 P k ω).comap (mvpolyPolyDef_608 P k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, mvpoly_poly_eq_lem_1482]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (mvpoly_poly_weighted_homog_eq_zero_lem_8 P hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : mvpolyPolyDef_608 P k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [mvpolyPolyDef_608, PolynomialRingsNs1208.mvpolyPolyIdealDef, P.prop_fld_2038]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem mvpoly_poly_ideal_ne_lem (P : PolynomialRingsNs1208 g M) {k : Type} [Field k] (ω : k)
    [Nontrivial (MvPolynomial P.WittSubspaceNs16 k ⧸ mvpolyPolyIdealDef_202 P k ω)]
    {G₁ G₂ : MvPolynomial P.WittSubspaceNs16 ℤ} {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hG₁ : G₁.IsWeightedHomogeneous P.mvpolyPolyIdealDef d₁) (hG₂ : G₂.IsWeightedHomogeneous P.mvpolyPolyIdealDef d₂) :
    Ideal.span {Ideal.Quotient.mk (mvpolyPolyIdealDef_202 P k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (mvpolyPolyIdealDef_202 P k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  let π := Ideal.quotientMap (mvpolyPolyIdealDef_202 P k ω) (mvpolyPolyDef_608 P k).toRingHom
    (witt_subspace_le_lem_1274 P ω)
  have det_exists_lem_30 : ∀ (G : MvPolynomial P.WittSubspaceNs16 ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.mvpolyPolyIdealDef d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvpoly_poly_eq_lem_1482,
      witt_subspace_eq_zero_of_mvpoly_poly_lem_58 P hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (mvpolyPolyIdealDef_202 P k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (mvpolyPolyIdealDef_202 P k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact det_exists_lem_30 G₁ d₁ h₁ hG₁; exact det_exists_lem_30 G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.WittSubspaceNs16 k ⧸ mvpolyPolyIdealDef_202 P k ω) ∈ RingHom.ker π :=
    hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private theorem witt_subspace_prop_of_ideal_lem {R : Type*} [CommRing R] {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (hxy : Ideal.span {x, y} ≠ ⊤) :
    RingTheory.Sequence.IsRegular R [x, y] where
  toIsWeaklyRegular := by
    have h_mem_hyp_2074 : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hx, ((Submodule.quotEquivOfEq _ _ h_mem_hyp_2074).isSMulRegular_congr y).2 hy⟩
  top_ne_smul h := by
    apply hxy
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [Ideal.span_insert]
    exact h.symm

private theorem ideal_iff_lem_26 {R : Type*} [CommRing R] (F : Ideal R) (a t : R) :
    Ideal.Quotient.mk (Ideal.span {Ideal.Quotient.mk F a}) (Ideal.Quotient.mk F t) = 0 ↔
      t ∈ F ⊔ Ideal.span {a} := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_comm]

private theorem ideal_prop_lem_80 {R : Type*} [CommRing R] {F : Ideal R} {a b : R}
    (h : ∀ x, b * x ∈ F ⊔ Ideal.span {a} → x ∈ F ⊔ Ideal.span {a}) :
    IsSMulRegular ((R ⧸ F) ⧸ Ideal.span {Ideal.Quotient.mk F a}) (Ideal.Quotient.mk F b) := by
  intro z₁ z₂ hz
  obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
  obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
  obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
  obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
  simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at hz
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← mul_sub, ideal_iff_lem_26] at hz
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ideal_iff_lem_26]
  exact h _ hz

theorem witt_subspace_prop_of_mvpoly_poly_lem_290 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : IsWittSubspaceEqPred448 G) {P : PolynomialRingsNs1208 g M}
    {s B : ℕ} (hP : PolynomialRingsNs894 P s) (hsB : s ≤ B) (h_step_hyp_58940 : IsWittSubspaceExistsPred62 g M)
    {σ₀ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M} {n₂ : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ}
    (h_step_hyp_18170 : IsWittSubspacePropPred28 P σ₀ n₂)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hW : ∀ f, aeval P.wittSubspaceDef_824 (W f) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M f))
    (h_step_hyp_44912 : ∀ f, Bounded2 B (W f)) (D : (Fin g → CoreArithmeticNs3768 g M) → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hD : ∀ E, aeval P.wittSubspaceDef_824 (D E) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (matrixDetDef_70 M E))
    (h_step_hyp_52604 : ∀ E, Bounded2 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hch : ∀ k, ∃ n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ, (∀ σ, n σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) ∧
      aeval P.wittSubspaceDef_824 (ch k) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n))
    (h_step_hyp_27886 : ∀ k, Bounded2 B (ch k))
    (k₁ k₂ : Fin r) (hk₁ : aeval P.wittSubspaceDef_824 (ch k₁) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ₀).1)
    (hk₂ : aeval P.wittSubspaceDef_824 (ch k₂) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n₂))
    (hh₁ : (ch k₁).IsWeightedHomogeneous P.mvpolyPolyIdealDef (4 ^ g)) (hh₂ : (ch k₂).IsWeightedHomogeneous P.mvpolyPolyIdealDef (4 ^ g)) :
    ∃ N : ℕ, 0 < N ∧ N ∣ (G^[3] B)! ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        (mvpolyPolyIdealDef_202 P k ω).IsPrime ∧
        (∀ k', ch k' ∉ P.mvpolyPolyIdealDef_2 → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ mvpolyPolyIdealDef_202 P k ω) ∧
        (∀ f, W f ∉ P.mvpolyPolyIdealDef_2 → MvPolynomial.map (Int.castRingHom k) (W f) ∉ mvpolyPolyIdealDef_202 P k ω) ∧
        (∀ E, D E ∉ P.mvpolyPolyIdealDef_2 → MvPolynomial.map (Int.castRingHom k) (D E) ∉ mvpolyPolyIdealDef_202 P k ω) ∧
        RingTheory.Sequence.IsRegular (MvPolynomial P.WittSubspaceNs16 k ⧸ mvpolyPolyIdealDef_202 P k ω)
          [Ideal.Quotient.mk (mvpolyPolyIdealDef_202 P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
            Ideal.Quotient.mk (mvpolyPolyIdealDef_202 P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))] := by
  classical
  have h_step_hyp_15192 : IsMvpolyPolyPrimeNeZeroPred4 G := hT.2.2.2.2.2.2.1
  obtain ⟨τ, hτ, y, hy, sumDef_588⟩ := hP.sized
  let MatrixLinearNs2122 : ArtinGaloisNs758 := ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ y hy
  let w : P.WittSubspaceNs16 → CoreArithmeticStruct348 g := fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)
  set b := G^[2] B with h_step_hyp_47810
  have hg2 : 2 ≤ g := h_step_hyp_58940.1
  have prop_fld_1538 : 0 < M := h_step_hyp_58940.2.1
  have polynomial_rings_eq_lem_5442 := hP.level
  have h_step_hyp_18248 : B ≤ b := hG.core_arithmetic_le_lem_262 2 B
  have finrank_le_lem_260 : s ≤ b := hsB.trans h_step_hyp_18248
  have h_dvd_hyp_98 : 8 ≤ G^[1] B := by
    refine le_trans ?_ (hG.2 B)
    calc 8 ≤ (B + 2) ^ 2 := by nlinarith
      _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_le_hyp_11826 : M ^ 2 ≤ G^[1] B := hG.artin_galois_le_of_nat_deg_lem (i := 0) (by simp; omega) (by simp; omega)
  have h_le_hyp_11468 : 8 * M ^ 2 ≤ b := hG.tensor_liouville_le_lem_8 (i := 1) h_dvd_hyp_98 h_le_hyp_11826
  have h_step_hyp_25494 : MatrixLinearNs2122.ConvexMeasureNs1988 b w := by
    refine ⟨sumDef_588.1.trans finrank_le_lem_260, le_trans ?_ (sumDef_588.2.1.trans finrank_le_lem_260), fun l => artin_galois_prop_lem_3028 finrank_le_lem_260 (sumDef_588.2.2 (Sum.inl l))⟩
    exact Fintype.card_le_of_injective Sum.inl Sum.inl_injective
  have hu : Bounded2 b (X (Sum.inr P.root) : MvPolynomial P.WittSubspaceNs16 ℤ) := mvpoly_poly_inj_le_lem_8 (by omega) _
  have h_step_hyp_38216 : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).Monic := Polynomial.cyclotomic.monic _ ℤ
  have h_step_hyp_29972 : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ b :=
    ((Polynomial.natDegree_cyclotomic _ ℤ).le.trans (Nat.totient_le _)).trans h_le_hyp_11468
  have h_cont_hyp_42 : ∀ i, ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).coeff i).natAbs ≤ 2 ^ b := fun i =>
    (poly_coeff_le_lem_4 (by positivity) i).trans (Nat.pow_le_pow_right (by norm_num) h_le_hyp_11468)
  have hζ : IsPrimitiveRoot (w (Sum.inr P.root)) (8 * M ^ 2) := by
    have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
    push_cast at h
    have h' := h.map_of_injective ((wittSubspaceDef_670 g).comp (algebraMap ℂ (WittSubspaceStruct322 g))).injective
    convert h' using 1
    simp only [w, PolynomialRingsNs1208.wittSubspaceDef_824, Sum.elim_inr, P.polynomial_rings_eq_lem_1064, matrixLinearDef_1310]
    rfl
  have hrel : Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.WittSubspaceNs16 ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      primePrimeDef w := by
    rw [RingHom.mem_ker, ← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (hζ.isRoot_cyclotomic (by positivity))
  have hcx : ∀ ω : ℂ, Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
      (abs_le_lem_6 w (X (Sum.inr P.root)) ω).IsPrime := fun ω hω => by
    rw [witt_subspace_eq_lem_114]
    exact prime_prop_of_poly_lem h_step_hyp_58940 P ω hω
  have key := h_step_hyp_15192 MatrixLinearNs2122 b P.WittSubspaceNs16 w (X (Sum.inr P.root)) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) h_step_hyp_25494 hu h_step_hyp_38216 h_step_hyp_29972
    h_cont_hyp_42 hrel hcx
  have h_eq_hyp_696 : G b = G^[3] B := (Function.iterate_succ_apply' G 2 B).symm
  refine ⟨(G^[3] B)!, Nat.factorial_pos _, dvd_rfl, fun p hp h_dvd_hyp_62 => ?_⟩
  have abelian_heights_eq_lem_1782 : b < p := by
    by_contra hle
    exact h_dvd_hyp_62 (Nat.dvd_factorial hp.pos ((not_lt.1 hle).trans (h_eq_hyp_696 ▸ (hG.core_arithmetic_le_lem_36 b).le)))
  have h_le_hyp_6836 : ¬p ∣ 8 * M ^ 2 := fun h => absurd (Nat.le_of_dvd (by positivity) h) (by omega)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  have hk : ((G b)! : k) ≠ 0 := by
    rw [h_eq_hyp_696, Ne, CharP.cast_eq_zero_iff k p]
    exact h_dvd_hyp_62
  obtain ⟨hprime, hout⟩ := key k ω hk hω
  rw [witt_subspace_eq_lem_114] at hprime hout
  have h_step_hyp_29002 : ∀ h, Bounded2 B h → h ∉ P.mvpolyPolyIdealDef_2 →
      MvPolynomial.map (Int.castRingHom k) h ∉ mvpolyPolyIdealDef_202 P k ω := fun h hb hn =>
    (hout h (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_18248 hb) (by rwa [polynomial_rings_eq_lem_4228])).1
  have hc₁ : ch k₁ ∉ P.mvpolyPolyIdealDef_2 := by
    rw [P.polynomial_rings_iff_of_mvpoly_poly_lem_6, hk₁]
    exact fun h => h_step_hyp_18170.2.2.1 ((map_eq_zero_iff _ (IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))).1 h)
  refine ⟨hprime, fun k' hk' => h_step_hyp_29002 _ (h_step_hyp_27886 k') hk', fun f hf => h_step_hyp_29002 _ (h_step_hyp_44912 f) hf,
    fun E hE => h_step_hyp_29002 _ (h_step_hyp_52604 E) hE, ?_⟩
  have hreg := (hout (ch k₁) (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_18248 (h_step_hyp_27886 k₁)) (by rwa [polynomial_rings_eq_lem_4228])).2 (ch k₂)
    (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_18248 (h_step_hyp_27886 k₂)) (polynomial_rings_mem_of_mvpoly_poly_lem_130 h_step_hyp_18170 (ch k₁) (ch k₂) hk₁ hk₂)
  have : IsDomain (MvPolynomial P.WittSubspaceNs16 k ⧸ mvpolyPolyIdealDef_202 P k ω) := Ideal.Quotient.isDomain _
  refine witt_subspace_prop_of_ideal_lem ?_ (ideal_prop_lem_80 hreg)
    (mvpoly_poly_ideal_ne_lem P ω (by positivity) (by positivity) hh₁ hh₂)
  intro x y hxy
  exact mul_left_cancel₀ (fun h0 => h_step_hyp_29002 _ (h_step_hyp_27886 k₁) hc₁ (Ideal.Quotient.eq_zero_iff_mem.1 h0)) hxy

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
