module
public import Proofs.MvPolynomial.MvpolyPolyIdeal20
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat Pointwise

variable {g M : ℕ}

private theorem aux_sym_6714 {σ : Type} {a b : ℕ} (hab : a ≤ b) {F : MvPolynomial σ ℤ} (h : aux_sym_388 a F) :
    aux_sym_388 b F :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem mvpoly_lem_226 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : aux_sym_388 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : aux_sym_9536 a y x) : aux_sym_9536 b y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, aux_sym_6714 hab hb, hz⟩

private theorem poly_coeff_le_lem_38 {n : ℕ} (hn : 0 < n) (i : ℕ) :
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

private def aux_sym_6816 (g : ℕ) : aux_sym_10545 g →+* auxDef_9557 g := localizationRingHomDef_4 g

private theorem aux_eq_lem_9524 (P : AuxNs3551 g M) :
    aux_decl_31 (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) = P.aux_decl_323 := by
  ext G
  have h : aeval (fun l => aux_sym_6816 g (P.auxDef_10981 l)) G = aux_sym_6816 g (aeval P.auxDef_10981 G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]
  change aeval (fun l => aux_sym_6816 g (P.auxDef_10981 l)) G = 0 ↔ _
  rw [h, map_eq_zero_iff _ (aux_sym_6816 g).injective, P.aeval_iff_of_mvpoly_lem_2]

private theorem aux_eq_lem_700 (P : AuxNs3551 g M) (k : Type) [Field k] (ω : k) :
    aux_sym_124 (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) (X (Sum.inr P.root)) ω = mvpolyIdealDef_47 P k ω := by
  rw [aux_sym_124, aux_eq_lem_9524]
  rfl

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

private theorem aux_lem_21706 (P : AuxNs3551 g M) (s : P.AuxNs73) :
    AuxNs4854 (P.aux_sym_257 s) (P.auxDef_10981 s) := by
  cases s with
  | inl a => exact alg_hom_lem_9 (aux_lem_8698 M a)
  | inr y => exact P.fld_2574 y

private def mvpolyAlgHomAevalDef_14 (P : AuxNs3551 g M) (R : Type) [CommRing R] :
    MvPolynomial P.AuxNs73 R →ₐ[R] MvPolynomial P.AuxNs73 R :=
  aeval fun i => if P.aux_sym_257 i = 0 then X i else 0

private theorem mem_of_mvpoly_lem_108 (P : AuxNs3551 g M) {G : MvPolynomial P.AuxNs73 ℤ} (hG : G ∈ P.aux_decl_323) :
    mvpolyAlgHomAevalDef_14 P ℤ G ∈ P.aux_decl_323 := by
  rw [mvpolyAlgHomAevalDef_14, aeval_eq_zero_of_mvpoly_lem_36, P.aeval_iff_of_mvpoly_lem_2]
  exact aeval_eq_zero_of_mvpoly_lem_25 (aux_lem_21706 P) ((P.aeval_iff_of_mvpoly_lem_2 G).1 hG) 0

private theorem eq_zero_of_mvpoly_lem_34 (P : AuxNs3551 g M) {G : MvPolynomial P.AuxNs73 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.aux_sym_257 d) : mvpolyAlgHomAevalDef_14 P ℤ G = 0 := by
  classical
  rw [mvpolyAlgHomAevalDef_14, aeval_eq_zero_of_mvpoly_lem_36, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem mvpoly_lem_172 (P : AuxNs3551 g M) (k : Type) [CommRing k] (G : MvPolynomial P.AuxNs73 ℤ) :
    mvpolyAlgHomAevalDef_14 P k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (mvpolyAlgHomAevalDef_14 P ℤ G) := by
  set f := (mvpolyAlgHomAevalDef_14 P k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (mvpolyAlgHomAevalDef_14 P ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', mvpolyAlgHomAevalDef_14, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem comap_le_lem_16 (P : AuxNs3551 g M) {k : Type} [Field k] (ω : k) :
    mvpolyIdealDef_47 P k ω ≤ (mvpolyIdealDef_47 P k ω).comap (mvpolyAlgHomAevalDef_14 P k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, mvpoly_lem_172]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (mem_of_mvpoly_lem_108 P hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : mvpolyAlgHomAevalDef_14 P k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [mvpolyAlgHomAevalDef_14, AuxNs3551.aux_sym_257, P.fld_2542]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem mvpoly_ideal_ne_lem (P : AuxNs3551 g M) {k : Type} [Field k] (ω : k)
    [Nontrivial (MvPolynomial P.AuxNs73 k ⧸ mvpolyIdealDef_47 P k ω)]
    {G₁ G₂ : MvPolynomial P.AuxNs73 ℤ} {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hG₁ : G₁.IsWeightedHomogeneous P.aux_sym_257 d₁) (hG₂ : G₂.IsWeightedHomogeneous P.aux_sym_257 d₂) :
    Ideal.span {Ideal.Quotient.mk (mvpolyIdealDef_47 P k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (mvpolyIdealDef_47 P k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  let π := Ideal.quotientMap (mvpolyIdealDef_47 P k ω) (mvpolyAlgHomAevalDef_14 P k).toRingHom
    (comap_le_lem_16 P ω)
  have aux_sym_5181 : ∀ (G : MvPolynomial P.AuxNs73 ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.aux_sym_257 d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvpoly_lem_172,
      eq_zero_of_mvpoly_lem_34 P hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (mvpolyIdealDef_47 P k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (mvpolyIdealDef_47 P k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact aux_sym_5181 G₁ d₁ h₁ hG₁; exact aux_sym_5181 G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.AuxNs73 k ⧸ mvpolyIdealDef_47 P k ω) ∈ RingHom.ker π :=
    hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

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

private theorem ideal_iff_lem_4 {R : Type*} [CommRing R] (F : Ideal R) (a t : R) :
    Ideal.Quotient.mk (Ideal.span {Ideal.Quotient.mk F a}) (Ideal.Quotient.mk F t) = 0 ↔
      t ∈ F ⊔ Ideal.span {a} := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_comm]

private theorem ideal_lem_33 {R : Type*} [CommRing R] {F : Ideal R} {a b : R}
    (h : ∀ x, b * x ∈ F ⊔ Ideal.span {a} → x ∈ F ⊔ Ideal.span {a}) :
    IsSMulRegular ((R ⧸ F) ⧸ Ideal.span {Ideal.Quotient.mk F a}) (Ideal.Quotient.mk F b) := by
  intro z₁ z₂ hz
  obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
  obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
  obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
  obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
  simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at hz
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← mul_sub, ideal_iff_lem_4] at hz
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ideal_iff_lem_4]
  exact h _ hz

theorem mvpoly_poly_eq_zero_of_alg_hom_lem_3 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : auxDef_3832 G) {P : AuxNs3551 g M}
    {s B : ℕ} (hP : AuxNs2734 P s) (hsB : s ≤ B) (h_step_52168 : auxDef_2144 g M)
    {σ₀ : aux_sym_10374 g 2 → aux_sym_10374 g M} {n₂ : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ}
    (h_step_16059 : aux_decl_732 P σ₀ n₂)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.AuxNs73 ℤ)
    (hW : ∀ f, aeval P.auxDef_10981 (W f) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f))
    (h_step_39649 : ∀ f, aux_sym_388 B (W f)) (D : (Fin g → aux_sym_10374 g M) → MvPolynomial P.AuxNs73 ℤ)
    (hD : ∀ E, aeval P.auxDef_10981 (D E) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (matrixDetDef_33 M E))
    (h_step_46571 : ∀ E, aux_sym_388 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.AuxNs73 ℤ)
    (hch : ∀ k, ∃ n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ, (∀ σ, n σ ≠ 0 → auxDef_13019 σ) ∧
      aeval P.auxDef_10981 (ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n))
    (h_step_24646 : ∀ k, aux_sym_388 B (ch k))
    (k₁ k₂ : Fin r) (hk₁ : aeval P.auxDef_10981 (ch k₁) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ₀).1)
    (hk₂ : aeval P.auxDef_10981 (ch k₂) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n₂))
    (hh₁ : (ch k₁).IsWeightedHomogeneous P.aux_sym_257 (4 ^ g)) (hh₂ : (ch k₂).IsWeightedHomogeneous P.aux_sym_257 (4 ^ g)) :
    ∃ N : ℕ, 0 < N ∧ N ∣ (G^[3] B)! ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        (mvpolyIdealDef_47 P k ω).IsPrime ∧
        (∀ k', ch k' ∉ P.aux_decl_323 → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ mvpolyIdealDef_47 P k ω) ∧
        (∀ f, W f ∉ P.aux_decl_323 → MvPolynomial.map (Int.castRingHom k) (W f) ∉ mvpolyIdealDef_47 P k ω) ∧
        (∀ E, D E ∉ P.aux_decl_323 → MvPolynomial.map (Int.castRingHom k) (D E) ∉ mvpolyIdealDef_47 P k ω) ∧
        RingTheory.Sequence.IsRegular (MvPolynomial P.AuxNs73 k ⧸ mvpolyIdealDef_47 P k ω)
          [Ideal.Quotient.mk (mvpolyIdealDef_47 P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
            Ideal.Quotient.mk (mvpolyIdealDef_47 P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))] := by
  classical
  have h_step_13420 : mvpolyPolyIdealDef_8 G := hT.2.2.2.2.2.2.1
  obtain ⟨τ, hτ, y, hy, aux_sym_9871⟩ := hP.sized
  let aux_sym_8165 : AuxNs1828 := AuxNs1828.mk (auxDef_9557 g) τ y hy
  let w : P.AuxNs73 → auxDef_9557 g := fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)
  set b := G^[2] B with h_step_42297
  have hg2 : 2 ≤ g := h_step_52168.1
  have aux_sym_7333 : 0 < M := h_step_52168.2.1
  have aux_sym_8119 := hP.level
  have h_step_16121 : B ≤ b := hG.aux_sym_582 2 B
  have aux_sym_8090 : s ≤ b := hsB.trans h_step_16121
  have h_step_21241 : 8 ≤ G^[1] B := by
    refine le_trans ?_ (hG.2 B)
    calc 8 ≤ (B + 2) ^ 2 := by nlinarith
      _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_42470 : M ^ 2 ≤ G^[1] B := hG.aux_sym_32 (i := 0) (by simp; omega) (by simp; omega)
  have h_step_41184 : 8 * M ^ 2 ≤ b := hG.aux_sym_351 (i := 1) h_step_21241 h_step_42470
  have h_step_22546 : aux_sym_8165.AuxStruct302 b w := by
    refine ⟨aux_sym_9871.1.trans aux_sym_8090, le_trans ?_ (aux_sym_9871.2.1.trans aux_sym_8090), fun l => aux_sym_10705 aux_sym_8090 (aux_sym_9871.2.2 (Sum.inl l))⟩
    exact Fintype.card_le_of_injective Sum.inl Sum.inl_injective
  have hu : aux_sym_388 b (X (Sum.inr P.root) : MvPolynomial P.AuxNs73 ℤ) := mvpoly_lem_226 (by omega) _
  have h_step_33748 : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).Monic := Polynomial.cyclotomic.monic _ ℤ
  have h_step_26462 : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ b :=
    ((Polynomial.natDegree_cyclotomic _ ℤ).le.trans (Nat.totient_le _)).trans h_step_41184
  have h_step_7858 : ∀ i, ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).coeff i).natAbs ≤ 2 ^ b := fun i =>
    (poly_coeff_le_lem_38 (by positivity) i).trans (Nat.pow_le_pow_right (by norm_num) h_step_41184)
  have hζ : IsPrimitiveRoot (w (Sum.inr P.root)) (8 * M ^ 2) := by
    have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
    push_cast at h
    have h' := h.map_of_injective ((aux_sym_6816 g).comp (algebraMap ℂ (aux_sym_10545 g))).injective
    convert h' using 1
    simp only [w, AuxNs3551.auxDef_10981, Sum.elim_inr, P.aux_sym_1871, auxDef_11426]
    rfl
  have hrel : Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.AuxNs73 ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      aux_decl_31 w := by
    rw [RingHom.mem_ker, ← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (hζ.isRoot_cyclotomic (by positivity))
  have hcx : ∀ ω : ℂ, Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
      (aux_sym_124 w (X (Sum.inr P.root)) ω).IsPrime := fun ω hω => by
    rw [aux_eq_lem_700]
    exact complex_of_poly_aeval_lem h_step_52168 P ω hω
  have key := h_step_13420 aux_sym_8165 b P.AuxNs73 w (X (Sum.inr P.root)) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) h_step_22546 hu h_step_33748 h_step_26462
    h_step_7858 hrel hcx
  have h_step_4260 : G b = G^[3] B := (Function.iterate_succ_apply' G 2 B).symm
  refine ⟨(G^[3] B)!, Nat.factorial_pos _, dvd_rfl, fun p hp h_step_13302 => ?_⟩
  have aux_sym_6233 : b < p := by
    by_contra hle
    exact h_step_13302 (Nat.dvd_factorial hp.pos ((not_lt.1 hle).trans (h_step_4260 ▸ (hG.aux_sym_117 b).le)))
  have h_step_24568 : ¬p ∣ 8 * M ^ 2 := fun h => absurd (Nat.le_of_dvd (by positivity) h) (by omega)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  have hk : ((G b)! : k) ≠ 0 := by
    rw [h_step_4260, Ne, CharP.cast_eq_zero_iff k p]
    exact h_step_13302
  obtain ⟨hprime, hout⟩ := key k ω hk hω
  rw [aux_eq_lem_700] at hprime hout
  have h_step_25638 : ∀ h, aux_sym_388 B h → h ∉ P.aux_decl_323 →
      MvPolynomial.map (Int.castRingHom k) h ∉ mvpolyIdealDef_47 P k ω := fun h hb hn =>
    (hout h (aux_sym_6714 h_step_16121 hb) (by rwa [aux_eq_lem_9524])).1
  have hc₁ : ch k₁ ∉ P.aux_decl_323 := by
    rw [P.aeval_iff_of_mvpoly_lem_2, hk₁]
    exact fun h => h_step_16059.2.2.1 ((map_eq_zero_iff _ (IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g))).1 h)
  refine ⟨hprime, fun k' hk' => h_step_25638 _ (h_step_24646 k') hk', fun f hf => h_step_25638 _ (h_step_39649 f) hf,
    fun E hE => h_step_25638 _ (h_step_46571 E) hE, ?_⟩
  have hreg := (hout (ch k₁) (aux_sym_6714 h_step_16121 (h_step_24646 k₁)) (by rwa [aux_eq_lem_9524])).2 (ch k₂)
    (aux_sym_6714 h_step_16121 (h_step_24646 k₂)) (aeval_mem_of_mvpoly_alg_hom_lem_4 h_step_16059 (ch k₁) (ch k₂) hk₁ hk₂)
  have : IsDomain (MvPolynomial P.AuxNs73 k ⧸ mvpolyIdealDef_47 P k ω) := Ideal.Quotient.isDomain _
  refine of_ideal_lem_12 ?_ (ideal_lem_33 hreg)
    (mvpoly_ideal_ne_lem P ω (by positivity) (by positivity) hh₁ hh₂)
  intro x y hxy
  exact mul_left_cancel₀ (fun h0 => h_step_25638 _ (h_step_24646 k₁) hc₁ (Ideal.Quotient.eq_zero_iff_mem.1 h0)) hxy

end aux_sym_5167.aux_sym_6953.AuxNs5683
