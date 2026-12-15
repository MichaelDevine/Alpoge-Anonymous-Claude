module

public import Proofs.PolynomialRings.FieldSized2
public import Proofs.PolynomialRings.ArtinGaloisNs2960CoeffSumMemPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open MvPolynomial

namespace ArtinGaloisAlgebraNs

section h_step_hyp_26134

variable {σ : Type}

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem mvpoly_poly_le_lem_90 (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

theorem mvpoly_poly_eq_lem_34 : Bounded2 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (1 : MvPolynomial σ ℤ) ≤ 2 ^ 0
  rw [Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.mvpoly_poly_prod_le_lem_10]; rfl

theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.mvpoly_poly_supp_eq_zero_lem_6]; norm_num

theorem mvpoly_poly_tot_deg_eq_lem_20 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact hP.1, ?_⟩
  change Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (-P) ≤ 2 ^ g
  rw [Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.mvpoly_poly_supp_le_lem_90]; exact hP.2

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.mvpoly_poly_le_lem_272 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem prod_mem_of_mvpoly_poly_lem_12 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {a : ℕ} (hf : ∀ i ∈ s, Bounded2 a (f i)) :
    Bounded2 (s.card * a) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_34
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) (k : ℕ) : Bounded2 (k * a) (P ^ k) := by
  simpa using prod_mem_of_mvpoly_poly_lem_12 (Finset.range k) (fun _ => P) fun _ _ => hP

theorem artin_galois_lt_of_poly_coeff_lem {R : Type*} [Semiring R] {d : ℕ} (b : Fin d → R) (j : ℕ) :
    (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)).coeff j = if h : j < d then b ⟨j, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩
      (fun k _ hk => ite_eq_right_iff.2 fun e => (hk (Fin.ext e.symm)).elim)
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right_iff.2 fun e => (h (by rw [e]; exact k.2)).elim

theorem poly_sum_prop_of_mvpoly_lem {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, Bounded2 g (b k)) :
    PolynomialRingsNs1488 g (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (k.2.le.trans hd)), fun j => ?_⟩
  rw [artin_galois_lt_of_poly_coeff_lem]
  split_ifs
  · exact hb _
  · exact mvpoly_poly_le_lem_90 g

theorem poly_sum_prop_of_mvpoly_lem_4 {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, Bounded2 g (b k)) :
    PolynomialRingsNs1488 g (Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le (by simpa using hd) (poly_sum_prop_of_mvpoly_lem b hd hb).1),
    fun j => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, artin_galois_lt_of_poly_coeff_lem]
  split_ifs with h₁ h₂
  · omega
  · simpa using witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.zero_le g) mvpoly_poly_eq_lem_34
  · simpa using mvpoly_poly_tot_deg_eq_lem_20 (hb _)
  · simpa using mvpoly_poly_le_lem_90 g

end h_step_hyp_26134

section h_step_hyp_53808

variable {G : ℕ → ℕ}

theorem abelian_heights_le_lem_8 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem core_arithmetic_le_lem_2330 (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact abelian_heights_le_lem_8 hG _)

theorem mono_eq_lem (hG : CoreArithmeticNs3170 G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem polynomial_rings_le_lem_1534 (hG : CoreArithmeticNs3170 G) (n : ℕ) : n + n * n + n * n * n ≤ G n := by
  refine le_trans ?_ (hG.2 n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc n + n * n + n * n * n ≤ (n + 2) ^ 3 := by ring_nf; nlinarith
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem artin_galois_le_lem_3260 (hG : CoreArithmeticNs3170 G) {n i : ℕ} (b : ℕ) (hn : n ≤ G^[i] b) :
    n + n * n + n * n * n ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by gcongr) (polynomial_rings_le_lem_1534 hG _)

end h_step_hyp_53808

section Algebra

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

theorem artin_galois_prop_lem_2320 {K : Type} [Field K] [CharZero K] {A : Type*} [CommRing A] [Algebra A K]
    (B : IntermediateField ℚ K) (h : ∀ a : A, algebraMap A K a ∈ B) (hinj : Function.Injective (algebraMap A K))
    {x : K} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : A →+* B := (algebraMap A K).codRestrict B h
  have hf : Function.Injective f := fun a b hab => hinj (congrArg Subtype.val hab)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpx

theorem schemes_curves_prop_lem_1192 (X : PolynomialRingsNs44) {γ : Type} (c : γ → X.K) (hc : X.κ = gen c) (x : X.K) :
    IsAlgebraic (gen (Sum.elim c X.T)) x := by
  have hκ : X.κ ≤ gen (Sum.elim c X.T) := by
    rw [hc]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨.inl j, rfl⟩)
  have := X.basis.isAlgebraic_field
  have hx : IsAlgebraic (IntermediateField.adjoin X.κ (Set.range X.T)) x := Algebra.IsAlgebraic.isAlgebraic x
  have hle : IntermediateField.adjoin X.κ (Set.range X.T) ≤ IntermediateField.extendScalars hκ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.mem_extendScalars hκ).2 (IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩)
  exact artin_galois_prop_lem_2320 _ (fun a => (IntermediateField.mem_extendScalars hκ).1 (hle a.2))
    (algebraMap (IntermediateField.adjoin X.κ (Set.range X.T)) X.K).injective hx

theorem submodule_nat_deg_mem_of_mvpoly_poly_lem {L K : Type*} [Field L] [Field K] [Algebra L K] {t x : K} (ht : IsAlgebraic L t) {n : ℕ}
    (hn : (minpoly L t).natDegree ≤ n) (hx : x ∈ IntermediateField.adjoin L {t}) :
    x ∈ Submodule.span L (Set.range fun k : Fin n => t ^ (k : ℕ)) := by
  have hx' : x ∈ Algebra.adjoin L {t} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ht]; exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  have hint := ht.isIntegral
  have hlt : (p %ₘ minpoly L t).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p (minpoly.monic hint)
      (fun h => by simpa [h] using minpoly.natDegree_pos hint)).trans_le hn
  change Polynomial.aeval t p ∈ _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L t),
    Polynomial.aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
  simpa using hi

theorem artin_galois_eq_lem_3154 {L K : Type*} [Field L] [Field K] [Algebra L K] (δ : L) (hδ : δ ≠ 0) (t : K) :
    IntermediateField.adjoin L {algebraMap L K δ * t} = IntermediateField.adjoin L {t} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact mul_mem (IntermediateField.algebraMap_mem _ δ) (IntermediateField.mem_adjoin_simple_self L t)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h := mul_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin L {algebraMap L K δ * t}) δ⁻¹)
      (IntermediateField.mem_adjoin_simple_self L (algebraMap L K δ * t))
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hδ, map_one, one_mul] at h

end Algebra

section Evaluation

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def mvpolyPolyDef_196 : MvPolynomial (γ ⊕ ι) ℤ →+* gen (Sum.elim c x) :=
  eval₂Hom (Int.castRingHom _) fun i => ⟨Sum.elim c x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩

theorem artin_galois_eq_of_mvpoly_poly_lem_248 (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (gen (Sum.elim c x)) K (mvpolyPolyDef_196 c x P) = abelianHeightsDef_36 c x P := by
  change algebraMap _ K (MvPolynomial.eval₂ _ _ P) = _
  have h : (algebraMap (gen (Sum.elim c x)) K).comp (Int.castRingHom (gen (Sum.elim c x))) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [eval₂_comp_left, h]
  rfl

omit [CharZero K] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_400 (P : MvPolynomial (γ ⊕ ι) ℤ) : abelianHeightsDef_36 c x P = aeval (Sum.elim c x) P := by
  rw [abelianHeightsDef_36, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem matrix_linear_eq_of_mvpoly_poly_lem_506 (t : K) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyDef_1352 c x t a = Polynomial.aeval t (a.map (mvpolyPolyDef_196 c x)) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap (gen (Sum.elim c x)) K).comp (mvpolyPolyDef_196 c x) = abelianHeightsDef_36 c x from
      RingHom.ext (artin_galois_eq_of_mvpoly_poly_lem_248 c x)]
  rfl

end Evaluation

section ConvexMeasureNs2232

variable {G : ℕ → ℕ}

theorem artin_galois_prop_lem_2916 (hR : PolynomialRingsNs10.WittSubspaceNs60 G) (E : ArtinGaloisNs758) {N : ℕ} {t : E.K} (ht : AlgOfSize N E.y t) {k : ℕ}
    (hk : k ≤ N) : AlgOfSize (G N) E.y (t ^ k) :=
  (hR E N Unit).1 (fun _ => t) (t ^ k) (fun _ => ht)
    ⟨X () ^ k, 1, witt_subspace_prop_of_mvpoly_poly_lem_190 (by simpa using hk) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 ()) k),
      witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.zero_le N) mvpoly_poly_eq_lem_34, by simp, by simp⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_342 (hR : PolynomialRingsNs10.WittSubspaceNs60 G) (E : ArtinGaloisNs758) {N : ℕ} {ι : Type} (v : ι → E.K)
    (core_arithmetic_eq_lem_15176 : ∀ i, AlgOfSize N E.y (v i)) {P : MvPolynomial ι ℤ} (hP : Bounded2 N P) :
    AlgOfSize (G N) E.y (aeval v P) :=
  (hR E N ι).1 v _ core_arithmetic_eq_lem_15176 ⟨P, 1, hP, witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.zero_le N) mvpoly_poly_eq_lem_34, by simp, by simp⟩

theorem mvpoly_poly_exists_of_submodule_lem_2 (hG : CoreArithmeticNs3170 G) (hSp : PolynomialRingsNs10.Span G) (hQ : PolynomialRingsNs10.Quot G) (E : ArtinGaloisNs758) {N : ℕ} {γ : Type}
    [Fintype γ] (v : γ → E.K) {n : ℕ} (z : Fin n → E.K) (x : E.K) (core_arithmetic_eq_lem_15176 : E.ConvexMeasureNs1988 N v) (hz : E.ConvexMeasureNs1988 N z)
    (hx : AlgOfSize N E.y x) (hmem : x ∈ Submodule.span (gen v) (Set.range z)) :
    ∃ (a : Fin n → E.K) (p q : Fin n → MvPolynomial γ ℤ), x = ∑ k, a k * z k ∧ ∀ k, Bounded2 (G (G N)) (p k) ∧
      Bounded2 (G (G N)) (q k) ∧ aeval v (q k) ≠ 0 ∧ aeval v (q k) * a k = aeval v (p k) := by
  obtain ⟨a, ha, rfl⟩ := hSp E N γ (Fin n) v z x core_arithmetic_eq_lem_15176 hz hx hmem
  have h := abelian_heights_le_lem_8 hG N
  have hv' : E.ConvexMeasureNs1988 (G N) v := ⟨core_arithmetic_eq_lem_15176.1.trans h, core_arithmetic_eq_lem_15176.2.1.trans h, fun l => artin_galois_prop_lem_3028 h (core_arithmetic_eq_lem_15176.2.2 l)⟩
  have hq : ∀ k, QuotOfSize (G (G N)) v (a k) := fun k => hQ E (G N) γ v (a k) hv' (ha k).2 (ha k).1
  choose p q hpq using hq
  exact ⟨a, p, q, rfl, hpq⟩

end ConvexMeasureNs2232

theorem prod_mem_of_mvpoly_poly_lem_36 {K : Type} [CommRing K] {γ : Type} {n : ℕ} (v : γ → K) (a : Fin n → K)
    (p q : Fin n → MvPolynomial γ ℤ) (h : ∀ k, aeval v (q k) * a k = aeval v (p k)) (k : Fin n) :
    aeval v (p k * ∏ i ∈ Finset.univ.erase k, q i) = aeval v (∏ i, q i) * a k := by
  rw [map_mul, ← h k, map_prod, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  ring

theorem polynomial_rings_le_lem_338 {γ : Type} {n m : ℕ} (p q : Fin n → MvPolynomial γ ℤ) (hp : ∀ k, Bounded2 m (p k))
    (hq : ∀ k, Bounded2 m (q k)) (k : Fin n) : Bounded2 (m + n * m) (p k * ∏ i ∈ Finset.univ.erase k, q i) :=
  witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simp))) _)
    (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hp k) (prod_mem_of_mvpoly_poly_lem_12 _ _ fun i _ => hq i))

theorem polynomial_rings_prop_lem_632 {γ : Type} {n m : ℕ} (q : Fin n → MvPolynomial γ ℤ) (hq : ∀ k, Bounded2 m (q k)) :
    Bounded2 (n * m) (∏ k, q k) := by
  simpa using prod_mem_of_mvpoly_poly_lem_12 Finset.univ q fun k _ => hq k

end ArtinGaloisAlgebraNs

open ArtinGaloisAlgebraNs in
theorem artin_galois_eq_lem_7284 : ArtinGaloisAlgebraNs := by
  intro G G' hL h_eq_hyp_746 g X τ γ ι _ _ _ y c w hS
  obtain ⟨hG, hG'⟩ := hL
  obtain ⟨h_mem_hyp_2498, hR, -, -, hQ, hSp, -, -, -, -, -, h_prod_le_hyp_18⟩ := h_eq_hyp_746
  classical
  let E : ArtinGaloisNs758 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hcard := hS.card_le
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => core_arithmetic_le_lem_2330 hG h g
  have h0 : ∀ i, g ≤ G^[i] g := fun i => it (Nat.zero_le i)
  have h_card_hyp_30 : ∀ i, AlgOfSize g y (Sum.elim c X.T i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have h_step_hyp_60190 : ∀ N, g ≤ N → E.ConvexMeasureNs1988 N (Sum.elim c X.T) := fun N h =>
    ⟨by show Fintype.card τ ≤ N; omega, by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => artin_galois_prop_lem_3028 h (h_card_hyp_30 i)⟩
  obtain ⟨h_step_hyp_47282, -, h_le_hyp_12898, h_step_hyp_13236, hd, h_step_hyp_5988⟩ := h_prod_le_hyp_18 E g (γ ⊕ Fin X.s) ι (Sum.elim c X.T) w (h_step_hyp_60190 g le_rfl)
    ⟨by show Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩ fun l => schemes_curves_prop_lem_1192 X c hS.base (w l)
  obtain ⟨d, h_abs_hyp_130⟩ : ∃ d, (minpoly (gen (Sum.elim c X.T)) h_step_hyp_47282).natDegree = d := ⟨_, rfl⟩
  rw [h_abs_hyp_130] at hd
  have core_arithmetic_eq_lem_3242 : d ≤ G^[1] g := hd
  have h_step_hyp_2994 : AlgOfSize (G^[1] g) y h_step_hyp_47282 := h_le_hyp_12898
  have h_le_hyp_3686 : ∀ k ≤ d, AlgOfSize (G^[2] g) y (h_step_hyp_47282 ^ k) := fun k hk =>
    artin_galois_prop_lem_2916 hR E h_step_hyp_2994 (hk.trans core_arithmetic_eq_lem_3242)
  have h_step_hyp_31200 : h_step_hyp_47282 ^ d ∈ Submodule.span (gen (Sum.elim c X.T)) (Set.range fun k : Fin d => h_step_hyp_47282 ^ (k : ℕ)) :=
    submodule_nat_deg_mem_of_mvpoly_poly_lem h_step_hyp_13236 h_abs_hyp_130.le (pow_mem (IntermediateField.mem_adjoin_simple_self _ h_step_hyp_47282) d)
  have h12 : G^[1] g ≤ G^[2] g := it (by norm_num)
  obtain ⟨a, p, q, hsum, hpq⟩ := mvpoly_poly_exists_of_submodule_lem_2 hG hSp hQ E (N := G^[2] g) (Sum.elim c X.T)
    (fun k : Fin d => h_step_hyp_47282 ^ (k : ℕ)) (h_step_hyp_47282 ^ d) (h_step_hyp_60190 _ (h0 2))
    ⟨by show Fintype.card τ ≤ _; have := h0 2; omega, by simp only [Fintype.card_fin]; omega,
      fun k => h_le_hyp_3686 k k.2.le⟩ (h_le_hyp_3686 d le_rfl) h_step_hyp_31200
  have hp : ∀ k, Bounded2 (G^[4] g) (p k) := fun k => (hpq k).1
  have hq : ∀ k, Bounded2 (G^[4] g) (q k) := fun k => (hpq k).2.1
  have hdm : d ≤ G^[4] g := core_arithmetic_eq_lem_3242.trans (it (by norm_num))
  have h_step_hyp_36490 : G^[4] g + G^[4] g * G^[4] g + G^[4] g * G^[4] g * G^[4] g ≤ G^[5] g :=
    artin_galois_le_lem_3260 hG g le_rfl
  have h1 : d * G^[4] g ≤ G^[4] g * G^[4] g := Nat.mul_le_mul_right _ hdm
  obtain ⟨b, hb⟩ : ∃ b : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      ∀ k, b k = p k * (∏ i ∈ Finset.univ.erase k, q i) * (∏ i, q i) ^ (d - 1 - (k : ℕ)) := ⟨_, fun _ => rfl⟩
  have h_ne_zero_hyp_1932 : ∀ k, Bounded2 (G^[5] g) (b k) := by
    intro k
    rw [hb k]
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_le_lem_338 p q hp hq k) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_lem_632 q hq) (d - 1 - k)))
    have h2 : (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * G^[4] g * G^[4] g := by
      calc (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * (G^[4] g * G^[4] g) := Nat.mul_le_mul (by omega) h1
        _ = _ := by ring
    omega
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have h_step_hyp_44912 : PolynomialRingsNs1488 (G^[5] g) W := hW ▸ poly_sum_prop_of_mvpoly_lem_4 b (core_arithmetic_eq_lem_3242.trans (it (by norm_num))) h_ne_zero_hyp_1932
  have h_tot_deg_le_hyp : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt b
  have h_step_hyp_40052 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt b)
  have h_ne_zero_hyp_604 : abelianHeightsDef_36 c X.T (∏ i, q i) ≠ 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_400, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k _ => (hpq k).2.2.1
  obtain ⟨ϑ, val_fld_2606⟩ : ∃ ϑ, ϑ = abelianHeightsDef_36 c X.T (∏ i, q i) * h_step_hyp_47282 := ⟨_, rfl⟩
  have hδ : AlgOfSize (G^[6] g) y (abelianHeightsDef_36 c X.T (∏ i, q i)) := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_400]
    exact artin_galois_prop_of_mvpoly_poly_lem_342 hR E (N := G^[5] g) _ (fun i => artin_galois_prop_lem_3028 (h0 5) (h_card_hyp_30 i))
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_lem_632 q hq))
  have h_step_hyp_8928 : AlgOfSize (G^[7] g) y ϑ := by
    rw [val_fld_2606]
    exact (h_mem_hyp_2498 E (G^[6] g) _ _ hδ (artin_galois_prop_lem_3028 (it (by norm_num)) h_step_hyp_2994)).2.1
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k ≤ d, AlgOfSize (G^[8] g) y (ϑ ^ k) := fun k hk =>
    artin_galois_prop_lem_2916 hR E h_step_hyp_8928 (hk.trans (core_arithmetic_eq_lem_3242.trans (it (by norm_num))))
  have h_step_hyp_32194 : IsIntegral (gen (Sum.elim c X.T)) h_step_hyp_47282 := h_step_hyp_13236.isIntegral
  have h_step_hyp_11412 : IsAlgebraic (gen (Sum.elim c X.T)) ϑ := schemes_curves_prop_lem_1192 X c hS.base ϑ
  have h_step_hyp_38068 := h_step_hyp_11412.isIntegral
  have h_step_hyp_12180 : mvpolyPolyDef_196 c X.T (∏ i, q i) ≠ 0 := fun h => h_ne_zero_hyp_604 (by rw [← artin_galois_eq_of_mvpoly_poly_lem_248, h, map_zero])
  have hadj : IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} =
      IntermediateField.adjoin (gen (Sum.elim c X.T)) {h_step_hyp_47282} := by
    rw [val_fld_2606, ← artin_galois_eq_of_mvpoly_poly_lem_248]
    exact artin_galois_eq_lem_3154 _ h_step_hyp_12180 h_step_hyp_47282
  have IsPolyCoeffNatDegLePred6 : (minpoly (gen (Sum.elim c X.T)) ϑ).natDegree = d := by
    rw [← h_abs_hyp_130, ← IntermediateField.adjoin.finrank h_step_hyp_38068, ← IntermediateField.adjoin.finrank h_step_hyp_32194, hadj]
  have htop : ∀ x : X.K, x ∈ IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} := by
    intro x
    rw [hadj]
    have hle : gen (Sum.elim c w) ≤
        (IntermediateField.adjoin (gen (Sum.elim c X.T)) {h_step_hyp_47282}).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j | l, rfl⟩
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (IntermediateField.algebraMap_mem _
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨.inl j, rfl⟩⟩ : gen (Sum.elim c X.T)))
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (h_step_hyp_5988 l)
    have hx : x ∈ gen (Sum.elim c w) := by
      rw [hS.top]
      exact IntermediateField.mem_top
    exact (IntermediateField.mem_restrictScalars ℚ).1 (hle hx)
  have h_prod_ne_zero_hyp_6 : mvpolyPolyDef_1352 c X.T ϑ W = 0 := by
    have h_abs_hyp_36 : ∀ k : Fin d, abelianHeightsDef_36 c X.T (b k) * ϑ ^ (k : ℕ) =
        abelianHeightsDef_36 c X.T (∏ i, q i) ^ d * (a k * h_step_hyp_47282 ^ (k : ℕ)) := by
      intro k
      have hk := k.2
      have hnum : abelianHeightsDef_36 c X.T (p k * ∏ i ∈ Finset.univ.erase k, q i) = abelianHeightsDef_36 c X.T (∏ i, q i) * a k := by
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_400, polynomial_rings_eq_of_mvpoly_poly_lem_400]
        exact prod_mem_of_mvpoly_poly_lem_36 _ a p q (fun k => (hpq k).2.2.2) k
      rw [hb k, map_mul (abelianHeightsDef_36 c X.T) (p k * ∏ i ∈ Finset.univ.erase k, q i), hnum, map_pow, val_fld_2606, mul_pow]
      calc _ = abelianHeightsDef_36 c X.T (∏ i, q i) ^ (1 + (d - 1 - (k : ℕ)) + k) * (a k * h_step_hyp_47282 ^ (k : ℕ)) := by ring
        _ = _ := by rw [show 1 + (d - 1 - (k : ℕ)) + k = d by omega]
    rw [hW]
    simp only [mvpolyPolyDef_1352, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [Finset.sum_congr rfl fun k _ => h_abs_hyp_36 k, ← Finset.mul_sum, ← hsum, val_fld_2606, mul_pow, sub_self]
  have h_nat_deg_eq_hyp_14 : (W.map (mvpolyPolyDef_196 c X.T)).natDegree = d := by
    rw [h_step_hyp_40052.natDegree_map, Polynomial.natDegree_eq_of_degree_eq_some h_tot_deg_le_hyp]
  have h_step_hyp_25450 : W.map (mvpolyPolyDef_196 c X.T) = minpoly (gen (Sum.elim c X.T)) ϑ :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic h_step_hyp_38068) (h_step_hyp_40052.map _)
      (minpoly.dvd _ _ (by rw [← matrix_linear_eq_of_mvpoly_poly_lem_506]; exact h_prod_ne_zero_hyp_6)) (by rw [h_nat_deg_eq_hyp_14, IsPolyCoeffNatDegLePred6])
  have h5 : G^[5] g ≤ G' g := (it (by norm_num)).trans (hG' g)
  refine ⟨ϑ, W, artin_galois_prop_lem_3028 ((it (by norm_num)).trans (hG' g)) h_step_hyp_8928,
    ⟨h_step_hyp_44912.1.trans h5, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h5 (h_step_hyp_44912.2 k)⟩, h_step_hyp_40052, h_prod_ne_zero_hyp_6, ?_, ?_, ?_⟩
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_506, ← Polynomial.derivative_map, h_step_hyp_25450]
    exact (minpoly.irreducible h_step_hyp_38068).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  · intro a' ha' ha0 k
    by_contra coeff_ne_zero_of_val_lem
    have mvpoly_poly_coeff_eq_lem_106 : a'.map (mvpolyPolyDef_196 c X.T) ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by
      rw [← artin_galois_eq_of_mvpoly_poly_lem_248, ← Polynomial.coeff_map, h, Polynomial.coeff_zero, map_zero])
    have hle := minpoly.degree_le_of_ne_zero _ ϑ mvpoly_poly_coeff_eq_lem_106 (by rw [← matrix_linear_eq_of_mvpoly_poly_lem_506]; exact ha0)
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero h_step_hyp_38068), IsPolyCoeffNatDegLePred6] at hle
    exact lt_irrefl _ ((hle.trans Polynomial.degree_map_le).trans_lt (ha'.trans_eq h_tot_deg_le_hyp))
  · intro g' hg' x hx
    have it' : ∀ {i j : ℕ}, i ≤ j → G^[i] g' ≤ G^[j] g' := fun h => core_arithmetic_le_lem_2330 hG h g'
    have h_deriv_hyp_28 : ∀ i, g' ≤ G^[i] g' := fun i => it' (Nat.zero_le i)
    have hgg : ∀ i, G^[i] g ≤ G^[i] g' := fun i => mono_eq_lem hG i hg'
    have h_le_hyp_12482 : d ≤ G^[8] g' := core_arithmetic_eq_lem_3242.trans ((it (by norm_num)).trans (hgg 8))
    obtain ⟨a₂, p₂, q₂, h_log_sum_mem_hyp_2, h_step_hyp_19360⟩ := mvpoly_poly_exists_of_submodule_lem_2 hG hSp hQ E (N := G^[8] g') (Sum.elim c X.T)
      (fun k : Fin d => ϑ ^ (k : ℕ)) x (h_step_hyp_60190 _ (hg'.trans (h_deriv_hyp_28 8)))
      ⟨by show Fintype.card τ ≤ _; have := h_deriv_hyp_28 8; omega, by simp only [Fintype.card_fin]; omega,
        fun k => artin_galois_prop_lem_3028 (hgg 8) (deriv_coeff_nat_deg_le_lem_6 k k.2.le)⟩ (artin_galois_prop_lem_3028 (h_deriv_hyp_28 8) hx)
      (submodule_nat_deg_mem_of_mvpoly_poly_lem h_step_hyp_11412 IsPolyCoeffNatDegLePred6.le (htop x))
    have hp₂ : ∀ k, Bounded2 (G^[10] g') (p₂ k) := fun k => (h_step_hyp_19360 k).1
    have hq₂ : ∀ k, Bounded2 (G^[10] g') (q₂ k) := fun k => (h_step_hyp_19360 k).2.1
    have h_supp_eq_hyp_8 : d ≤ G^[10] g' := h_le_hyp_12482.trans (it' (by norm_num))
    have h_step_hyp_20978 : G^[10] g' + G^[10] g' * G^[10] g' + G^[10] g' * G^[10] g' * G^[10] g' ≤ G^[11] g' :=
      artin_galois_le_lem_3260 hG g' le_rfl
    have h_eq_hyp_8490 : d * G^[10] g' ≤ G^[10] g' * G^[10] g' := Nat.mul_le_mul_right _ h_supp_eq_hyp_8
    have h_step_hyp_13094 : G^[11] g' ≤ G' g' := (it' (by norm_num)).trans (hG' g')
    refine ⟨∏ k, q₂ k, ∑ k : Fin d, Polynomial.C (p₂ k * ∏ i ∈ Finset.univ.erase k, q₂ i) * Polynomial.X ^ (k : ℕ),
      witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_lem_632 q₂ hq₂),
      poly_sum_prop_of_mvpoly_lem _ (by omega) fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_le_lem_338 p₂ q₂ hp₂ hq₂ k), ?_, ?_⟩
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_400, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun k _ => (h_step_hyp_19360 k).2.2.1
    · rw [h_log_sum_mem_hyp_2, Finset.mul_sum]
      simp only [mvpolyPolyDef_1352, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_400, polynomial_rings_eq_of_mvpoly_poly_lem_400, prod_mem_of_mvpoly_poly_lem_36 _ a₂ p₂ q₂ (fun k => (h_step_hyp_19360 k).2.2.2) k]
      ring

end Arithmetic2.V.EffectiveForm.Field
