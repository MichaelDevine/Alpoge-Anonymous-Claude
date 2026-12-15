module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758
public import Proofs.PolynomialRings.ArtinGaloisNs2960CoeffSumMemPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

section h_step_hyp_26134
variable {σ : Type}

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have h := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.mvpoly_poly_le_lem_272 P Q
  unfold Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 at h
  calc _ ≤ _ := h
    _ ≤ 2 ^ g * 2 ^ g' := Nat.mul_le_mul hP.2 hQ.2
    _ = 2 ^ (g + g') := (pow_add 2 g g').symm

private theorem prod_mem_of_mvpoly_poly_lem_12 {ι : Type} {h : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 h (f i)) : Bounded2 (s.card * h) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    have h1 := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.mvpoly_poly_prod_le_lem_10 (σ := σ)
    unfold Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 at h1
    simp at h1 ⊢
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem coeff_eq_of_mvpoly_poly_lem_292 {τ γ : Type} (P : MvPolynomial (τ ⊕ γ) ℤ) (β : τ →₀ ℕ) (δ : γ →₀ ℕ) :
    ((sumAlgEquiv ℤ τ γ P).coeff β).coeff δ = P.coeff (Finsupp.sumElim β δ) := by
  classical
  induction P using MvPolynomial.induction_on generalizing β δ with
  | C a =>
    have key : (0 = Finsupp.sumElim β δ) ↔ (0 = β ∧ 0 = δ) := by
      refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [← h.1, ← h.2]; ext (b | c) <;> simp⟩
      · ext b; simpa using DFunLike.congr_fun h (Sum.inl b)
      · ext c; simpa using DFunLike.congr_fun h (Sum.inr c)
    rw [sumAlgEquiv_C_inl, coeff_C, coeff_C]
    simp only [key]
    by_cases hβ : 0 = β
    · subst hβ
      by_cases hδ : 0 = δ
      · subst hδ; exact (coeff_C 0 a).trans (by simp)
      · simp only [true_and, ↓reduceIte, hδ]; exact (coeff_C δ a).trans (by simp [hδ])
    · simp [hβ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n ih =>
    rcases n with b | c
    · rw [map_mul, sumAlgEquiv_X_inl, coeff_mul_X', coeff_mul_X']
      have hs : (Sum.inl b ∈ (Finsupp.sumElim β δ).support) ↔ b ∈ β.support := by simp
      by_cases hb : b ∈ β.support
      · simp only [hs, hb, ↓reduceIte, ih]
        congr 1; ext (b' | c') <;> simp [Finsupp.single_apply]
      · simp [hb]
    · rw [map_mul, sumAlgEquiv_X_inr, mul_comm, coeff_C_mul, mul_comm, coeff_mul_X', coeff_mul_X']
      have hs : (Sum.inr c ∈ (Finsupp.sumElim β δ).support) ↔ c ∈ δ.support := by simp
      by_cases hc : c ∈ δ.support
      · simp only [hs, hc, ↓reduceIte, ih]
        congr 1; ext (b' | c') <;> simp [Finsupp.single_apply]
      · simp [hc]

private theorem coeff_prop_of_mvpoly_poly_lem_66 {τ γ : Type} {h : ℕ} (P : MvPolynomial (τ ⊕ γ) ℤ) (hP : Bounded2 h P)
    (β : τ →₀ ℕ) : Bounded2 h ((sumAlgEquiv ℤ τ γ P).coeff β) := by
  classical
  set Q := (sumAlgEquiv ℤ τ γ P).coeff β
  have hmem : ∀ δ ∈ Q.support, Finsupp.sumElim β δ ∈ P.support := fun δ hδ => by
    rw [mem_support_iff] at hδ ⊢; rwa [← coeff_eq_of_mvpoly_poly_lem_292]
  have hinj : Function.Injective (Finsupp.sumElim β : (γ →₀ ℕ) → (τ ⊕ γ →₀ ℕ)) := fun δ δ' h => by
    ext c; simpa using DFunLike.congr_fun h (Sum.inr c)
  refine ⟨?_, ?_⟩
  · refine (Finset.sup_le fun δ hδ => ?_).trans hP.1
    refine le_trans ?_ (le_totalDegree (hmem δ hδ))
    rw [Finsupp.sum_sumElim]
    · exact Nat.le_add_left _ _
  · calc ∑ δ ∈ Q.support, (Q.coeff δ).natAbs
        = ∑ m ∈ Q.support.image (Finsupp.sumElim β), (P.coeff m).natAbs := by
          rw [Finset.sum_image fun a _ b _ hab => hinj hab]
          exact Finset.sum_congr rfl fun δ _ => by rw [coeff_eq_of_mvpoly_poly_lem_292]
      _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 hmem)
      _ ≤ 2 ^ h := hP.2

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_734 {τ γ L K : Type} [CommRing L] [CommRing K] [Algebra L K] (u : τ → K)
    (c : γ → L) (q : MvPolynomial (τ ⊕ γ) ℤ) :
    aeval u (map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] L).toRingHom (sumAlgEquiv ℤ τ γ q)) =
      aeval (Sum.elim u (algebraMap L K ∘ c)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [AlgHom.toRingHom_eq_coe] at hp hq ⊢; simp [hp, hq]
  | mul_X p n ih =>
    simp only [AlgHom.toRingHom_eq_coe] at ih ⊢
    rcases n with b | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, ih]

end h_step_hyp_26134

section Compare
variable {K : Type} [Field K]

private theorem artin_galois_mem_of_mvpoly_poly_lem_90 {F : Type} [Field F] [Algebra F K] (T : IntermediateField F K) {γ : Type} (w : γ → K)
    (hw : ∀ i, w i ∈ T) (p : MvPolynomial γ ℤ) : aeval w p ∈ T := by
  have h := aeval_algebraMap_apply K (fun i => (⟨w i, hw i⟩ : T)) p
  have hw' : (⇑(algebraMap T K) ∘ fun i => (⟨w i, hw i⟩ : T)) = w := rfl
  rw [hw'] at h
  rw [h]
  exact SetLike.coe_mem _

private theorem sum_iff_of_mvpoly_poly_lem_4 {F : Type} [Field F] [Algebra F K] (T : IntermediateField F K) {κ ι γ : Type} [Fintype κ] [Fintype ι]
    (w : γ → K) (hw : ∀ i, w i ∈ T) (e : κ → K) (he : LinearIndependent T e) (Q : MvPolynomial γ ℤ)
    (P : Option ι → κ → MvPolynomial γ ℤ) (v : Option ι → K) (hQ : aeval w Q ≠ 0)
    (core_arithmetic_eq_lem_15176 : ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k) (b : ι → K) (hb : ∀ j, b j ∈ T) :
    (∑ j, b j * v (some j) = v none) ↔ ∀ k, ∑ j, b j * aeval w (P (some j) k) = aeval w (P none k) := by
  have key : aeval w Q * (∑ j, b j * v (some j) - v none) =
      ∑ k, (∑ j, b j * aeval w (P (some j) k) - aeval w (P none k)) * e k := by
    simp only [mul_sub, Finset.mul_sum, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, core_arithmetic_eq_lem_15176, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · rw [core_arithmetic_eq_lem_15176]
  have hmem : ∀ k, ∑ j, b j * aeval w (P (some j) k) - aeval w (P none k) ∈ T := fun k =>
    T.sub_mem (T.sum_mem fun j _ => T.mul_mem (hb j) (artin_galois_mem_of_mvpoly_poly_lem_90 T w hw _)) (artin_galois_mem_of_mvpoly_poly_lem_90 T w hw _)
  constructor
  · intro h k
    have h0 := Fintype.linearIndependent_iff.mp he (fun k => (⟨_, hmem k⟩ : T)) (by
      simp only [Algebra.smul_def]
      change ∑ k, (∑ j, b j * aeval w (P (some j) k) - aeval w (P none k)) * e k = 0
      rw [← key, h, sub_self, mul_zero]) k
    exact sub_eq_zero.mp (congrArg Subtype.val h0)
  · intro h
    have h0 : aeval w Q * (∑ j, b j * v (some j) - v none) = 0 := by
      rw [key]; exact Finset.sum_eq_zero fun k _ => by rw [h k, sub_self, zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hQ)

private theorem coeff_sum_iff_of_mvpoly_poly_lem {F : Type} [Field F] [Algebra F K] (L : IntermediateField F K)
    {τ γ ι : Type} [Fintype ι] (u : τ → K) (c : γ → K) (hu : AlgebraicIndependent L u) (hc : ∀ i, c i ∈ L)
    (b : ι → K) (hb : ∀ j, b j ∈ L) (P : Option ι → MvPolynomial (τ ⊕ γ) ℤ) :
    (∑ j, b j * aeval (Sum.elim u c) (P (some j)) = aeval (Sum.elim u c) (P none)) ↔
      ∀ β, ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j))).coeff β) =
        aeval c ((sumAlgEquiv ℤ τ γ (P none)).coeff β) := by
  set artinGaloisDef_1328 : γ → L := fun i => ⟨c i, hc i⟩
  set φ := (aeval artinGaloisDef_1328 : MvPolynomial γ ℤ →ₐ[ℤ] L).toRingHom
  set Φ : MvPolynomial τ L := ∑ j, C (⟨b j, hb j⟩ : L) * map φ (sumAlgEquiv ℤ τ γ (P (some j))) -
    map φ (sumAlgEquiv ℤ τ γ (P none))
  have prop_fld_2202 : Sum.elim u (⇑(algebraMap L K) ∘ artinGaloisDef_1328) = Sum.elim u c := rfl
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : aeval u Φ = ∑ j, b j * aeval (Sum.elim u c) (P (some j)) - aeval (Sum.elim u c) (P none) := by
    simp only [Φ, φ, map_sub, map_sum, map_mul, aeval_C, polynomial_rings_prop_of_mvpoly_poly_lem_734, prop_fld_2202]
    rfl
  have matrix_linear_eq_lem_10524 : ∀ q : MvPolynomial γ ℤ, algebraMap L K (aeval artinGaloisDef_1328 q) = aeval c q := fun q =>
    (aeval_algebraMap_apply K artinGaloisDef_1328 q).symm
  have hbL : ∀ j, algebraMap L K ⟨b j, hb j⟩ = b j := fun j => rfl
  have hcoeff : ∀ β, algebraMap L K (Φ.coeff β) = ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j))).coeff β) -
      aeval c ((sumAlgEquiv ℤ τ γ (P none)).coeff β) := fun β => by
    simp only [Φ, φ, coeff_sub, coeff_sum, coeff_C_mul, coeff_map, map_sub, map_sum, map_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, matrix_linear_eq_lem_10524, hbL]
  constructor
  · intro h β
    have hΦ : Φ = 0 := hu (by rw [map_zero, matrix_linear_eq_of_mvpoly_poly_lem_12, h, sub_self])
    have := hcoeff β
    rw [hΦ] at this
    simp only [AddMonoidAlgebra.coeff_zero] at this
    exact (sub_eq_zero.mp this.symm)
  · intro h
    have hΦ : Φ = 0 := by
      refine MvPolynomial.ext _ _ fun β => (algebraMap L K).injective ?_
      rw [hcoeff, h β, sub_self]
      simp
    have := matrix_linear_eq_of_mvpoly_poly_lem_12
    rw [hΦ, map_zero] at this
    exact (sub_eq_zero.mp this.symm)

end Compare

section Base
variable {K : Type} [Field K] [CharZero K]

private theorem polynomial_rings_exists_lem_776 {τ γ : Type} (y : τ → K) (c : γ → K) :
    ∃ B J : Set K, B ⊆ Set.range c ∧ J ⊆ B ∪ Set.range y ∧ B ⊆ J ∧
      AlgebraicIndependent ℚ ((↑) : J → K) ∧ (∀ i, IsAlgebraic (Algebra.adjoin ℚ B) (c i)) ∧
      ∀ a : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a → IsAlgebraic (Algebra.adjoin ℚ J) a := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid ℚ K).exists_isBasis (Set.range c) (by simp)
  obtain ⟨J, matrix_eq_zero_lem_168, h_le_hyp_8136⟩ := hB.indep.subset_isBasis_of_subset (X := B ∪ Set.range y) Set.subset_union_left
    (by simp)
  have hB' := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hJ' := AlgebraicIndependent.matroid_isBasis_iff.mp matrix_eq_zero_lem_168
  refine ⟨B, J, hB'.2.1, hJ'.2.1, h_le_hyp_8136, hJ'.1, fun i => hB'.2.2 _ ⟨i, rfl⟩, fun a ha => ?_⟩
  exact (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis matrix_eq_zero_lem_168).mpr
    (IsAlgebraic.tower_top_of_subalgebra_le (Algebra.adjoin_mono Set.subset_union_right) ha)

private theorem abs_eq_lem_526 {γ : Type} (c : γ → K) (B J : Set K) (h_le_hyp_8136 : B ⊆ J)
    (matrix_eq_zero_lem_168 : AlgebraicIndependent ℚ ((↑) : J → K)) (hc : ∀ i, IsAlgebraic (Algebra.adjoin ℚ B) (c i)) :
    AlgebraicIndependent (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c))
      (fun j : {j : J | (j : K) ∉ B} => ((j : J) : K)) := by
  have h1 := matrix_eq_zero_lem_168.adjoin_of_disjoint (s := {j : J | (j : K) ∈ B}) (t := {j : J | (j : K) ∉ B})
    (Set.disjoint_left.mpr fun j h1 h2 => h2 h1)
  have h_step_hyp_6472 : ((↑) : J → K) '' {j : J | (j : K) ∈ B} = B := by
    ext a; constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro ha; exact ⟨⟨a, h_le_hyp_8136 ha⟩, ha, rfl⟩
  rw [h_step_hyp_6472] at h1
  have h2 := IntermediateField.algebraicIndependent_adjoin_iff.mpr h1
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ B)
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c)) := by
    refine IntermediateField.isAlgebraic_adjoin fun a ha => ?_
    obtain ⟨i, rfl⟩ := ha
    exact (IntermediateField.isAlgebraic_adjoin_iff.mpr (hc i)).isIntegral
  exact h2.extendScalars _

end Base

section Main

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (h : ℕ) : Bounded2 h (1 : MvPolynomial σ ℤ) :=
  witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.zero_le h) (by simpa using prod_mem_of_mvpoly_poly_lem_12 (σ := σ) (h := h) (∅ : Finset Unit) (fun _ => 1) (by simp))

private theorem witt_subspace_prop_lem_302 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  let ⟨H, hH, hb, he⟩ := hx
  ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

private theorem artin_galois_prop_lem_1890 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {v : K} (core_arithmetic_eq_lem_15176 : AlgOfSize g y v) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) v := by
  by_contra hT
  have hind := (hy.option_iff_transcendental v).mpr hT
  obtain ⟨H, hH, -, witt_subspace_eq_zero_lem_174⟩ := core_arithmetic_eq_lem_15176
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [map_zero]
  apply hind
  rw [map_zero, aeval_map_algebraMap]
  exact witt_subspace_eq_zero_lem_174

private theorem abs_le_lem_204 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g h : ℕ} (hgh : g ≤ h) :
    ((g + 1) * g + 1) * h ≤ G h := by
  refine le_trans ?_ (hG.2 h)
  have h1 : h ≤ (h + 2) ^ h := (Nat.lt_pow_self (by omega)).le
  have h2 : (h + 2) ^ (h + 2) = (h + 2) ^ h * (h + 2) ^ 2 := pow_add _ _ _
  have h3 : (g + 1) * g + 1 ≤ (h + 2) ^ 2 := by nlinarith
  rw [h2, mul_comm ((h + 2) ^ h)]
  exact Nat.mul_le_mul h3 h1

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem artin_galois_eq_lem_9884 : IsPolynomialRingsEqPred952 := by
  intro G G' hL h_mem_hyp_2498 h_step_hyp_56674 h_step_hyp_33998 h_mem_hyp_258 hSA h_step_hyp_23118 E g γ ι _ _ c z x hc hz hx h_mem_hyp_2074
  classical
  have hG := hL.1
  have polynomial_rings_le_lem_250 : ∀ b, b ≤ G b := fun b => le_trans (by omega) (combinatorics_graph_le_lem_1332 hG b)
  have hg3 := combinatorics_graph_le_lem_1332 hG g
  obtain ⟨B, J, hBc, h_step_hyp_44290, h_le_hyp_8136, matrix_eq_zero_lem_168, h_eq_hyp_5226, h_step_hyp_47016⟩ := polynomial_rings_exists_lem_776 E.y c
  have h_finite_hyp_138 : J.Finite := ((Set.finite_range c).union (Set.finite_range E.y)).subset
    (h_step_hyp_44290.trans (Set.union_subset_union_left _ hBc))
  have : Fintype J := h_finite_hyp_138.fintype
  have h_step_hyp_21098 : Fintype.card J ≤ 2 * g := by
    have h1 : Fintype.card J ≤ Fintype.card (Set.range (Sum.elim c E.y)) := by
      apply Set.card_le_card
      refine h_step_hyp_44290.trans (Set.union_subset (hBc.trans ?_) ?_)
      · rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩
      · rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩
    have h2 := Fintype.card_range_le (Sum.elim c E.y)
    rw [Fintype.card_sum] at h2
    have := hc.1; have := hc.2.1; omega
  let E' : ArtinGaloisNs758 := { K := E.K, τ := J, y := Subtype.val, indep := matrix_eq_zero_lem_168 }
  have h_step_hyp_19990 : ∀ i, AlgOfSize (G g) E.y (E.y i) := (h_mem_hyp_2498 E g x x hx hx).2.2.2.2.1
  have core_arithmetic_prop_lem_1400 : ∀ v, AlgOfSize g E.y v → AlgOfSize (G (G g)) (Subtype.val : J → E.K) v := by
    intro v core_arithmetic_eq_lem_15176
    refine h_step_hyp_33998 E (G g) (Option J) (fun o => o.elim v Subtype.val) ⟨hc.1.trans (polynomial_rings_le_lem_250 g), ?_, ?_⟩ ?_
    · rw [Fintype.card_option]; omega
    · rintro (_ | ⟨j, hj⟩)
      · exact witt_subspace_prop_lem_302 (polynomial_rings_le_lem_250 g) core_arithmetic_eq_lem_15176
      · rcases h_step_hyp_44290 hj with h_val_hyp_168 | ⟨i, rfl⟩
        · obtain ⟨i, rfl⟩ := hBc h_val_hyp_168
          exact witt_subspace_prop_lem_302 (polynomial_rings_le_lem_250 g) (hc.2.2 i)
        · exact h_step_hyp_19990 i
    · rw [matrix_eq_zero_lem_168.option_iff_transcendental, Subtype.range_coe]
      exact fun hT => hT (h_step_hyp_47016 v (artin_galois_prop_lem_1890 E.indep core_arithmetic_eq_lem_15176))
  set g1 := G (G g) with hg1
  have h_le_hyp_13534 : G g ≤ g1 := polynomial_rings_le_lem_250 _
  set t : Set J := {j : J | (j : E.K) ∉ B}
  set u : t → E.K := fun j => ((j : J) : E.K)
  have hu : AlgebraicIndependent (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c)) u :=
    abs_eq_lem_526 c B J h_le_hyp_8136 matrix_eq_zero_lem_168 h_eq_hyp_5226
  have h_step_hyp_40126 : ∀ i, c i ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c) := fun i =>
    IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have h_mem_hyp_3212 : ∀ a ∈ gen c, a ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c) := by
    intro a ha
    have hle : gen c ≤ (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact h_step_hyp_40126 i)
    exact hle ha
  set w : t ⊕ γ → E.K := Sum.elim u c
  set T := gen w
  have h_mem_hyp_3222 : ∀ i, w i ∈ T := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have h_le_hyp_3676 : gen c ≤ T := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact h_mem_hyp_3222 (.inr i))
  have hyT : ∀ j : J, (j : E.K) ∈ T := by
    intro j
    by_cases h_val_hyp_168 : (j : E.K) ∈ B
    · obtain ⟨i, hi⟩ := hBc h_val_hyp_168
      rw [← hi]; exact h_mem_hyp_3222 (.inr i)
    · exact h_mem_hyp_3222 (.inl ⟨j, h_val_hyp_168⟩)
  obtain ⟨κ, f, hf, h_step_hyp_24686, hli⟩ := exists_linearIndependent' T z
  have : Fintype κ := Fintype.ofInjective f hf
  have h_card_hyp_152 : Fintype.card κ ≤ g := (Fintype.card_le_of_injective f hf).trans hz.2.1
  set e := z ∘ f
  set v : Option ι → E.K := fun o => o.elim x z
  obtain ⟨a0, ha0⟩ := (Submodule.mem_span_range_iff_exists_fun (gen c)).mp h_mem_hyp_2074
  have h_ne_zero_hyp_982 : ∑ j, (a0 j : E.K) * z j = x := by rw [← ha0]; rfl
  have h_submodule_mem_hyp_32 : ∀ m, v m ∈ Submodule.span T (Set.range e) := by
    rw [h_step_hyp_24686]
    rintro (_ | j)
    · show x ∈ _
      rw [← h_ne_zero_hyp_982]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ (⟨(a0 j : E.K), h_le_hyp_3676 (a0 j).2⟩ : T) (Submodule.subset_span ⟨j, rfl⟩)
    · exact Submodule.subset_span ⟨j, rfl⟩
  have h_step_hyp_17420 : E'.ConvexMeasureNs1988 g1 e := ⟨by simp only [E']; omega, by omega, fun k => core_arithmetic_prop_lem_1400 _ (hz.2.2 (f k))⟩
  have h_step_hyp_9184 : ∀ m, AlgOfSize g1 (Subtype.val : J → E.K) (v m) := by
    rintro (_ | j)
    · exact core_arithmetic_prop_lem_1400 x hx
    · exact core_arithmetic_prop_lem_1400 _ (hz.2.2 j)
  have h_mem_hyp_1356 : ∀ m, ∃ Z : κ → E.K, (∀ k, Z k ∈ T ∧ AlgOfSize (G g1) (Subtype.val : J → E.K) (Z k)) ∧
      v m = ∑ k, Z k * e k := fun m => hSA E' g1 T κ e (v m) hyT h_step_hyp_17420 (h_step_hyp_9184 m) (h_submodule_mem_hyp_32 m)
  choose Z IsConvexMeasureExistsPred82 h_sum_mem_hyp_38 using h_mem_hyp_1356
  have h_card_le_hyp_112 : Fintype.card t ≤ Fintype.card J := Fintype.card_subtype_le _
  have h_step_hyp_45840 : E'.ConvexMeasureNs1988 (G g1) w := by
    have := polynomial_rings_le_lem_250 g1
    refine ⟨by simp only [E']; omega, ?_, ?_⟩
    · rw [Fintype.card_sum]; have := hc.2.1; have := polynomial_rings_le_lem_250 g1; omega
    · rintro (j | i)
      · exact (h_mem_hyp_2498 E' g1 x x (core_arithmetic_prop_lem_1400 x hx) (core_arithmetic_prop_lem_1400 x hx)).2.2.2.2.1 (j : J)
      · exact witt_subspace_prop_lem_302 (polynomial_rings_le_lem_250 _) (core_arithmetic_prop_lem_1400 _ (hc.2.2 i))
  have hQ' : ∀ m k, QuotOfSize (G (G g1)) w (Z m k) := fun m k =>
    h_step_hyp_23118 E' (G g1) (t ⊕ γ) w (Z m k) h_step_hyp_45840 (IsConvexMeasureExistsPred82 m k).2 (IsConvexMeasureExistsPred82 m k).1
  choose A D hA hD hD0 hAD using hQ'
  set h := G (G g1) with hh
  set Q : MvPolynomial (t ⊕ γ) ℤ := ∏ p : Option ι × κ, D p.1 p.2
  set P : Option ι → κ → MvPolynomial (t ⊕ γ) ℤ := fun m k =>
    A m k * ∏ p ∈ Finset.univ.erase (m, k), D p.1 p.2
  have h_ne_zero_hyp_604 : aeval w Q ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun p _ => hD0 p.1 p.2
  have core_arithmetic_eq_lem_15176 : ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k := by
    intro m
    rw [h_sum_mem_hyp_38 m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc]; congr 1
    simp only [P, Q, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun p => aeval w (D p.1 p.2)) (Finset.mem_univ (m, k)), ← hAD m k]
    ring
  set N := Fintype.card (Option ι × κ)
  set H := (N + 1) * h
  have hPb : ∀ m k, Bounded2 H (P m k) := fun m k => by
    have h1 := polynomial_rings_prop_of_mvpoly_poly_lem_300 (hA m k)
      (prod_mem_of_mvpoly_poly_lem_12 (Finset.univ.erase (m, k)) (fun p => D p.1 p.2) (fun p _ => hD p.1 p.2))
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have := Nat.mul_le_mul_right h (Nat.sub_le N 1)
    change h + (N - 1) * h ≤ (N + 1) * h
    rw [Nat.succ_mul]
    omega
  have hgh : g ≤ h := le_trans (polynomial_rings_le_lem_250 g) (h_le_hyp_13534.trans ((polynomial_rings_le_lem_250 g1).trans (polynomial_rings_le_lem_250 _)))
  have h_le_hyp_6738 : g ≤ H := hgh.trans (Nat.le_mul_of_pos_left h (Nat.succ_pos N))
  set S := sumAlgEquiv ℤ t γ
  have h_step_hyp_1538 : ∀ q : MvPolynomial γ ℤ, Bounded2 H q → aeval c q ∈ gen c ∧ AlgOfSize (G H) E.y (aeval c q) :=
    fun q hq => ⟨artin_galois_mem_of_mvpoly_poly_lem_90 (gen c) c (fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) q,
      (h_step_hyp_56674 E H γ).1 c (aeval c q) (fun l => witt_subspace_prop_lem_302 h_le_hyp_6738 (hc.2.2 l))
        ⟨q, 1, hq, mvpoly_poly_eq_lem_34 H, by simp, by simp⟩⟩
  have h_step_hyp_25002 : ∀ b : ι → E.K, (∀ j, b j ∈ gen c) → ((∑ j, b j * z j = x) ↔
      ∀ p : κ × (t →₀ ℕ), ∑ j, aeval c ((S (P (some j) p.1)).coeff p.2) * b j =
        aeval c ((S (P none p.1)).coeff p.2)) := by
    intro b hb
    have e1 := sum_iff_of_mvpoly_poly_lem_4 T w h_mem_hyp_3222 e hli Q P v h_ne_zero_hyp_604 core_arithmetic_eq_lem_15176 b (fun j => h_le_hyp_3676 (hb j))
    refine e1.trans ⟨fun h' p => ?_, fun h' k => ?_⟩
    · have := (coeff_sum_iff_of_mvpoly_poly_lem _ u c hu h_step_hyp_40126 b (fun j => h_mem_hyp_3212 _ (hb j)) (fun m => P m p.1)).mp
        (h' p.1) p.2
      simpa only [mul_comm] using this
    · refine (coeff_sum_iff_of_mvpoly_poly_lem _ u c hu h_step_hyp_40126 b (fun j => h_mem_hyp_3212 _ (hb j)) (fun m => P m k)).mpr
        fun β => ?_
      simpa only [mul_comm] using h' (k, β)
  obtain ⟨b, hb, h_step_hyp_57322⟩ := h_mem_hyp_258 E (G H) (gen c) (κ × (t →₀ ℕ)) ι
    (fun p j => aeval c ((S (P (some j) p.1)).coeff p.2)) (fun p => aeval c ((S (P none p.1)).coeff p.2))
    (hz.2.1.trans (h_le_hyp_6738.trans (polynomial_rings_le_lem_250 H)))
    (fun p => ⟨h_step_hyp_1538 _ (coeff_prop_of_mvpoly_poly_lem_66 _ (hPb none p.1) p.2),
      fun j => h_step_hyp_1538 _ (coeff_prop_of_mvpoly_poly_lem_66 _ (hPb (some j) p.1) p.2)⟩)
    ⟨fun j => a0 j, (h_step_hyp_25002 (fun j => a0 j) fun j => (a0 j).2).mp h_ne_zero_hyp_982⟩
  have hN : N ≤ (g + 1) * g := by
    simp only [N, Fintype.card_prod, Fintype.card_option]
    exact Nat.mul_le_mul (by have := hz.2.1; omega) h_card_hyp_152
  have h_log_height_le_hyp_16 : H ≤ G h := le_trans (Nat.mul_le_mul_right h (by omega)) (abs_le_lem_204 hG hgh)
  have h_step_hyp_28920 : ∀ n, G^[n] g ≤ G^[n + 1] g := fun n => by
    rw [Function.iterate_succ_apply']; exact polynomial_rings_le_lem_250 _
  have h_card_le_hyp_212 : G (G H) ≤ G' g :=
    calc G (G H) ≤ G (G (G h)) := hG.1 (hG.1 h_log_height_le_hyp_16)
      _ = G^[7] g := rfl
      _ ≤ G^[99] g := monotone_nat_of_le_succ h_step_hyp_28920 (by norm_num)
      _ ≤ G' g := hL.2 g
  exact ⟨b, fun j => ⟨(hb j).1, witt_subspace_prop_lem_302 h_card_le_hyp_212 (hb j).2⟩,
    ((h_step_hyp_25002 b fun j => (hb j).1).mpr h_step_hyp_57322).symm⟩

end Main

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
