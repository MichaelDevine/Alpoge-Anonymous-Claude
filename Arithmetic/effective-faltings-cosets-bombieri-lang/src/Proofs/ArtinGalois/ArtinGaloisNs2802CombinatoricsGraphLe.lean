module
public import Proofs.ArtinGalois.ArtinGaloisNs2802CoreArithmetic646
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2802
open MvPolynomial Module AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs2852

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem core_arithmetic_le_lem_262 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (combinatorics_graph_le_lem_1332 hG _)

private theorem core_arithmetic_le_lem_2330 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (core_arithmetic_le_lem_262 hG k b)

private theorem matrix_linear_prop_of_poly_inj_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {m a : ℕ} (hm : 2 ≤ m)
    (ha : a ≤ 5 * m ^ 3 + (m ^ 3) ^ m) : a ≤ G^[2] m := by
  show a ≤ G (G m)
  have hX : (m + 2) ^ (m + 2) ≤ G m := hG.2 m
  have h3 : m ^ 3 ≤ G m := (Nat.pow_le_pow_left (by omega) 3).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hX)
  have h_eq_hyp_2828 : m ≤ G m := combinatorics_graph_le_lem_1332 hG m
  have hX1 : 1 ≤ G m := by omega
  have h_step_hyp_30444 : G m ≤ G m ^ G m := Nat.le_self_pow (by omega) _
  have deriv_coeff_nat_deg_le_lem_6 : (m ^ 3) ^ m ≤ G m ^ G m :=
    (Nat.pow_le_pow_left h3 m).trans (Nat.pow_le_pow_right hX1 h_eq_hyp_2828)
  have core_arithmetic_eq_lem_23628 : 6 ≤ (G m + 2) ^ 2 := by nlinarith
  calc a ≤ 6 * G m ^ G m := by linarith
    _ ≤ (G m + 2) ^ 2 * (G m + 2) ^ G m := Nat.mul_le_mul core_arithmetic_eq_lem_23628 (Nat.pow_le_pow_left (by omega) _)
    _ = (G m + 2) ^ (G m + 2) := by rw [← pow_add, Nat.add_comm 2 (G m)]
    _ ≤ G (G m) := hG.2 _

private theorem card_le_lem_428 {α : Type} {_ : DecidableEq α} (A B D E F : Finset α) (c : α) :
    (A ∪ B ∪ D ∪ {c} ∪ E ∪ F).card ≤ A.card + B.card + D.card + 1 + E.card + F.card := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_singleton]
  refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)) _
  exact Finset.card_union_le _ _

private theorem card_le_lem_1200 {α β : Type} {_ : DecidableEq β} (s : Finset α) (f : α → β) :
    (s.image f).card ≤ s.card :=
  Finset.card_image_le

private theorem artin_galois_iff_lem_868 {α β : Type} {_ : DecidableEq β} {s : Finset α} {f : α → β} {b : β} :
    b ∈ s.image f ↔ ∃ a ∈ s, f a = b :=
  Finset.mem_image

private theorem artin_galois_iff_lem_864 {α : Type} {_ : DecidableEq α} {s t : Finset α} {a : α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t :=
  Finset.mem_union

private theorem polynomial_rings_le_lem_358 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (m : ℕ) : 2 * m + 1 ≤ G m := by
  have h : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 m]

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) g g' H 0).1 hg hb, he⟩

private theorem artin_galois_prop_lem_2226 {G : ℕ → ℕ} {k m : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize (G (G^[k] m)) y x) : AlgOfSize (G^[k + 1] m) y x := by
  rwa [Function.iterate_succ_apply']

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : AlgOfSize g y 0 :=
  ⟨X none, X_ne_zero _, (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 1 g (X none) 0).1 hg
    ((combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 1 g (X none) 0).2.2.1 none), by simp⟩

private theorem polynomial_rings_prop_lem_778 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : AlgOfSize g y 1 := by
  have hL := combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : Bounded2 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

private def value_2 (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private def IsCardCardNeZeroPred (W : ι → C) (T₀ : Finset ι) (s : Fin T₀.card) : gen W := value_2 W (T₀.equivFin.symm s)

private theorem artin_galois_eq_of_card_lem_2 (W : ι → C) (T₀ : Finset ι) (h0 : ∀ t : T₀, W t ≠ 0) (s : Fin T₀.card) :
    combinatorics_graph_eq_of_finrank_lem W (polynomialRingsDef_90 T₀ s) = IsCardCardNeZeroPred W T₀ s :=
  Subtype.ext (by simp [combinatorics_graph_eq_of_finrank_lem, cardDef_42, polynomialRingsDef_90, IsCardCardNeZeroPred, value_2, artinGaloisDef_62, h0 (T₀.equivFin.symm s)])

private theorem matrix_linear_eq_lem_1628 (W : ι → C) (i : ι) (h : W i ≠ 0) :
    combinatorics_graph_eq_of_finrank_lem W (Fintype.equivFin ι i).succ = value_2 W i :=
  Subtype.ext (by simp [combinatorics_graph_eq_of_finrank_lem, cardDef_42, artinGaloisDef_62, h, value_2])

private theorem artin_galois_prop_lem_2012 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) :
    AlgebraicIndependent ℚ (IsCardCardNeZeroPred W T₀) :=
  AlgebraicIndependent.of_comp (gen W).val (hind.comp _ T₀.equivFin.symm.injective)

private theorem mvpoly_poly_mem_lem_304 (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem artin_galois_prop_lem_834 (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (ideal_iff_lem_88 : m ≤ g) (i : ι)
    (h : AlgOfSize m (fun t : T₀ => W t) (W i)) : AlgOfSize g (IsCardCardNeZeroPred W T₀) (value_2 W i) := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h
  refine ⟨rename (Option.map T₀.equivFin) H, fun h0 => h_ne_zero_hyp_280 ?_, ?_, ?_⟩
  · exact rename_injective _ (Option.map_injective T₀.equivFin.injective) (by rw [h0, map_zero])
  · exact (combinatorics_graph_eq_lem_6106 (Option (Fin T₀.card)) (Option (Fin T₀.card)) m g _ 0).1 ideal_iff_lem_88
      ((combinatorics_graph_eq_lem_6106 (Option T₀) (Option (Fin T₀.card)) m m H 0).2.2.2.2.2.2.2.2.2.1 h_step_hyp_60686 _)
  · apply Subtype.val_injective
    rw [aeval_rename, mvpoly_poly_mem_lem_304]
    refine (congrArg (fun f => aeval f H) (funext fun o => ?_)).trans (hH.trans rfl)
    cases o <;> simp [IsCardCardNeZeroPred, value_2]

private def artinGaloisDef_576 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) : ArtinGaloisNs758 where
  K := gen W
  τ := Fin T₀.card
  y := IsCardCardNeZeroPred W T₀
  indep := artin_galois_prop_lem_2012 W T₀ hind

private theorem artin_galois_prop_of_card_lem_76 {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) (W : ι → C) (T₀ : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (deriv_sum_eq_of_coeff_lem : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W)))
    (h_sum_hyp_218 : CoreArithmeticNs3310.IsWittSubspaceEqPred632 (polynomial_rings_eq_lem_1972 W deriv_sum_eq_of_coeff_lem) (polynomialRingsDef_90 T₀)) {m : ℕ} (hm : Fintype.card ι + 2 ≤ m)
    (β : Fin T₀.card → gen W) (hβ : ∀ i, AlgOfSize (G^[4] m) (IsCardCardNeZeroPred W T₀) (β i)) :
    AlgOfSize (G^[7] m) (IsCardCardNeZeroPred W T₀) ((polynomial_rings_eq_lem_1972 W deriv_sum_eq_of_coeff_lem).matrixDetDef_90 β) := by
  have hT : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have artin_galois_eq_lem_782 : ∀ k, T₀.card ≤ G^[k] m := fun k => hT.trans (core_arithmetic_le_lem_262 hG k m)
  have h2 : 2 ≤ G^[4] m := (by omega : 2 ≤ m).trans (core_arithmetic_le_lem_262 hG 4 m)
  have sumDef_588 : ∀ s, (artinGaloisDef_576 W T₀ hind).ConvexMeasureNs1988 (G^[4] m) fun l => deriv_sum_eq_of_coeff_lem s ((artinGaloisDef_576 W T₀ hind).y l) := by
    intro s
    refine ⟨(Eq.le (by convert Fintype.card_fin T₀.card <;> rfl)).trans (artin_galois_eq_lem_782 4),
      (Eq.le (by convert Fintype.card_fin T₀.card <;> rfl)).trans (artin_galois_eq_lem_782 4), fun l => ?_⟩
    have h := h_sum_hyp_218 l s
    change deriv_sum_eq_of_coeff_lem s (combinatorics_graph_eq_of_finrank_lem W (polynomialRingsDef_90 T₀ l)) = _ at h
    change AlgOfSize _ (IsCardCardNeZeroPred W T₀) (deriv_sum_eq_of_coeff_lem s (IsCardCardNeZeroPred W T₀ l))
    rw [← artin_galois_eq_of_card_lem_2 W T₀ (fun t => hind.ne_zero t) l, h]
    split_ifs
    · exact polynomial_rings_prop_lem_778 _ h2
    · exact matrix_linear_le_lem_1434 _ (by omega)
  have hD : ∀ i s, AlgOfSize (G^[5] m) (IsCardCardNeZeroPred W T₀) (deriv_sum_eq_of_coeff_lem s (β i)) := fun i s =>
    artin_galois_prop_lem_2226 (hL.2.2.2.2.2.2.2.1 (artinGaloisDef_576 W T₀ hind) (G^[4] m) (deriv_sum_eq_of_coeff_lem s) (β i) (sumDef_588 s) (hβ i))
  have hI : ∀ i, AlgOfSize (G^[5] m) (IsCardCardNeZeroPred W T₀) (β i)⁻¹ := fun i =>
    artin_galois_prop_lem_2226 (hL.1 (artinGaloisDef_576 W T₀ hind) (G^[4] m) _ _ (hβ i) (hβ i)).2.2.2.1
  have hE : ∀ i s, AlgOfSize (G^[6] m) (IsCardCardNeZeroPred W T₀) (deriv_sum_eq_of_coeff_lem s (β i) / β i) := fun i s => by
    rw [div_eq_mul_inv]
    exact artin_galois_prop_lem_2226 (hL.1 (artinGaloisDef_576 W T₀ hind) (G^[5] m) _ _ (hD i s) (hI i)).2.1
  exact artin_galois_prop_lem_2226 ((hL.2.1 (artinGaloisDef_576 W T₀ hind) (G^[6] m) (Fin T₀.card)).2
    (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (β i) / β i) (by simpa using artin_galois_eq_lem_782 6) fun i j => hE i j)

end ArtinGaloisNs2852

namespace ArtinGaloisNs2852

variable (S : MatrixLinearNs708) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1264 {k K : Type} [Field k] [CommRing K] [Algebra k K] {r : ℕ} (t : k)
    (f : Fin (r + 1) → K) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval f (GeneratedCotangent.specialise t q) = aeval (fun o => o.elim (algebraMap k K t) f) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [GeneratedCotangent.specialise]
  | add p q hp hq => simp_all [GeneratedCotangent.specialise]
  | mul_X p o hp => cases o <;> simp_all [GeneratedCotangent.specialise]

private theorem artin_galois_prop_lem_862 (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) :
    QuotOfSize 2 (combinatorics_graph_eq_of_finrank_lem (mvpolyPolyAbsDef θ lam y)) (coreArithmeticDef_646 S θ lam y j b l ε) := by
  classical
  let σ := Fin (Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1)
  let e : Fin N × Fin (S.r + 1) → σ := fun matrix_det_prod_ne_zero_lem => (Fintype.equivFin _ (some (Sum.inr matrix_det_prod_ne_zero_lem))).succ
  have hε : ((ε : ℕ) : ℤ).natAbs ≤ 2 ^ 0 := by
    have := ε.isLt
    simp only [Int.natAbs_natCast, pow_zero]
    omega
  have hC : Bounded2 0 (MvPolynomial.C ((ε : ℕ) : ℤ) : MvPolynomial σ ℤ) := (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.2.1 _ hε
  have matrix_linear_le_lem_796 : Bounded2 2 (1 : MvPolynomial σ ℤ) := by
    simpa using (combinatorics_graph_eq_lem_6106 σ σ 2 2 0 0).2.2.2.1 1 (by norm_num)
  by_cases h0 : y (j, l) = 0 ∨ y (j, b) = 0
  · have h_step_hyp_62560 : coreArithmeticDef_646 S θ lam y j b l ε =
        aeval (combinatorics_graph_eq_of_finrank_lem (mvpolyPolyAbsDef θ lam y)) (MvPolynomial.C ((ε : ℕ) : ℤ) : MvPolynomial σ ℤ) := by
      apply Subtype.ext
      rcases h0 with h0 | h0 <;> simp [coreArithmeticDef_646, core_arithmetic_nonempty_lem, h0]
    exact ⟨MvPolynomial.C ((ε : ℕ) : ℤ), 1, (combinatorics_graph_eq_lem_6106 σ σ 0 2 _ 0).1 (by norm_num) hC, matrix_linear_le_lem_796, by simp,
      by rw [map_one, one_mul, h_step_hyp_62560]⟩
  · push_neg at h0
    obtain ⟨hl, hb⟩ := h0
    have hxl : combinatorics_graph_eq_of_finrank_lem (mvpolyPolyAbsDef θ lam y) (e (j, l)) = core_arithmetic_nonempty_lem S θ lam y j l := matrix_linear_eq_lem_1628 _ _ hl
    have hxb : combinatorics_graph_eq_of_finrank_lem (mvpolyPolyAbsDef θ lam y) (e (j, b)) = core_arithmetic_nonempty_lem S θ lam y j b := matrix_linear_eq_lem_1628 _ _ hb
    have hb' : core_arithmetic_nonempty_lem S θ lam y j b ≠ 0 := fun h => hb (congrArg Subtype.val h)
    have hX : ∀ v : σ, Bounded2 1 (X v : MvPolynomial σ ℤ) := (combinatorics_graph_eq_lem_6106 σ σ 1 1 0 0).2.2.1
    have hCX : Bounded2 1 (MvPolynomial.C ((ε : ℕ) : ℤ) * X (e (j, b)) : MvPolynomial σ ℤ) := by
      simpa using (combinatorics_graph_eq_lem_6106 σ σ 0 1 (MvPolynomial.C ((ε : ℕ) : ℤ)) (X (e (j, b)))).2.2.2.2.2.2.1 hC (hX _)
    refine ⟨X (e (j, l)) + MvPolynomial.C ((ε : ℕ) : ℤ) * X (e (j, b)), X (e (j, b)),
      (combinatorics_graph_eq_lem_6106 σ σ 1 1 (X (e (j, l))) _).2.2.2.2.2.1 (hX _) hCX,
      (combinatorics_graph_eq_lem_6106 σ σ 1 2 (X (e (j, b))) 0).1 (by norm_num) (hX _), ?_, ?_⟩
    · rw [aeval_X, hxb]
      exact hb'
    · rw [map_add, map_mul, aeval_X, aeval_X, aeval_C, hxl, hxb]
      simp only [coreArithmeticDef_646, algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      field_simp

private theorem artin_galois_prop_lem_1052 {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => mvpolyPolyAbsDef θ lam y t) {m : ℕ}
    (log_height_finrank_log_le_lem_8 : ∀ i, AlgOfSize m (fun t : T₀ => mvpolyPolyAbsDef θ lam y t) (mvpolyPolyAbsDef θ lam y i)) (j : Fin N) (b l : Fin (S.r + 1)) :
    AlgOfSize (G^[2] m) (IsCardCardNeZeroPred (mvpolyPolyAbsDef θ lam y) T₀) (core_arithmetic_nonempty_lem S θ lam y j l / core_arithmetic_nonempty_lem S θ lam y j b) := by
  have matrix_linear_exists_lem_288 : ∀ l, AlgOfSize m (IsCardCardNeZeroPred (mvpolyPolyAbsDef θ lam y) T₀) (core_arithmetic_nonempty_lem S θ lam y j l) := fun l =>
    artin_galois_prop_lem_834 _ T₀ le_rfl (some (.inr (j, l))) (log_height_finrank_log_le_lem_8 _)
  have hinv : AlgOfSize (G m) (IsCardCardNeZeroPred (mvpolyPolyAbsDef θ lam y) T₀) (core_arithmetic_nonempty_lem S θ lam y j b)⁻¹ :=
    (hL.1 (artinGaloisDef_576 _ T₀ hind) m _ _ (matrix_linear_exists_lem_288 b) (matrix_linear_exists_lem_288 b)).2.2.2.1
  rw [div_eq_mul_inv]
  exact artin_galois_prop_lem_2226 (k := 1) (hL.1 (artinGaloisDef_576 _ T₀ hind) (G m) _ _ (artin_galois_prop_lem_3028 (matrix_linear_exists_lem_288 l) (combinatorics_graph_le_lem_1332 hG m)) hinv).2.1

private theorem artin_galois_prop_lem_1212 {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => mvpolyPolyAbsDef θ lam y t) {m : ℕ}
    (log_height_finrank_log_le_lem_8 : ∀ i, AlgOfSize m (fun t : T₀ => mvpolyPolyAbsDef θ lam y t) (mvpolyPolyAbsDef θ lam y i)) (j : Fin N) (b l : Fin (S.r + 1))
    (ε : Fin 2) : AlgOfSize (G^[4] m) (IsCardCardNeZeroPred (mvpolyPolyAbsDef θ lam y) T₀) (coreArithmeticDef_646 S θ lam y j b l ε) := by
  have hq := artin_galois_prop_lem_1052 S θ lam y hL hG T₀ hind log_height_finrank_log_le_lem_8 j b l
  have hε : AlgOfSize (G^[3] m) (IsCardCardNeZeroPred (mvpolyPolyAbsDef θ lam y) T₀) (((ε : ℕ) : ℤ) : gen (mvpolyPolyAbsDef θ lam y)) :=
    artin_galois_prop_lem_2226 ((hL.1 (artinGaloisDef_576 _ T₀ hind) (G^[2] m) _ _ hq hq).2.2.2.2.2 _
      (by rw [Int.natAbs_natCast]; exact (Nat.le_of_lt_succ ε.isLt).trans Nat.one_le_two_pow))
  have h : AlgOfSize (G^[4] m) (IsCardCardNeZeroPred (mvpolyPolyAbsDef θ lam y) T₀)
      (core_arithmetic_nonempty_lem S θ lam y j l / core_arithmetic_nonempty_lem S θ lam y j b + (((ε : ℕ) : ℤ) : gen (mvpolyPolyAbsDef θ lam y))) :=
    artin_galois_prop_lem_2226 (hL.1 (artinGaloisDef_576 _ T₀ hind) (G^[3] m) _ _ (artin_galois_prop_lem_3028 hq (combinatorics_graph_le_lem_1332 hG _)) hε).1
  rw [Int.cast_natCast] at h
  exact h

private theorem artin_galois_prop_lem_1118 {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) {g : ℕ} (hS : S.PolynomialRingsNs1340 g θ)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => mvpolyPolyAbsDef θ lam y t) {m : ℕ} (hgm : g ≤ m)
    (log_height_finrank_log_le_lem_8 : ∀ i, AlgOfSize m (fun t : T₀ => mvpolyPolyAbsDef θ lam y t) (mvpolyPolyAbsDef θ lam y i)) (j : Fin N) (b : Fin (S.r + 1))
    (i : Fin p) (l : Fin (S.r + 1)) :
    AlgOfSize (G^[3] m) (IsCardCardNeZeroPred (mvpolyPolyAbsDef θ lam y) T₀) (artinGaloisDef_940 S θ lam y hθ j b i l) := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  choose q hqb h_step_hyp_14030 using fun a => hD.2.2.2.2.2.2.2 a b l
  have h_le_hyp_10964 : S.ω.g ≤ g := hD.2.2.2.2.2.1
  let κ := Fin S.ω.g ⊕ Option (Fin (S.r + 1))
  let w : κ → gen (mvpolyPolyAbsDef θ lam y) := Sum.elim (fun a => artinGaloisDef_268 S θ lam y (i, a))
    fun o => o.elim (artinGaloisDef_64 S θ lam y hθ) fun l' => core_arithmetic_nonempty_lem S θ lam y j l' / core_arithmetic_nonempty_lem S θ lam y j b
  let P : MvPolynomial κ ℤ := ∑ a, X (Sum.inl a) * rename Sum.inr (q a)
  have h_abs_hyp_36 : ∀ a ∈ (Finset.univ : Finset (Fin S.ω.g)), Bounded2 (1 + g) (X (Sum.inl a) * rename Sum.inr (q a) :
      MvPolynomial κ ℤ) := fun a _ =>
    (combinatorics_graph_eq_lem_6106 κ κ 1 g (X (Sum.inl a)) (rename Sum.inr (q a))).2.2.2.2.2.2.1
      ((combinatorics_graph_eq_lem_6106 κ κ 1 1 0 0).2.2.1 _)
      ((combinatorics_graph_eq_lem_6106 (Option (Fin (S.r + 1))) κ g g (q a) 0).2.2.2.2.2.2.2.2.2.1 (hqb a) _)
  have hP0 : Bounded2 (1 + g + S.ω.g) P := by
    simpa using ((combinatorics_graph_eq_lem_6106 κ (Fin S.ω.g) (1 + g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ h_abs_hyp_36).1
  have h_le_hyp_4158 : 1 + g + S.ω.g ≤ G^[2] m :=
    (by omega : 1 + g + S.ω.g ≤ 2 * m + 1).trans ((polynomial_rings_le_lem_358 hG m).trans (combinatorics_graph_le_lem_1332 hG _))
  have hP : Bounded2 (G^[2] m) P := (combinatorics_graph_eq_lem_6106 κ κ _ _ P 0).1 h_le_hyp_4158 hP0
  have matrix_linear_le_lem_796 : Bounded2 (G^[2] m) (1 : MvPolynomial κ ℤ) := by
    simpa using (combinatorics_graph_eq_lem_6106 κ κ (G^[2] m) 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have matrix_linear_eq_zero_lem_508 : m ≤ G^[2] m := core_arithmetic_le_lem_262 hG 2 m
  have hw : ∀ v, AlgOfSize (G^[2] m) (IsCardCardNeZeroPred (mvpolyPolyAbsDef θ lam y) T₀) (w v) := by
    rintro (a | _ | l')
    · exact artin_galois_prop_lem_834 _ T₀ matrix_linear_eq_zero_lem_508 (some (.inl (i, a))) (log_height_finrank_log_le_lem_8 _)
    · exact artin_galois_prop_lem_834 _ T₀ matrix_linear_eq_zero_lem_508 none (log_height_finrank_log_le_lem_8 _)
    · exact artin_galois_prop_lem_1052 S θ lam y hL hG T₀ hind log_height_finrank_log_le_lem_8 j b l'
  have h_eq_hyp_998 : aeval w P = artinGaloisDef_940 S θ lam y hθ j b i l := by
    apply Subtype.ext
    rw [mvpoly_poly_mem_lem_304]
    simp only [P, map_sum, map_mul, aeval_X, aeval_rename]
    change _ = ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← h_step_hyp_14030 a, polynomial_rings_eq_of_mvpoly_poly_lem_1264]
    refine congrArg₂ (· * ·) rfl (congrArg (fun f => aeval f (q a)) (funext fun o => ?_))
    cases o <;> simp [w, artinGaloisDef_64, core_arithmetic_nonempty_lem]
  exact artin_galois_prop_lem_2226 ((hL.2.1 (artinGaloisDef_576 _ T₀ hind) (G^[2] m) κ).1 w _ hw ⟨P, 1, hP, matrix_linear_le_lem_796, by simp, by rw [map_one]; exact (one_mul _).trans h_eq_hyp_998.symm⟩)

end ArtinGaloisNs2852

open Classical ArtinGaloisNs2852 in
theorem artin_galois_prop_lem_2452 {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) (S : MatrixLinearNs708) (g : ℕ) (θ : S.k)
    (hS : S.PolynomialRingsNs1340 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (val_fld_4140 : ∀ i, Exceptional g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.IsAbelianHeightsEqZeroPred8 (o j) (fun l => y (j, l))) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => mvpolyPolyAbsDef θ lam y t)
    (log_height_finrank_log_le_lem_8 : ∀ i, AlgOfSize m (fun t : T₀ => mvpolyPolyAbsDef θ lam y t) (mvpolyPolyAbsDef θ lam y i))
    (deriv_sum_eq_of_coeff_lem : Basis (Fin T₀.card) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    (h_sum_hyp_218 : CoreArithmeticNs3310.IsWittSubspaceEqPred632 (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem) (polynomialRingsDef_90 T₀)) :
    (frames S θ lam y deriv_sum_eq_of_coeff_lem).card ≤ G^[20] m ∧
      (∀ β ∈ frames S θ lam y deriv_sum_eq_of_coeff_lem, ∀ i, QuotOfSize 2 (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).x (β i)) ∧
      Field.FewOptimal (G^[20] m) ((polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).x ∘ polynomialRingsDef_90 T₀) (mvpolyPolyCoeffDef S θ lam y hθ n deriv_sum_eq_of_coeff_lem) := by
  have hc := hcard
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
  have hm : 2 ≤ m := by omega
  have hr : S.r + 1 ≤ m := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1.trans hgm
  have hT : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have log_le_fld_16 : N * (S.r + 1) ≤ m := by omega
  have hpg : p * S.ω.g ≤ m := by omega
  have prop_fld_212 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  have h_eq_hyp_744 : m * m * 2 ≤ m ^ 3 := by nlinarith
  have h_step_hyp_9142 : (IsCardAbsSumLePred2 S θ lam y).card ≤ m ^ 3 := by
    unfold IsCardAbsSumLePred2
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    calc N * ((S.r + 1) * ((S.r + 1) * 2)) = N * (S.r + 1) * (S.r + 1) * 2 := by ring
      _ ≤ m * m * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul log_le_fld_16 hr)
      _ ≤ m ^ 3 := h_eq_hyp_744
  have hframes : (frames S θ lam y deriv_sum_eq_of_coeff_lem).card ≤ (m ^ 3) ^ m := by
    unfold frames
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left h_step_hyp_9142 _).trans (Nat.pow_le_pow_right (by positivity) hT)
  have h_le_hyp_11598 : ∀ k ≤ 20, G^[k] m ≤ G^[20] m := fun k hk => core_arithmetic_le_lem_2330 hG hk m
  have hx : (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).x ∘ polynomialRingsDef_90 T₀ = IsCardCardNeZeroPred (mvpolyPolyAbsDef θ lam y) T₀ :=
    funext (artin_galois_eq_of_card_lem_2 _ T₀ fun t => hind.ne_zero t)
  have hmem : ∀ β ∈ frames S θ lam y deriv_sum_eq_of_coeff_lem, ∀ i, ∃ j b l ε, coreArithmeticDef_646 S θ lam y j b l ε = β i := by
    intro β hβ i
    unfold frames at hβ
    have h := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hβ).1 i
    unfold IsCardAbsSumLePred2 at h
    obtain ⟨q, -, hq⟩ := artin_galois_iff_lem_868.1 h
    exact ⟨_, _, _, _, hq⟩
  refine ⟨(matrix_linear_prop_of_poly_inj_lem hG hm (by linarith [hframes])).trans (h_le_hyp_11598 2 (by norm_num)), fun β hβ i => ?_, ?_, ?_⟩
  · obtain ⟨j, b, l, ε, h⟩ := hmem β hβ i
    rw [← h]
    exact artin_galois_prop_lem_862 S θ lam y j b l ε
  · refine (matrix_linear_prop_of_poly_inj_lem hG hm ?_).trans (h_le_hyp_11598 2 (by norm_num))
    unfold mvpolyPolyCoeffDef
    refine (card_le_lem_428 _ _ _ _ _ _).trans (le_trans (b := m ^ 3 + m ^ 3 + m + 1 + m + (m ^ 3) ^ m) ?_ ?_)
    · refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h_step_hyp_9142 ?_)
        ((card_le_lem_1200 _ _).trans ?_)) 1) ((card_le_lem_1200 _ _).trans ?_)) ((card_le_lem_1200 _ _).trans hframes)
      · by_cases hg0 : S.ω.g = 0
        · haveI : IsEmpty (Fin S.ω.g) := ⟨fun a => by have := a.isLt; omega⟩
          refine (Finset.card_le_one.2 fun a ha b hb => ?_).trans (by omega)
          obtain ⟨q, -, rfl⟩ := artin_galois_iff_lem_868.1 ha
          obtain ⟨q', -, rfl⟩ := artin_galois_iff_lem_868.1 hb
          apply Subtype.ext
          simp [artinGaloisDef_940]
        · have hp : p ≤ m := (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hg0)).trans hpg
          refine (card_le_lem_1200 _ _).trans ?_
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          calc N * ((S.r + 1) * (p * (S.r + 1))) = N * (S.r + 1) * (S.r + 1) * p := by ring
            _ ≤ m * m * m := Nat.mul_le_mul (Nat.mul_le_mul log_le_fld_16 hr) hp
            _ = m ^ 3 := by ring
      · rw [Finset.card_univ, Fintype.card_fin]
        exact (Nat.le_mul_of_pos_right N (Nat.succ_pos _)).trans log_le_fld_16
      · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact hpg
    · have h1 : 1 ≤ m ^ 3 := by omega
      linarith
  · rw [hx]
    intro v core_arithmetic_eq_lem_15176
    unfold mvpolyPolyCoeffDef at core_arithmetic_eq_lem_15176
    rcases artin_galois_iff_lem_864.1 core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
    swap
    · obtain ⟨β, hβ, rfl⟩ := artin_galois_iff_lem_868.1 core_arithmetic_eq_lem_15176
      refine artin_galois_prop_lem_3028 (artin_galois_prop_of_card_lem_76 hL hG _ T₀ hind deriv_sum_eq_of_coeff_lem h_sum_hyp_218 hcard β fun i => ?_) (h_le_hyp_11598 7 (by norm_num))
      obtain ⟨j, b, l, ε, h⟩ := hmem β hβ i
      rw [← h]
      exact artin_galois_prop_lem_1212 S θ lam y hL hG T₀ hind log_height_finrank_log_le_lem_8 j b l ε
    rcases artin_galois_iff_lem_864.1 core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
    swap
    · obtain ⟨ia, -, rfl⟩ := artin_galois_iff_lem_868.1 core_arithmetic_eq_lem_15176
      exact artin_galois_prop_lem_834 _ T₀ (core_arithmetic_le_lem_262 hG 20 m) (some (.inl ia)) (log_height_finrank_log_le_lem_8 _)
    rcases artin_galois_iff_lem_864.1 core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
    swap
    · obtain rfl := Finset.mem_singleton.1 core_arithmetic_eq_lem_15176
      exact artin_galois_prop_lem_834 _ T₀ (core_arithmetic_le_lem_262 hG 20 m) none (log_height_finrank_log_le_lem_8 none)
    rcases artin_galois_iff_lem_864.1 core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
    swap
    · obtain ⟨j, -, rfl⟩ := artin_galois_iff_lem_868.1 core_arithmetic_eq_lem_15176
      have h1 : AlgOfSize m (IsCardCardNeZeroPred (mvpolyPolyAbsDef θ lam y) T₀) 1 := polynomial_rings_prop_lem_778 _ hm
      have hn : AlgOfSize (G^[1] m) (IsCardCardNeZeroPred (mvpolyPolyAbsDef θ lam y) T₀) (((n j : ℕ) : ℤ) : gen (mvpolyPolyAbsDef θ lam y)) :=
        artin_galois_prop_lem_2226 (k := 0) ((hL.1 (artinGaloisDef_576 _ T₀ hind) m _ _ h1 h1).2.2.2.2.2 _ (by
          rw [Int.natAbs_natCast]
          exact ((hy j).2.1.trans hgm).trans (Nat.lt_two_pow_self (n := m)).le))
      have h := artin_galois_prop_lem_2226 (k := 1) (hL.1 (artinGaloisDef_576 _ T₀ hind) (G^[1] m) _ _ hn hn).2.2.2.1
      rw [Int.cast_natCast] at h
      exact artin_galois_prop_lem_3028 h (h_le_hyp_11598 2 (by norm_num))
    rcases artin_galois_iff_lem_864.1 core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
    · unfold IsCardAbsSumLePred2 at core_arithmetic_eq_lem_15176
      obtain ⟨q, -, rfl⟩ := artin_galois_iff_lem_868.1 core_arithmetic_eq_lem_15176
      exact artin_galois_prop_lem_3028 (artin_galois_prop_lem_1212 S θ lam y hL hG T₀ hind log_height_finrank_log_le_lem_8 _ _ _ _) (h_le_hyp_11598 4 (by norm_num))
    · obtain ⟨q, -, rfl⟩ := artin_galois_iff_lem_868.1 core_arithmetic_eq_lem_15176
      exact artin_galois_prop_lem_3028 (artin_galois_prop_lem_1118 S θ lam y hL hG hS hθ T₀ hind hgm log_height_finrank_log_le_lem_8 _ _ _ _) (h_le_hyp_11598 3 (by norm_num))

end Corollaries.LogCotangent.ArtinGaloisNs2802
