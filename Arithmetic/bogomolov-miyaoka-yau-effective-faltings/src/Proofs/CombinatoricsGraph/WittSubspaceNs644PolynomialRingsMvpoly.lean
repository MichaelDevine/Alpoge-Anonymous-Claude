module
public import Proofs.PolynomialRings.WittSubspaceNs644CoreArithmeticExists
public import Proofs.PolynomialRings.ArtinGaloisNs2802CardLePred110
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs644
open Module MvPolynomial Arithmetic2.V.EffectiveForm WittSubspaceNs988 ArtinGaloisNs2802.PolynomialRingsNs1236

variable {G : ℕ → ℕ} {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.SchemesCurvesNs168 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_240 {σ : Type} {m m' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 m P) (h : m ≤ m') :
    Bounded2 m' P :=
  (combinatorics_graph_eq_lem_6106 σ σ m m' P 0).1 h hP

private theorem artin_galois_prop_lem_3028 {τ L : Type} [CommRing L] {y : τ → L} {x : L} {m m' : ℕ} (h : m ≤ m')
    (hx : AlgOfSize m y x) : AlgOfSize m' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, polynomial_rings_prop_of_mvpoly_poly_lem_240 hb h, he⟩

private theorem matrix_linear_le_lem_1434 {τ L : Type} [CommRing L] (y : τ → L) {m : ℕ} (hm : 1 ≤ m) : AlgOfSize m y 0 :=
  ⟨X none, X_ne_zero _, polynomial_rings_prop_of_mvpoly_poly_lem_240 ((combinatorics_graph_eq_lem_6106 (Option τ) τ 1 1 0 0).2.2.1 none) hm, by simp⟩

private theorem card_le_lem_506 (hΦ : Φ.PolynomialRingsNs1340 g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have h := hΦ.2.1
  have hU : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have hT : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (Fintype.card_fin _).le
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

private theorem inj_le_lem_42 (hΦ : Φ.PolynomialRingsNs1340 g c U T) : Φ.n ≤ g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := by
    intro i j hij
    have h := ha i j
    rw [← hij, ha i i, if_pos rfl] at h
    by_contra coeff_ne_zero_of_val_lem
    rw [if_neg coeff_ne_zero_of_val_lem] at h
    exact one_ne_zero h
  have h := Fintype.card_le_of_injective a hinj
  rw [Fintype.card_fin, Fintype.card_fin] at h
  have := hΦ.2.1
  omega

private theorem combinatorics_graph_prop_lem_650 (hΦ : Φ.PolynomialRingsNs1340 g c U T) (i : Fin Φ.n) {m : ℕ} (hm : g ≤ m) (t : U ⊕ T) :
    AlgOfSize m (polynomialRingsDef_1208 c U ξ T) (Φ.D i (polynomialRingsDef_1208 c U ξ T t)) := by
  cases t with
  | inl j =>
    have h : Φ.D i (polynomialRingsDef_1208 c U ξ T (Sum.inl j)) = 0 := Derivation.map_algebraMap _ _
    rw [h]
    exact matrix_linear_le_lem_1434 _ (by have := hΦ.2.1; omega)
  | inr t => exact artin_galois_prop_lem_3028 hm ((hΦ.2.2.2.2.2.2 t).2 i)

private theorem artin_galois_prop_lem_862 {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (l : Fin (r + 1))
    {m : ℕ} (hm : 2 ≤ m) : QuotOfSize m ξ (ξ l / ξ b) ∧ QuotOfSize m ξ (coreArithmeticDef_646 ξ b β l) := by
  have hX : ∀ i, Bounded2 m (X i : MvPolynomial (Fin (r + 1)) ℤ) := fun i =>
    polynomial_rings_prop_of_mvpoly_poly_lem_240 ((combinatorics_graph_eq_lem_6106 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 i) (by omega)
  have h_step_hyp_30444 : Bounded2 m (X b + X l : MvPolynomial (Fin (r + 1)) ℤ) :=
    polynomial_rings_prop_of_mvpoly_poly_lem_240 ((combinatorics_graph_eq_lem_6106 (Fin (r + 1)) (Fin (r + 1)) 1 1 (X b) (X l)).2.2.2.2.2.1
      ((combinatorics_graph_eq_lem_6106 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 b)
      ((combinatorics_graph_eq_lem_6106 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 l)) hm
  have hq : QuotOfSize m ξ (ξ l / ξ b) :=
    ⟨X l, X b, hX l, hX b, by simpa using hb, by rw [aeval_X, aeval_X]; field_simp⟩
  refine ⟨hq, ?_⟩
  unfold coreArithmeticDef_646
  cases h : β l with
  | false => exact hq
  | true =>
    refine ⟨X b + X l, X b, h_step_hyp_30444, hX b, by simpa using hb, ?_⟩
    simp only [map_add, aeval_X, cond_true]
    field_simp

private theorem matrix_linear_prop_of_poly_inj_lem (hG : CoreArithmeticNs3170 G) (g : ℕ) : (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g ≤ G^[3] g := by
  set A := (g + 2) ^ (g + 2) with h_step_hyp_60346
  have hA : A ≤ G g := hG.2 g
  have hA1 : 0 < A := Nat.pow_pos (by omega)
  have h1 : 2 ^ (g + 1) + 1 ≤ A := by
    have h4 : 2 ^ (g + 2) ≤ A := Nat.pow_le_pow_left (by omega) _
    have h5 := Nat.one_le_two_pow (n := g + 1)
    rw [pow_succ 2 (g + 1)] at h4
    omega
  have h2 : (g + 1) ^ (g + 1) ≤ A :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : g * g ≤ A := by
    have core_arithmetic_eq_lem_23628 : g * g ≤ (g + 2) ^ 2 := by nlinarith
    exact core_arithmetic_eq_lem_23628.trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g
        = (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * (g * g) := by ring
    _ ≤ A ^ A * A := Nat.mul_le_mul ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right hA1 h2)) h3
    _ = A ^ (A + 1) := by ring
    _ ≤ (A + 2) ^ (A + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G A := hG.2 A
    _ ≤ G (G g) := hG.1 hA
    _ ≤ G^[3] g := hG.core_arithmetic_le_lem_2330 (i := 2) (j := 3) (by norm_num) le_rfl

private def mvpolyPolyMvpolyDef_280 {σ : Type} (v : σ → K) (H : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ H).map (aeval v).toRingHom

private theorem combinatorics_graph_eq_of_mvpoly_poly_lem_72 {σ : Type} (v : σ → K) (H : MvPolynomial (Option σ) ℤ) (x : K) :
    (mvpolyPolyMvpolyDef_280 v H).eval x = aeval (fun o : Option σ => o.elim x v) H := by
  unfold mvpolyPolyMvpolyDef_280
  rw [Polynomial.eval_map]
  induction H using MvPolynomial.induction_on with
  | C a =>
    simp only [map_intCast, aeval_C, algebraMap_int_eq, eq_intCast]
    exact map_intCast (Polynomial.eval₂RingHom _ x) a
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o with
    | none => simp [optionEquivLeft_X_none]
    | some s => simp [optionEquivLeft_X_some]

private theorem combinatorics_graph_ne_zero_of_mvpoly_poly_lem_12 {σ : Type} {v : σ → K} (core_arithmetic_eq_lem_15176 : AlgebraicIndependent ℚ v)
    {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0) : mvpolyPolyMvpolyDef_280 v H ≠ 0 := by
  have hinj : Function.Injective (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    change aeval v p = 0 at hp
    rw [← aeval_map_algebraMap ℚ] at hp
    exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [core_arithmetic_eq_lem_15176.eq_zero_of_aeval_eq_zero _ hp, map_zero])
  unfold mvpolyPolyMvpolyDef_280
  rw [Ne, Polynomial.map_eq_zero_iff hinj]
  exact fun h => hH ((optionEquivLeft ℤ σ).injective (by rw [h, map_zero]))

private theorem nat_deg_le_of_mvpoly_poly_lem_8 {σ : Type} (v : σ → K) {H : MvPolynomial (Option σ) ℤ} {e : ℕ}
    (hH : Bounded2 e H) : (mvpolyPolyMvpolyDef_280 v H).natDegree ≤ e :=
  Polynomial.natDegree_map_le.trans
    ((combinatorics_graph_eq_lem_6106 σ σ e e 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H hH).1

abbrev ConvexMeasureNs564 (g : ℕ) (Φ : ω.SchemesCurvesNs168 o ξ) (c : γ → k) (U : Finset γ) (T : Finset (Fin (r + 1))) : Type :=
  {β : K × Fin Φ.n // AlgOfSize g (polynomialRingsDef_1208 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0}

theorem card_le_lem_840 (hG : CoreArithmeticNs3170 G) (hΦ : Φ.PolynomialRingsNs1340 g c U T) :
    Finite (ConvexMeasureNs564 g Φ c U T) ∧ Nat.card (ConvexMeasureNs564 g Φ c U T) ≤ G^[3] g := by
  classical
  let S := (IsMvpolyPolyCardLePred38 (Option (U ⊕ T)) g).filter fun H => H ≠ 0 ∧ Bounded2 g H
  let F : Finset K := S.biUnion fun H => (mvpolyPolyMvpolyDef_280 (polynomialRingsDef_1208 c U ξ T) H).roots.toFinset
  have hmem : ∀ β : ConvexMeasureNs564 g Φ c U T, β.1.1 ∈ F := by
    intro β
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_mem_hyp_2294⟩ := β.2.1
    refine Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨supp_mem_of_mvpoly_poly_lem_4 h_step_hyp_60686, h_ne_zero_hyp_280, h_step_hyp_60686⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (combinatorics_graph_ne_zero_of_mvpoly_poly_lem_12 hΦ.2.2.2.2.1 h_ne_zero_hyp_280), Polynomial.IsRoot,
      combinatorics_graph_eq_of_mvpoly_poly_lem_72]
    exact h_mem_hyp_2294
  let f : ConvexMeasureNs564 g Φ c U T → F × Fin Φ.n := fun β => (⟨β.1.1, hmem β⟩, β.1.2)
  have hf : Function.Injective f := by
    intro β β' h
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  refine ⟨Finite.of_injective f hf, ?_⟩
  have hcard : Nat.card (ConvexMeasureNs564 g Φ c U T) ≤ F.card * Φ.n := by
    refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin]
  have hF : F.card ≤ S.card * g := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun H hH => ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul]))
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (nat_deg_le_of_mvpoly_poly_lem_8 _ (Finset.mem_filter.1 hH).2.2))
  have hσ : Fintype.card (Option (U ⊕ T)) ≤ g + 1 := by
    rw [Fintype.card_option]
    have := card_le_lem_506 hΦ
    omega
  have hS : S.card ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) :=
    (Finset.card_filter_le _ _).trans (card_le_lem_734.trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hσ)))
  calc Nat.card (ConvexMeasureNs564 g Φ c U T) ≤ F.card * Φ.n := hcard
    _ ≤ S.card * g * g := Nat.mul_le_mul hF (inj_le_lem_42 hΦ)
    _ ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
    _ ≤ G^[3] g := matrix_linear_prop_of_poly_inj_lem hG g

theorem polynomial_rings_prop_lem_688 (hΦ : Φ.PolynomialRingsNs1340 g c U T) (j : γ) :
    AlgOfSize g (polynomialRingsDef_1208 c U ξ T) (algebraMap k K (c j)) := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_mem_hyp_2294⟩ := hΦ.2.2.2.2.2.1 j
  refine ⟨rename (Option.map Sum.inl) H, fun h => h_ne_zero_hyp_280 (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h, map_zero])), (combinatorics_graph_eq_lem_6106 (Option U) (Option (U ⊕ T)) g g H 0).2.2.2.2.2.2.2.2.2.1 h_step_hyp_60686 _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (U ⊕ T) => o.elim (algebraMap k K (c j)) (polynomialRingsDef_1208 c U ξ T)) ∘ Option.map Sum.inl) =
      algebraMap k K ∘ fun o : Option U => o.elim (c j) fun j : U => c j := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, h_mem_hyp_2294, map_zero]

theorem combinatorics_graph_prop_lem_1190 (hΦ : Φ.PolynomialRingsNs1340 g c U T) (l : Fin (r + 1)) :
    AlgOfSize g (polynomialRingsDef_1208 c U ξ T) (ξ l) :=
  (hΦ.2.2.2.2.2.2 l).1

theorem artin_galois_prop_lem_1542 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) (hΦ : Φ.PolynomialRingsNs1340 g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    AlgOfSize (G^[2] g) (polynomialRingsDef_1208 c U ξ T) (ξ l / ξ b) ∧
      AlgOfSize (G^[2] g) (polynomialRingsDef_1208 c U ξ T) (coreArithmeticDef_646 ξ b β l) := by
  obtain ⟨-, h_step_hyp_56674, -⟩ := hL
  let E : ArtinGaloisNs758 := { K := K, τ := U ⊕ T, y := polynomialRingsDef_1208 c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hw : ∀ l, AlgOfSize (G g) E.y (ξ l) := fun l => artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 1 g) (hΦ.2.2.2.2.2.2 l).1
  have h2 : 2 ≤ G g := by have := hG.witt_subspace_le_lem_236 g; omega
  obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := artin_galois_prop_lem_862 hb β l h2
  exact ⟨(h_step_hyp_56674 E (G g) (Fin (r + 1))).1 ξ _ hw polynomial_rings_eq_lem_774, (h_step_hyp_56674 E (G g) (Fin (r + 1))).1 ξ _ hw norm_le_lem_540⟩

theorem combinatorics_graph_prop_lem_976 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) (hΦ : Φ.PolynomialRingsNs1340 g c U T) {m : ℕ} (hm : g ≤ m)
    {u : K} (hu : AlgOfSize m (polynomialRingsDef_1208 c U ξ T) u) (i : Fin Φ.n) :
    AlgOfSize (G^[3] m) (polynomialRingsDef_1208 c U ξ T) u⁻¹ ∧ AlgOfSize (G^[3] m) (polynomialRingsDef_1208 c U ξ T) (Φ.D i u / u) := by
  haveI := lin_indep_sum_exists_lem_12 (k := k) (K := K)
  obtain ⟨h_mem_hyp_2498, -, -, -, -, -, -, h_step_hyp_12012, -⟩ := hL
  let E : ArtinGaloisNs758 := { K := K, τ := U ⊕ T, y := polynomialRingsDef_1208 c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hcard : Fintype.card E.τ ≤ m := (card_le_lem_506 hΦ).trans hm
  have hinv : AlgOfSize (G m) E.y u⁻¹ := (h_mem_hyp_2498 E m u u hu hu).2.2.2.1
  have hD : AlgOfSize (G m) E.y (Φ.D i u) :=
    h_step_hyp_12012 E m ((Φ.D i).restrictScalars ℚ) u ⟨hcard, hcard, combinatorics_graph_prop_lem_650 hΦ i hm⟩ hu
  have hq : AlgOfSize (G (G m)) E.y (Φ.D i u / u) := by
    rw [div_eq_mul_inv]
    exact (h_mem_hyp_2498 E (G m) _ _ hD hinv).2.1
  exact ⟨artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 3) (by norm_num) le_rfl) hinv,
    artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (i := 2) (j := 3) (by norm_num) le_rfl) hq⟩

theorem combinatorics_graph_prop_lem_256 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) (hΦ : Φ.PolynomialRingsNs1340 g c U T) {m : ℕ} (hm : g ≤ m)
    (y : Fin Φ.n → K) (hy : ∀ i, AlgOfSize m (polynomialRingsDef_1208 c U ξ T) (y i)) :
    AlgOfSize (G^[5] m) (polynomialRingsDef_1208 c U ξ T) (matrixDetDef_46 Φ y) := by
  have h_step_hyp_1538 : ∀ a t, AlgOfSize (G^[3] m) (polynomialRingsDef_1208 c U ξ T) (Φ.D t (y a) / y a) := fun a t =>
    (combinatorics_graph_prop_lem_976 hL hG hΦ hm (hy a) t).2
  obtain ⟨-, h_step_hyp_56674, -⟩ := hL
  let E : ArtinGaloisNs758 := { K := K, τ := U ⊕ T, y := polynomialRingsDef_1208 c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hn : Fintype.card (Fin Φ.n) ≤ G^[3] m := by
    rw [Fintype.card_fin]
    exact ((inj_le_lem_42 hΦ).trans hm).trans (hG.core_arithmetic_le_lem_262 3 m)
  have h := (h_step_hyp_56674 E (G^[3] m) (Fin Φ.n)).2 (Matrix.of fun a t => Φ.D t (y a) / y a) hn fun a t => h_step_hyp_1538 a t
  rw [← Function.iterate_succ_apply' G 3 m] at h
  exact artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) h

end Corollaries.LogCotangent.WittSubspaceNs644
