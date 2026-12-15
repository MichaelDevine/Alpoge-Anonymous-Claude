module
public import Proofs.ArtinGalois.ArtinGaloisNs2802MatrixLinearMem
public import Proofs.PolynomialRings.ArtinGaloisNs2802Value2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2802
open NumberField Height Module MvPolynomial AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs580

private theorem abelian_heights_le_lem_8 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem mono_eq_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b :=
  (monotone_nat_of_le_succ (f := fun k => G^[k] b) fun k => by
    show G^[k] b ≤ G^[k + 1] b
    rw [Function.iterate_succ_apply']
    exact abelian_heights_le_lem_8 hG _) hij

private theorem polynomial_rings_le_lem_358 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P 0).1 h hP

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 1 1 0 0).2.2.1 i

private theorem mvpoly_poly_tot_deg_le_lem_60 {σ : Type} {g : ℕ} (a : ℤ) (ha : a.natAbs ≤ 2 ^ g) : Bounded2 g (C a : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 a ha

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : Bounded2 g P) :
    Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem card_sum_mem_of_mvpoly_poly_lem_10 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((combinatorics_graph_eq_lem_6106 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

private theorem artin_galois_prop_lem_1126 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, witt_subspace_prop_of_mvpoly_poly_lem_190 h ha, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, h0, he⟩

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : AlgOfSize g y 0 :=
  ⟨X none, X_ne_zero _, witt_subspace_prop_of_mvpoly_poly_lem_190 hg (mvpoly_poly_inj_le_lem_8 none), by simp⟩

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

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_426 {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (y : Option (Fin (r + 1)) → L) (hy : y none = algebraMap k L θ) :
    aeval y q = aeval (y ∘ some) (GeneratedCotangent.specialise θ q) := by
  unfold GeneratedCotangent.specialise
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    cases n with
    | none => simp [hy]
    | some l => simp

variable {C : Type} [Field C] [CharZero C]

private def value_2 {ι : Type} (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private theorem mvpoly_poly_mem_lem_304 {ι : Type} (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem coeff_prop_lem_4 (S : MatrixLinearNs708) [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] {N p : ℕ}
    {g : ℕ} (θ : S.k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (lam : Fin p × Fin S.ω.g → S.E)
    (y : Fin N × Fin (S.r + 1) → C) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (h_le_hyp_10964 : S.ω.g ≤ g)
    (hc : ∀ a b l, Sized2 g θ (S.ω.c a b l)) (j : Fin N) (hn : 0 < n j ∧ n j ≤ g) (i : Fin p)
    (l : Fin (S.r + 1)) : QuotOfSize (2 * g + 1) (value_2 (mvpolyPolyAbsDef θ lam y)) (coeff S θ lam y hθ n o j i l) := by
  choose q hq hqc using fun a => hc a (o j) l
  let f : Option (Fin (S.r + 1)) → Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) :=
    fun o' => o'.elim none fun l' => some (Sum.inr (j, l'))
  have core_arithmetic_le_lem_1142 : (n j : C) ≠ 0 := Nat.cast_ne_zero.2 hn.1.ne'
  refine ⟨∑ a, X (some (Sum.inl (i, a))) * rename f (q a), MvPolynomial.C (n j : ℤ), ?_, ?_, ?_, ?_⟩
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ fun a _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 _) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 f (hq a)))
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  · exact mvpoly_poly_tot_deg_le_lem_60 _ (by rw [Int.natAbs_natCast]; exact (hn.2.trans (by omega : g ≤ 2 * g + 1)).trans Nat.lt_two_pow_self.le)
  · intro h
    have h' := congrArg Subtype.val h
    rw [mvpoly_poly_mem_lem_304] at h'
    simp at h'
    omega
  · apply Subtype.ext
    have h_abs_hyp_36 : ∀ a, aeval (fun o' => (value_2 (mvpolyPolyAbsDef θ lam y) (f o') : C)) (q a) =
        aeval (fun m => y (j, m)) (S.ω.c a (o j) l) := by
      intro a
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_426 θ (q a) _ rfl, hqc a]
      rfl
    rw [MulMemClass.coe_mul, mvpoly_poly_mem_lem_304, mvpoly_poly_mem_lem_304]
    show _ * sumDef_240 S lam y n o j i l = _
    simp only [sumDef_240, aeval_C, map_sum, map_mul, aeval_X, aeval_rename, Function.comp_def, h_abs_hyp_36]
    rw [eq_intCast, Int.cast_natCast, mul_inv_cancel_left₀ core_arithmetic_le_lem_1142]
    rfl

end ArtinGaloisNs580

open ArtinGaloisNs580 in
theorem artin_galois_prop_lem_1170 {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) (S : MatrixLinearNs708) (g : ℕ) (θ : S.k)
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
    (h_sum_hyp_218 : CoreArithmeticNs3310.IsWittSubspaceEqPred632 (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem) (polynomialRingsDef_90 T₀)) (j₀ : Fin N) (J₀ : Fin T₀.card → Fin p)
    (h0 : mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem J₀ ≠ 0) :
    (∀ J, QuotOfSize (G^[20] m) (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).x
      (mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem J / mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem J₀)) ∧
    ∀ J, AlgOfSize (G^[20] m) ((polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).x ∘ polynomialRingsDef_90 T₀) (mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem J) := by
  have h_le_hyp_15198 := polynomial_rings_prop_of_card_lem_20 hL hG (mvpolyPolyAbsDef θ lam y) T₀ deriv_sum_eq_of_coeff_lem m hcard hind log_height_finrank_log_le_lem_8
  obtain ⟨h_mem_hyp_2498, h_step_hyp_56674, -, -, h_step_hyp_23118, -, -, h_step_hyp_12012, -⟩ := hL
  obtain ⟨_, hD, -⟩ := hS
  let E : ArtinGaloisNs758 :=
    { K := gen (mvpolyPolyAbsDef θ lam y)
      τ := Fin T₀.card
      y := (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).x ∘ polynomialRingsDef_90 T₀
      indep := h_le_hyp_15198.2.1 }
  have matrix_linear_eq_zero_lem_508 : 2 ≤ m := by omega
  have h_measurable_hyp_90 : m ≤ G m := abelian_heights_le_lem_8 hG m
  have hTm : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have val_fld_4718 : G m ≤ G (G m) := abelian_heights_le_lem_8 hG _
  have val_fld_4290 : G (G m) ≤ G (G (G m)) := abelian_heights_le_lem_8 hG _
  have h_le_hyp_4158 := polynomial_rings_le_lem_358 hG m
  have hτ : ∀ b, T₀.card ≤ b → Fintype.card E.τ ≤ b := fun b h => (Fintype.card_fin _).trans_le h
  have hx : ∀ b, AlgOfSize (G m) E.y ((polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).x b) := h_le_hyp_15198.2.2.1
  have zmodDef_48 : ∀ i, AlgOfSize (G m) E.y (value_2 (mvpolyPolyAbsDef θ lam y) i) := by
    intro i
    by_cases hi : mvpolyPolyAbsDef θ lam y i = 0
    · have h_deriv_hyp_28 : value_2 (mvpolyPolyAbsDef θ lam y) i = 0 := Subtype.ext hi
      rw [h_deriv_hyp_28]
      exact matrix_linear_le_lem_1434 _ (by omega)
    · have h1 : value_2 (mvpolyPolyAbsDef θ lam y) i = (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).x (Fintype.equivFin _ i).succ :=
        Subtype.ext (by simp [value_2, polynomial_rings_eq_lem_1972, combinatorics_graph_eq_of_finrank_lem, cardDef_42, artinGaloisDef_62, hi])
      rw [h1]
      exact hx _
  have hcoeff : ∀ i l, AlgOfSize (G (G m)) E.y (coeff S θ lam y hθ n o j₀ i l) := fun i l =>
    (h_step_hyp_56674 E (G m) _).1 (value_2 (mvpolyPolyAbsDef θ lam y)) _ zmodDef_48
      (artin_galois_prop_lem_1126 (by omega)
        (coeff_prop_lem_4 S θ hθ lam y n o hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.2 j₀ ⟨(hy j₀).1, (hy j₀).2.1⟩ i l))
  have hderiv : ∀ t l, AlgOfSize (G (G m)) E.y (deriv_sum_eq_of_coeff_lem t (core_arithmetic_nonempty_lem S θ lam y j₀ l)) := by
    intro t l
    refine h_step_hyp_12012 E (G m) (deriv_sum_eq_of_coeff_lem t) (core_arithmetic_nonempty_lem S θ lam y j₀ l)
      ⟨hτ _ (hTm.trans h_measurable_hyp_90), hτ _ (hTm.trans h_measurable_hyp_90), fun s => ?_⟩ (zmodDef_48 (some (Sum.inr (j₀, l))))
    show AlgOfSize (G m) E.y (deriv_sum_eq_of_coeff_lem t ((polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).x (polynomialRingsDef_90 T₀ s)))
    rw [show deriv_sum_eq_of_coeff_lem t ((polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).x (polynomialRingsDef_90 T₀ s)) = if s = t then 1 else 0 from h_sum_hyp_218 s t]
    split_ifs
    · exact polynomial_rings_prop_lem_778 _ (by omega)
    · exact matrix_linear_le_lem_1434 _ (by omega)
  have hentry : ∀ (J : Fin T₀.card → Fin p) i t, AlgOfSize (G (G (G m))) E.y
      (∑ l, coeff S θ lam y hθ n o j₀ (J i) l * deriv_sum_eq_of_coeff_lem t (core_arithmetic_nonempty_lem S θ lam y j₀ l)) := by
    intro J i t
    refine (h_step_hyp_56674 E (G (G m)) _).1 (Sum.elim (fun absDef_184 : Fin p × Fin (S.r + 1) => coeff S θ lam y hθ n o j₀ absDef_184.1 absDef_184.2)
      (fun IsMatrixLinearExistsPred212 : Fin T₀.card × Fin (S.r + 1) => deriv_sum_eq_of_coeff_lem IsMatrixLinearExistsPred212.1 (core_arithmetic_nonempty_lem S θ lam y j₀ IsMatrixLinearExistsPred212.2))) _
      (fun absDef_184 => ?_) ⟨∑ l, X (Sum.inl (J i, l)) * X (Sum.inr (t, l)), MvPolynomial.C 1, ?_, ?_, ?_, ?_⟩
    · rcases absDef_184 with absDef_184 | IsMatrixLinearExistsPred212
      · exact hcoeff _ _
      · exact hderiv _ _
    · refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ fun l _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 _) (mvpoly_poly_inj_le_lem_8 _))
      rw [Finset.card_univ, Fintype.card_fin]
      have := hD.2.2.2.1
      omega
    · exact mvpoly_poly_tot_deg_le_lem_60 1 (by simpa using Nat.one_le_two_pow)
    · simp
    · simp [map_sum]
  have h_step_hyp_22058 : ∀ J, AlgOfSize (G (G (G (G m)))) E.y (mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem J) := fun J =>
    (h_step_hyp_56674 E (G (G (G m))) (Fin T₀.card)).2
      (Matrix.of fun i t => ∑ l, coeff S θ lam y hθ n o j₀ (J i) l * deriv_sum_eq_of_coeff_lem t (core_arithmetic_nonempty_lem S θ lam y j₀ l))
      (by rw [Fintype.card_fin]; omega) fun i t => hentry J i t
  have h_norm_lt_hyp_22 : G m ≤ G^[6] m := mono_eq_lem hG m (i := 1) (by norm_num)
  refine ⟨fun J => ?_, fun J => artin_galois_prop_lem_3028 (mono_eq_lem hG m (i := 4) (by norm_num)) (h_step_hyp_22058 J)⟩
  have hinv := (h_mem_hyp_2498 E _ _ _ (h_step_hyp_22058 J₀) (h_step_hyp_22058 J)).2.2.2.1
  have h_eq_hyp_4880 := (h_mem_hyp_2498 E (G (G (G (G (G m))))) _ _ (artin_galois_prop_lem_3028 (abelian_heights_le_lem_8 hG _) (h_step_hyp_22058 J)) hinv).2.1
  rw [div_eq_mul_inv]
  refine artin_galois_prop_lem_1126 (mono_eq_lem hG m (i := 7) (by norm_num))
    (h_step_hyp_23118 E _ _ (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).x _ ⟨hτ _ (hTm.trans (h_measurable_hyp_90.trans h_norm_lt_hyp_22)),
      (Fintype.card_fin _).trans_le (h_le_hyp_15198.1.trans h_norm_lt_hyp_22), fun b => artin_galois_prop_lem_3028 h_norm_lt_hyp_22 (hx b)⟩ h_eq_hyp_4880 ?_)
  exact (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).adjoin_x.ge IntermediateField.mem_top

end Corollaries.LogCotangent.ArtinGaloisNs2802
