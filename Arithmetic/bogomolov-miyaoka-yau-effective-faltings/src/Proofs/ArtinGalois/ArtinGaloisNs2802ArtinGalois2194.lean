module
public import Proofs.CoreArithmetic.ArtinGaloisNs2802MvpolyPolyAbs
public import Proofs.PolynomialRings.ArtinGaloisNs2802Value2
public import Proofs.ArtinGalois.ArtinGaloisNs2802MatrixDetSum
public import Proofs.ArtinGalois.ArtinGaloisNs2802AbelianHeightsLe
public import Proofs.WittSubspace.ArtinGaloisNs2802CoeffEq
public import Proofs.PolynomialRings.ArtinGaloisNs2802CardLePred110
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.ArtinGalois.ArtinGaloisNs1152WittSubspaceLe
public import Proofs.CombinatoricsGraph.PolynomialRingsNs496CombinatoricsGraphProd
public import Proofs.WittSubspace.LogCotangentMvpolyPolyFin

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2802
open NumberField Height Module MvPolynomial AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm

private theorem artin_galois_prop_lem_2194 {K τ : Type} [Field K] [CharZero K] {u : τ → K}
    (hu : AlgebraicIndependent ℚ u) {e : ℕ} {x : K} (hx : AlgOfSize e u x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range u)) x := by
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_274, hp0, hpx⟩ := PolynomialRingsNs10.ArtinGaloisNs1152.artin_galois_prop_lem_1890 hu hx
  let f : Algebra.adjoin ℚ (Set.range u) →+* IntermediateField.adjoin ℚ (Set.range u) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range u))).toRingHom
  have hf : Function.Injective f := Subalgebra.inclusion_injective _
  refine ⟨matrix_linear_eq_of_mvpoly_poly_lem_274.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  convert hpx using 2
  exact RingHom.ext fun _ => rfl

private theorem artin_galois_mem_of_mvpoly_poly_lem_66 {K F σ : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℤ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ K) a, eq_intCast (algebraMap ℤ F) a]
    exact ⟨intCast_mem z.A a, z.artin_galois_eq_lem_28 a⟩
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [z.artin_galois_mem_lem_22 hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [z.artin_galois_mem_lem_24 hp.1 (hx i), hp.2]⟩

private theorem abelian_heights_prop_lem_648 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : IsWittSubspaceLePred70 g P T) : IsWittSubspaceLePred70 g' P T := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨h1.trans h, h2, fun b => ?_, fun j => (combinatorics_graph_eq_lem_6106 _ ℤ _ _ _ (P.g j)).1 h (h4 j)⟩
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_eq_hyp_7448⟩ := h3 b
  exact ⟨H, h_ne_zero_hyp_280, (combinatorics_graph_eq_lem_6106 _ ℤ _ _ H H).1 h h_step_hyp_60686, h_eq_hyp_7448⟩

open Classical in
private def mvpolyPolyDef_630 {C ι : Type} [Field C] [Fintype ι] (W : ι → C) (b : Fin (Fintype.card ι + 1)) :
    MvPolynomial ι ℤ :=
  (Fin.cons 1 (fun b => if W ((Fintype.equivFin ι).symm b) = 0 then 1 else X ((Fintype.equivFin ι).symm b)) :
    Fin (Fintype.card ι + 1) → MvPolynomial ι ℤ) b

open Classical in
private def MatrixLinearNs2548 {C F ι : Type} [Field C] [Field F] [Fintype ι] (W : ι → C) (x : ι → F) :
    Fin (Fintype.card ι + 1) → F :=
  Fin.cons (1 : F) fun b => if W ((Fintype.equivFin ι).symm b) = 0 then 1 else x ((Fintype.equivFin ι).symm b)

private theorem combinatorics_graph_prop_of_sum_lem_12 {C F ι : Type} [Field C] [CharZero C] [Field F] [Fintype ι] (W : ι → C)
    (x : ι → F) (b : Fin (Fintype.card ι + 1)) : aeval x (mvpolyPolyDef_630 W b) = MatrixLinearNs2548 W x b := by
  classical
  induction b using Fin.cases with
  | zero => simp [mvpolyPolyDef_630, MatrixLinearNs2548]
  | succ b => by_cases h : W ((Fintype.equivFin ι).symm b) = 0 <;> simp [mvpolyPolyDef_630, MatrixLinearNs2548, h]

private theorem artin_galois_eq_lem_2338 {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C) :
    MatrixLinearNs2548 W W = cardDef_42 W := by
  classical
  funext b
  induction b using Fin.cases with
  | zero => simp [MatrixLinearNs2548, cardDef_42]
  | succ b => by_cases h : W ((Fintype.equivFin ι).symm b) = 0 <;> simp [MatrixLinearNs2548, cardDef_42, artinGaloisDef_62, h]

private theorem artin_galois_eq_of_mvpoly_poly_lem_158 {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C)
    (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) : ((aeval (combinatorics_graph_eq_of_finrank_lem W) Q : gen W) : C) = aeval (cardDef_42 W) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => simp [hp, hp']
  | mul_X p i hp => simp [hp, combinatorics_graph_eq_of_finrank_lem]

private theorem artin_galois_eq_of_mvpoly_poly_lem_296 {C F ι : Type} [Field C] [CharZero C] [Field F] [Fintype ι] (W : ι → C)
    (x : ι → F) (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) :
    aeval x (bind₁ (mvpolyPolyDef_630 W) Q) = aeval (MatrixLinearNs2548 W x) Q := by
  rw [aeval_bind₁]
  exact congrArg (fun v => aeval v Q) (funext fun b => combinatorics_graph_prop_of_sum_lem_12 W x b)

private theorem artin_galois_eq_of_mvpoly_poly_lem_264 {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C)
    (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) :
    aeval W (bind₁ (mvpolyPolyDef_630 W) Q) = ((aeval (combinatorics_graph_eq_of_finrank_lem W) Q : gen W) : C) := by
  rw [artin_galois_eq_of_mvpoly_poly_lem_296, artin_galois_eq_lem_2338, artin_galois_eq_of_mvpoly_poly_lem_158]

private theorem witt_subspace_eq_zero_lem_200 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [CoreArithmeticNs62.val, dif_pos (zero_mem z.A)]
  exact map_zero z.φ

private theorem artin_galois_prop_lem_1126 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := hx
  exact ⟨a, b, (combinatorics_graph_eq_lem_6106 _ ℤ _ _ a a).1 h ha, (combinatorics_graph_eq_lem_6106 _ ℤ _ _ b b).1 h hb, polynomial_rings_eq_lem_496, hab⟩

private theorem witt_subspace_prop_lem_302 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g w x) : AlgOfSize g' w x := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_eq_hyp_7448⟩ := hx
  exact ⟨H, h_ne_zero_hyp_280, (combinatorics_graph_eq_lem_6106 _ ℤ _ _ H H).1 h h_step_hyp_60686, h_eq_hyp_7448⟩

theorem artin_galois_prop_lem_1178 {G : ℕ → ℕ} (h_step_hyp_55074 : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (S : MatrixLinearNs708) (g : ℕ)
    (θ : S.k) (hS : S.PolynomialRingsNs1340 g θ) (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C]
    [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E) (w : Derivation S.E C C → Fin p → C)
    (hN : 0 < N) (val_fld_4140 : ∀ i, Exceptional g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.IsAbelianHeightsEqZeroPred8 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value_2 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (h_scheme_eq_hyp_10 : ∀ D, MatrixLinearNs836 w D → D = 0) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))))) (hT₀ : T₀.Nonempty)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => mvpolyPolyAbsDef θ lam y t)
    (log_height_finrank_log_le_lem_8 : ∀ i, AlgOfSize m (fun t : T₀ => mvpolyPolyAbsDef θ lam y t) (mvpolyPolyAbsDef θ lam y i)) :
    ∃ h : MvPolynomial (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ, Bounded2 (G^[90] m) h ∧
      aeval (mvpolyPolyAbsDef θ lam y) h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F]
      (x : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F), Specialises (mvpolyPolyAbsDef θ lam y) x →
      aeval x h ≠ 0 → ∀ T : Finset (FinitePlace F),
        (∀ v ∉ T, ∃ j, IsFinPlacePropPred2 S.ω.Λ v fun l => x (some (.inr (j, l)))) →
        ∑ i, logHeight₁ (x i) ≤ G^[90] m * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
          G^[90] (m + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨-, -, -, hmono, h_step_hyp_16020, -⟩ := core_arithmetic_eq_lem_4820 G h_step_hyp_55074
  obtain ⟨hL, -, h_step_hyp_48220, -, -, -, -, h_step_hyp_10084, h_mem_hyp_2840⟩ := hT
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS'
  have hθ : IntermediateField.adjoin ℚ {θ} = ⊤ := hD.1
  set W := mvpolyPolyAbsDef θ lam y with h_eq_hyp_5796
  have matrix_linear_eq_zero_lem_508 : m + 2 ≤ G m := by
    have h1 : m + 2 ≤ (m + 2) ^ (m + 2) := Nat.le_self_pow (by omega) _
    exact h1.trans (h_step_hyp_55074.2 m)
  set m₁ := G m with h_step_hyp_2252
  have h_card_hyp_108 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m₁ := by omega
  have h_le_hyp_5870 : g ≤ m₁ := by omega
  have hsz₁ : ∀ i, AlgOfSize m₁ (fun t : T₀ => W t) (W i) := fun i => by
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_eq_hyp_7448⟩ := log_height_finrank_log_le_lem_8 i
    exact ⟨H, h_ne_zero_hyp_280, (combinatorics_graph_eq_lem_6106 _ ℤ _ _ H H).1 (by omega) h_step_hyp_60686, h_eq_hyp_7448⟩
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i) :=
    fun i => artin_galois_prop_lem_2194 hind (log_height_finrank_log_le_lem_8 i)
  obtain ⟨deriv_sum_eq_of_coeff_lem, h_sum_hyp_218⟩ := polynomial_rings_eq_lem_2502 W T₀ hind halg
  set P := polynomial_rings_eq_lem_1972 W deriv_sum_eq_of_coeff_lem with h_step_hyp_50862
  have h_le_hyp_15198 : IsWittSubspaceLePred70 (G m₁) P (polynomialRingsDef_90 T₀) := polynomial_rings_prop_of_card_lem_20 hL h_step_hyp_55074 W T₀ deriv_sum_eq_of_coeff_lem m₁ h_card_hyp_108 hind hsz₁
  set j₀ : Fin N := ⟨0, hN⟩
  obtain ⟨J, h_lt_hyp_1466, h_lin_indep_hyp_66⟩ := artin_galois_prop_of_sum_lem_16 S g θ hθ C N p n o y lam w hy h_scheme_eq_hyp_10 T₀ hT₀ hind halg deriv_sum_eq_of_coeff_lem j₀
  set f : Fin (T₀.card + 1) → P.K := fun s => mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem (J s) with h_step_hyp_24744
  obtain ⟨hQf, h_step_hyp_352⟩ := artin_galois_prop_lem_1170 hL h_step_hyp_55074 S g θ hS hθ C N p n o y lam val_fld_4140
    (fun j => ⟨(hy j).1, (hy j).2.1, (hy j).2.2.1⟩) m₁ h_le_hyp_5870 h_card_hyp_108 T₀ hind hsz₁ deriv_sum_eq_of_coeff_lem h_sum_hyp_218 j₀ (J 0) h_lt_hyp_1466
  obtain ⟨B, h_step_hyp_30632, h_card_le_hyp_118, hB, h_ideal_hyp_52, h_step_hyp_14294⟩ := coeff_eq_of_val_lem hL h_step_hyp_55074 S g θ hS hθ C N p n o y lam w val_fld_4140 hy m₁ h_le_hyp_5870
    h_card_hyp_108 T₀ hind hsz₁ deriv_sum_eq_of_coeff_lem h_sum_hyp_218 j₀ J
  set g₂ := G^[20] m₁ with h_step_hyp_10514
  set g' := 2 * G g₂ with h_step_hyp_41276
  have hle : ∀ i j b, i ≤ j → G^[i] b ≤ G^[j] b := fun i j b hij => hmono i j b b hij le_rfl
  have h_le_hyp_9878 : G m₁ ≤ g₂ := hle 1 20 m₁ (by norm_num)
  have h_le_hyp_12004 : m₁ ≤ G m₁ := hle 0 1 m₁ (by norm_num)
  have h_lt_hyp_1934 : g₂ ≤ G g₂ := hle 0 1 g₂ (by norm_num)
  have h_le_hyp_706 : G g₂ ≤ g' := by omega
  have h_le_hyp_3950 : g' ≤ G g' := hle 0 1 g' (by norm_num)
  have val_fld_2938 : ∀ b, 1 ≤ G b := fun b => le_trans (Nat.one_le_pow _ _ (by omega)) (h_step_hyp_55074.2 b)
  have h_le_hyp_12588 : 2 ≤ g' := by have := val_fld_2938 g₂; omega
  obtain ⟨pp, q, hpq, h_eq_hyp_7448⟩ := h_step_hyp_10084 g₂ P (polynomialRingsDef_90 T₀) f (abelian_heights_prop_lem_648 h_le_hyp_9878 h_le_hyp_15198) h_lin_indep_hyp_66 fun i => hQf (J i)
  have h_card_le_hyp_62 : Fintype.card B ≤ g' := by
    rw [Fintype.card_coe]; exact h_card_le_hyp_118.trans (h_lt_hyp_1934.trans h_le_hyp_706)
  obtain ⟨h_step_hyp_29424, h_step_hyp_34034, h_step_hyp_39358⟩ := h_mem_hyp_2840 g' P (polynomialRingsDef_90 T₀) B (fun β => β.1)
    (abelian_heights_prop_lem_648 (h_le_hyp_9878.trans (h_lt_hyp_1934.trans h_le_hyp_706)) h_le_hyp_15198) h_sum_hyp_218 h_card_le_hyp_62
    (fun β i => artin_galois_prop_lem_1126 (by omega) ((hB β.1 β.2).1 i)) fun β => (hB β.1 β.2).2
  let E : ArtinGaloisNs758 := { K := P.K, τ := Fin T₀.card, y := P.x ∘ polynomialRingsDef_90 T₀, indep := h_le_hyp_15198.2.1 }
  set g₃ := G^[4] g' with h_step_hyp_47824
  set 𝒢 : Finset P.K := h_step_hyp_29424 ∪ h_step_hyp_30632 ∪ Finset.univ.image f ∪ {(f 0)⁻¹} with h_step_hyp_5680
  have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := h_lt_hyp_1466
  have h_lt_hyp_1852 : Field.FewOptimal g₃ E.y 𝒢 := by
    have h_le_hyp_10862 : G g' ≤ g₃ := hle 1 4 g' (by norm_num)
    refine ⟨?_, ?_⟩
    · have hc1 : 𝒢.card ≤ ((h_step_hyp_29424.card + h_step_hyp_30632.card) + (Finset.univ.image f).card) + 1 := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_singleton]
        refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _
      have hi : (Finset.univ.image f).card ≤ T₀.card + 1 := Finset.card_image_le.trans (by simp)
      have h_card_le_hyp_14 : T₀.card ≤ Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) :=
        Finset.card_le_univ T₀
      have ha : h_step_hyp_29424.card ≤ G^[1] g' := h_step_hyp_34034.1
      have hb : h_step_hyp_30632.card ≤ G^[1] g' := h_ideal_hyp_52.1.trans (h_lt_hyp_1934.trans (h_le_hyp_706.trans h_le_hyp_3950))
      have hc : (Finset.univ.image f).card ≤ G^[2] g' :=
        hi.trans ((by omega : T₀.card + 1 ≤ g₂).trans (h_lt_hyp_1934.trans (h_le_hyp_706.trans (h_le_hyp_3950.trans (hle 1 2 g' (by norm_num))))))
      have s1 := (h_step_hyp_16020 1 g' _ _ ha hb).1
      have s2 := (h_step_hyp_16020 2 g' _ _ s1 hc).1
      have h3 : 1 ≤ G^[3] g' := by
        have := val_fld_2938 (G^[2] g'); rwa [← Function.iterate_succ_apply' G] at this
      have witt_subspace_eq_lem_2272 := (h_step_hyp_16020 3 g' _ _ s2 h3).1
      exact hc1.trans witt_subspace_eq_lem_2272
    · intro t ht
      rw [h_step_hyp_5680] at ht
      rcases Finset.mem_union.1 ht with ht | ht
      · rcases Finset.mem_union.1 ht with ht | ht
        · rcases Finset.mem_union.1 ht with ht | ht
          · exact witt_subspace_prop_lem_302 h_le_hyp_10862 (h_step_hyp_34034.2 t ht)
          · exact witt_subspace_prop_lem_302 ((h_lt_hyp_1934.trans (h_le_hyp_706.trans h_le_hyp_3950)).trans h_le_hyp_10862) (h_ideal_hyp_52.2 t ht)
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
          exact witt_subspace_prop_lem_302 ((h_lt_hyp_1934.trans (h_le_hyp_706.trans h_le_hyp_3950)).trans h_le_hyp_10862) (h_step_hyp_352 (J s))
      · rw [Finset.mem_singleton.1 ht]
        have h := ((hL.1 E g₂ (f 0) (f 0) (h_step_hyp_352 (J 0)) (h_step_hyp_352 (J 0))).2.2.2.1)
        exact witt_subspace_prop_lem_302 ((h_le_hyp_706.trans h_le_hyp_3950).trans h_le_hyp_10862) h
  have sumDef_588 : E.ConvexMeasureNs1988 g₃ P.x := by
    have h_le_hyp_4762 : m₁ ≤ g₃ := (hle 0 1 m₁ (by norm_num)).trans (h_le_hyp_9878.trans (h_lt_hyp_1934.trans (h_le_hyp_706.trans
      (hle 0 4 g' (by norm_num)))))
    have val_fld_4290 : G m₁ ≤ g₃ := h_le_hyp_9878.trans (h_lt_hyp_1934.trans (h_le_hyp_706.trans (hle 0 4 g' (by norm_num))))
    refine ⟨?_, ?_, fun l => witt_subspace_prop_lem_302 val_fld_4290 (h_le_hyp_15198.2.2.1 l)⟩
    · show Fintype.card (Fin T₀.card) ≤ g₃
      rw [Fintype.card_fin]
      exact (Finset.card_le_univ T₀).trans ((by omega : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕
        (Fin N × Fin (S.r + 1)))) ≤ m₁).trans h_le_hyp_4762)
    · show Fintype.card (Fin (Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1)) ≤ g₃
      rw [Fintype.card_fin]
      exact (by omega : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1 ≤ m₁).trans h_le_hyp_4762
  obtain ⟨h₁, hb₁, h_step_hyp_56496, matrix_linear_exists_lem_288⟩ := h_step_hyp_48220 E g₃ (Fin (P.M + 1)) P.x 𝒢 sumDef_588 P.adjoin_x h_lt_hyp_1852
  obtain ⟨h_mvpoly_poly_eq_hyp_28, hQb, h_step_hyp_29542, h_step_hyp_49654⟩ := mvpoly_poly_card_ne_zero_lem_16 h_step_hyp_55074 (G g') (Fin T₀.card)
  set h' : MvPolynomial (Fin (P.M + 1)) ℤ :=
    h₁ * (if q = 0 then 1 else pp 0) * rename (τ := Fin (P.M + 1)) (polynomialRingsDef_90 T₀) h_mvpoly_poly_eq_hyp_28
    with h_step_hyp_24626
  refine ⟨bind₁ (mvpolyPolyDef_630 W) h', ?_, ?_, ?_⟩
  ·
    have it : ∀ i j, G^[i] (G^[j] m) = G^[i + j] m := fun i j => (Function.iterate_add_apply G i j m).symm
    have h_step_hyp_11236 : g₂ = G^[21] m := it 20 1
    have h_step_hyp_15088 : G g₂ = G^[22] m := by rw [h_step_hyp_11236, ← Function.iterate_succ_apply' G]
    have h_le_hyp_11822 : g' ≤ G^[23] m := by
      have h : G g₂ + G g₂ ≤ G^[23] m := (h_step_hyp_16020 22 m (G g₂) (G g₂) h_step_hyp_15088.le h_step_hyp_15088.le).1
      rw [h_step_hyp_41276]; omega
    have h_le_hyp_3856 : G g' ≤ G^[24] m := (h_step_hyp_16020 23 m g' g' h_le_hyp_11822 h_le_hyp_11822).2.2.2.2.2
    have h_le_hyp_9708 : g₃ ≤ G^[27] m := (hmono 4 4 _ _ le_rfl h_le_hyp_11822).trans (it 4 23).le
    have h_le_hyp_7876 : G g₃ ≤ G^[28] m := (h_step_hyp_16020 27 m g₃ g₃ h_le_hyp_9708 h_le_hyp_9708).2.2.2.2.2
    have abs_eq_lem_1044 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ G^[24] m :=
      hcard.trans (hle 0 24 m (by norm_num))
    have h_mem_hyp_1032 : G^[3] (G g' + Fintype.card (Fin T₀.card)) ≤ G^[28] m := by
      have hc : Fintype.card (Fin T₀.card) ≤ G^[24] m := by
        rw [Fintype.card_fin]; exact (Finset.card_le_univ T₀).trans abs_eq_lem_1044
      have := (h_step_hyp_16020 24 m _ _ h_le_hyp_3856 hc).1
      exact (hmono 3 3 _ _ le_rfl this).trans (it 3 25).le
    have hpp : G g₂ ≤ G^[28] m := h_step_hyp_15088.le.trans (hle 22 28 m (by norm_num))
    have hb1 : Bounded2 (G^[28] m) h₁ := (combinatorics_graph_eq_lem_6106 _ ℤ _ _ h₁ h₁).1 h_le_hyp_7876 hb₁
    have hb2 : Bounded2 (G^[28] m) (if q = 0 then 1 else pp 0) := by
      split_ifs
      · have h1 := (combinatorics_graph_eq_lem_6106 (Fin (P.M + 1)) ℤ (G^[28] m) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        simpa using h1
      · exact (combinatorics_graph_eq_lem_6106 _ ℤ _ _ (pp 0) (pp 0)).1 hpp (hpq 0).1
    have h_mem_hyp_4052 : Bounded2 (G^[28] m) (rename (τ := Fin (P.M + 1)) (polynomialRingsDef_90 T₀) h_mvpoly_poly_eq_hyp_28) :=
      (combinatorics_graph_eq_lem_6106 _ _ _ 0 h_mvpoly_poly_eq_hyp_28 h_mvpoly_poly_eq_hyp_28).2.2.2.2.2.2.2.2.2.1 ((combinatorics_graph_eq_lem_6106 _ ℤ _ _ h_mvpoly_poly_eq_hyp_28 h_mvpoly_poly_eq_hyp_28).1 h_mem_hyp_1032 hQb) _
    have mvpoly_poly_tot_deg_le_lem_206 : Bounded2 (G^[28] m + G^[28] m + G^[28] m) h' :=
      (combinatorics_graph_eq_lem_6106 _ ℤ _ _ _ _).2.2.2.2.2.2.1 ((combinatorics_graph_eq_lem_6106 _ ℤ _ _ _ _).2.2.2.2.2.2.1 hb1 hb2) h_mem_hyp_4052
    have hcp : ∀ b, Bounded2 1 (mvpolyPolyDef_630 W b) := by
      intro b
      induction b using Fin.cases with
      | zero =>
        have h1 := (combinatorics_graph_eq_lem_6106 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.2.1 1
          (by norm_num)
        simpa [mvpolyPolyDef_630] using h1
      | succ b =>
        simp only [mvpolyPolyDef_630, Fin.cons_succ]
        split_ifs
        · have h1 := (combinatorics_graph_eq_lem_6106 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.2.1 1
            (by norm_num)
          simpa using h1
        · exact (combinatorics_graph_eq_lem_6106 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.1 _
    have h_step_hyp_21046 := (combinatorics_graph_eq_lem_6106 _ _ _ 1 h' h').2.2.2.2.2.2.2.2.2.2.2.1 mvpoly_poly_tot_deg_le_lem_206 (mvpolyPolyDef_630 W) hcp
    refine (combinatorics_graph_eq_lem_6106 _ ℤ _ _ (bind₁ (mvpolyPolyDef_630 W) h') (bind₁ (mvpolyPolyDef_630 W) h')).1 ?_ h_step_hyp_21046
    have s1 := (h_step_hyp_16020 28 m _ _ le_rfl le_rfl).1
    have s2 := (h_step_hyp_16020 29 m _ _ s1 (hle 28 29 m (by norm_num))).1
    have witt_subspace_eq_lem_2272 := (h_step_hyp_16020 30 m _ _ s2 s2).1
    rw [mul_one]
    exact witt_subspace_eq_lem_2272.trans (hle 31 90 m (by norm_num))
  ·
    have hxW : aeval P.x h' ≠ 0 := by
      simp only [h_step_hyp_24626, map_mul]
      refine mul_ne_zero (mul_ne_zero h_step_hyp_56496 ?_) ?_
      · split_ifs with hq
        · simp
        · rw [← (hpq 0).2]; exact mul_ne_zero hq core_arithmetic_eq_zero_lem_46
      · exact fun h0 => h_step_hyp_49654 (P.x ∘ polynomialRingsDef_90 T₀) h_le_hyp_15198.2.1 ((aeval_rename _ _ _).symm.trans h0)
    exact fun h0 => hxW (Subtype.ext ((artin_galois_eq_of_mvpoly_poly_lem_264 W h').symm.trans h0))
  · intro F _ _ x hx hxh T hTi
    set x' : Fin (P.M + 1) → F := MatrixLinearNs2548 W x with h_step_hyp_40498
    have hspec : Specialises P.x x' := fun Q hQ => by
      have h1 : aeval W (bind₁ (mvpolyPolyDef_630 W) Q) = 0 :=
        (artin_galois_eq_of_mvpoly_poly_lem_264 W Q).trans (by rw [show (aeval (combinatorics_graph_eq_of_finrank_lem W) Q : gen W) = 0 from hQ]; rfl)
      exact (artin_galois_eq_of_mvpoly_poly_lem_296 W x Q).symm.trans (hx _ h1)
    replace hxh : aeval x' h' ≠ 0 := fun h0 => hxh ((artin_galois_eq_of_mvpoly_poly_lem_296 W x h').trans h0)
    simp only [h_step_hyp_24626, map_mul] at hxh
    have h_step_hyp_26740 : aeval x' h₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxh)
    have h_log_height_hyp : aeval x' (if q = 0 then 1 else pp 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxh)
    have h_log_height_eq_hyp_6 : aeval x' (rename (τ := Fin (P.M + 1)) (polynomialRingsDef_90 T₀) h_mvpoly_poly_eq_hyp_28) ≠ 0 := right_ne_zero_of_mul hxh
    obtain ⟨z, h_step_hyp_56860, hzx⟩ := matrix_linear_exists_lem_288 F x' hspec h_step_hyp_26740
    have h_mem_hyp_1534 : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
    have h_ideal_hyp_2 : (fun i => z.val (P.x i)) = x' := funext fun l => (hzx l).2
    have h_not_hyp_4 : ¬ Exceptional (G g') (x' ∘ polynomialRingsDef_90 T₀) :=
      h_step_hyp_29542 (x' ∘ polynomialRingsDef_90 T₀) fun h0 => h_log_height_eq_hyp_6 ((aeval_rename _ _ _).trans h0)
    have h_step_hyp_41356 : ∀ e ≤ G g', ¬ Exceptional e (x' ∘ polynomialRingsDef_90 T₀) := fun e he ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_eq_hyp_7448⟩ =>
      h_not_hyp_4 ⟨H, h_ne_zero_hyp_280, (combinatorics_graph_eq_lem_6106 _ ℤ _ _ H H).1 he h_step_hyp_60686, h_eq_hyp_7448⟩
    have h_eq_hyp_6356 : (fun i => z.val (P.x (polynomialRingsDef_90 T₀ i))) = x' ∘ polynomialRingsDef_90 T₀ := funext fun i => (hzx _).2
    have h_not_hyp_162 : ¬ Exceptional (G g') (fun i => z.val (P.x (polynomialRingsDef_90 T₀ i))) := by
      have e : (fun i => z.val (P.x (polynomialRingsDef_90 T₀ i))) = x' ∘ polynomialRingsDef_90 T₀ := funext fun i => (hzx _).2
      rw [e]; exact h_not_hyp_4
    have h_eq_hyp_2510 := (h_step_hyp_39358 F z fun t ht => h_step_hyp_56860 t (by
      rw [h_step_hyp_5680]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))).resolve_left h_not_hyp_162
    have h_eq_hyp_8142 := (h_eq_hyp_7448 F x' hspec).resolve_left (h_step_hyp_41356 _ (hmono 1 1 _ _ le_rfl (h_lt_hyp_1934.trans h_le_hyp_706)))
    have hfA : ∀ s, f s ∈ z.A := fun s => h_step_hyp_56860 _ (by
      rw [h_step_hyp_5680]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ s))))
    have h_mem_hyp_1444 : f 0 ∈ z.A := hfA 0
    have h_mem_hyp_762 : (f 0)⁻¹ ∈ z.A := h_step_hyp_56860 _ (by rw [h_step_hyp_5680]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have h_step_hyp_22326 : z.val (f 0) ≠ 0 := (WittSubspaceNs494.abs_ne_zero_lem z h_mem_hyp_1444 h_mem_hyp_762 core_arithmetic_eq_zero_lem_46).1
    have hint : ∀ v ∉ T, ∃ j, IsFinPlacePropPred2 S.ω.Λ v fun l => z.val (core_arithmetic_nonempty_lem S θ lam y j l) := by
      intro v core_arithmetic_eq_lem_15176
      obtain ⟨j, hj⟩ := hTi v core_arithmetic_eq_lem_15176
      refine ⟨j, ?_⟩
      convert hj using 2 with l
      by_cases h_prod_ne_zero_hyp_6 : W (some (.inr (j, l))) = 0
      · have hp0 : core_arithmetic_nonempty_lem S θ lam y j l = 0 := Subtype.ext h_prod_ne_zero_hyp_6
        have hx0 := hx (X (some (.inr (j, l)))) (by simpa [aeval_X] using h_prod_ne_zero_hyp_6)
        rw [aeval_X] at hx0
        rw [hp0, hx0]
        exact witt_subspace_eq_zero_lem_200 z
      · set b := (Fintype.equivFin (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) (some (.inr (j, l)))).succ
        have hpx : core_arithmetic_nonempty_lem S θ lam y j l = combinatorics_graph_eq_of_finrank_lem W b := Subtype.ext (by simp [b, combinatorics_graph_eq_of_finrank_lem, cardDef_42, artinGaloisDef_62, h_prod_ne_zero_hyp_6]; rfl)
        have core_arithmetic_eq_lem_15176 : z.val (core_arithmetic_nonempty_lem S θ lam y j l) = x' b := by rw [hpx]; exact (hzx b).2
        rw [core_arithmetic_eq_lem_15176]
        simp [h_step_hyp_40498, b, MatrixLinearNs2548, h_prod_ne_zero_hyp_6]
    obtain ⟨a, b, h_eq_hyp_2402⟩ := h_step_hyp_14294 F z (fun t ht => h_step_hyp_56860 t (by
      rw [h_step_hyp_5680]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))) h_mem_hyp_1534 ⟨0, h_step_hyp_22326⟩ T hint
    have h_log_height_le_hyp_2 : logHeight x' ≤ G g₂ * (finrank ℚ F + logHeight fun s : Fin (T₀.card + 1) => aeval x' (pp s)) := h_eq_hyp_8142
    have h_step_hyp_7254 : logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) ≤ logHeight fun s => z.val (f s) := by
      by_cases hq : q = 0
      · have h0 : (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) = 0 := funext fun s =>
          hspec _ (by rw [← (hpq s).2, hq, zero_mul])
        rw [h0, logHeight_zero]
        exact logHeight_nonneg _
      · have hp0 : aeval x' (pp 0) ≠ 0 := by simpa [hq] using h_log_height_hyp
        have hrel : ∀ s, aeval x' (pp s) * z.val (f 0) = aeval x' (pp 0) * z.val (f s) := by
          intro s
          have hK : aeval P.x (pp s) * f 0 = aeval P.x (pp 0) * f s := by
            have e1 : q * f s = aeval P.x (pp s) := (hpq s).2
            have e2 : q * f 0 = aeval P.x (pp 0) := (hpq 0).2
            rw [← e1, ← e2, mul_right_comm]
          have h1 := artin_galois_mem_of_mvpoly_poly_lem_66 z P.x h_mem_hyp_1534 (pp s)
          have h2 := artin_galois_mem_of_mvpoly_poly_lem_66 z P.x h_mem_hyp_1534 (pp 0)
          rw [h_ideal_hyp_2] at h1 h2
          have h3 := congrArg z.val hK
          rw [z.artin_galois_mem_lem_24 h1.1 h_mem_hyp_1444, z.artin_galois_mem_lem_24 h2.1 (hfA s), h1.2, h2.2] at h3
          exact h3
        have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) =
            (aeval x' (pp 0) / z.val (f 0)) • fun s => z.val (f s) := by
          funext s
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination hrel s
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, logHeight_smul_eq_logHeight _ (div_ne_zero hp0 h_step_hyp_22326)]
    have h_step_hyp_13120 : infPlaceFinPlaceDef_4 (fun β : B => z.val ((polynomial_rings_eq_lem_1972 W deriv_sum_eq_of_coeff_lem).matrixDetDef_90 (β : Fin T₀.card → gen W)))
        (fun β i => z.val ((β : Fin T₀.card → gen W) i)) a b ≤
        1 / ((g' : ℝ) + 1) * logHeight x' + G (g' + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
      have := h_eq_hyp_2510 a b
      rw [h_ideal_hyp_2] at this
      exact_mod_cast this
    set Hx := logHeight x'
    set IsDiffOnDiffNormMemPred := logHeight fun s => z.val (f s)
    set MatrixLinearNs718 := infPlaceFinPlaceDef_4 (fun β : B => z.val ((polynomial_rings_eq_lem_1972 W deriv_sum_eq_of_coeff_lem).matrixDetDef_90 (β : Fin T₀.card → gen W)))
        (fun β i => z.val ((β : Fin T₀.card → gen W) i)) a b
    set ST := ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
    set D := 1 + Real.log |(discr F : ℝ)|
    set A : ℝ := ((G g₂ : ℕ) : ℝ) with h_step_hyp_60346
    set c1 : ℝ := ((G^[20] (m₁ + finrank ℚ F) : ℕ) : ℝ) with h_step_hyp_27038
    set c2 : ℝ := ((G (g' + finrank ℚ F) : ℕ) : ℝ) with h_step_hyp_32708
    set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_step_hyp_16406
    have h_le_hyp_3660 : Hx ≤ A * (d + logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s))) := h_log_height_le_hyp_2
    have h_log_height_hyp_68 : logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) ≤ IsDiffOnDiffNormMemPred := h_step_hyp_7254
    have h_le_hyp_10966 : IsDiffOnDiffNormMemPred ≤ MatrixLinearNs718 + ST + c1 := h_eq_hyp_2402
    have h_le_hyp_9310 : MatrixLinearNs718 ≤ 1 / ((g' : ℝ) + 1) * Hx + c2 * D := h_step_hyp_13120
    have h_ne_zero_hyp_1368 : 0 ≤ A := Nat.cast_nonneg _
    have h_le_hyp_11078 : 0 ≤ Hx := logHeight_nonneg _
    have h_le_hyp_1740 : 0 ≤ ST := Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
    have hD1 : 1 ≤ D := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
    have core_arithmetic_exists_lem_828 : 0 ≤ d := Nat.cast_nonneg _
    have h_le_hyp_7092 : 0 ≤ c1 := Nat.cast_nonneg _
    have h_step_hyp_37598 : 0 ≤ c2 := Nat.cast_nonneg _
    have h_mem_hyp_3992 : (g' : ℝ) = 2 * A := by simp [h_step_hyp_41276, A]
    have hAε : A * (1 / ((g' : ℝ) + 1)) ≤ 1 / 2 := by
      rw [h_mem_hyp_3992, mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have h1 : Hx ≤ A * (d + (1 / ((g' : ℝ) + 1) * Hx + c2 * D + ST + c1)) :=
      h_le_hyp_3660.trans (mul_le_mul_of_nonneg_left (by linarith [h_log_height_hyp_68, h_le_hyp_10966, h_le_hyp_9310]) h_ne_zero_hyp_1368)
    have h2 : A * (1 / ((g' : ℝ) + 1) * Hx) ≤ 1 / 2 * Hx := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAε h_le_hyp_11078
    have h_step_hyp_45232 : Hx ≤ 2 * A * (d + c2 * D + ST + c1) := by
      have : A * (d + (1 / ((g' : ℝ) + 1) * Hx + c2 * D + ST + c1)) =
        A * (1 / ((g' : ℝ) + 1) * Hx) + A * (d + c2 * D + ST + c1) := by ring
      nlinarith
    have h_step_hyp_46074 : ∀ i, logHeight₁ (x i) ≤ Hx := by
      intro i
      by_cases h_prod_ne_zero_hyp_6 : W i = 0
      · have hx0 := hx (X i) (by simpa [aeval_X] using h_prod_ne_zero_hyp_6)
        rw [aeval_X] at hx0
        rw [hx0, logHeight₁_zero]
        exact h_le_hyp_11078
      · have h := PolynomialRingsNs496.log_height_le_lem_38 (fun b => if W ((Fintype.equivFin _).symm b) = 0 then 1
          else x ((Fintype.equivFin _).symm b)) (Fintype.equivFin _ i)
        simp only [Equiv.symm_apply_apply, h_prod_ne_zero_hyp_6, if_false] at h
        exact h
    set K := Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) with h_step_hyp_26958
    have hsum : ∑ i, logHeight₁ (x i) ≤ K * Hx := by
      calc ∑ i, logHeight₁ (x i) ≤ ∑ _i : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))), Hx :=
            Finset.sum_le_sum fun i _ => h_step_hyp_46074 i
        _ = K * Hx := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have h_step_hyp_15088 : G g₂ = G^[22] m := by
      have e1 : g₂ = G^[21] m := (Function.iterate_add_apply G 20 1 m).symm
      rw [e1, ← Function.iterate_succ_apply' G]
    have h_le_hyp_1760 : 2 * G g₂ ≤ G^[23] m := by
      have h : G g₂ + G g₂ ≤ G^[23] m := (h_step_hyp_16020 22 m _ _ h_step_hyp_15088.le h_step_hyp_15088.le).1
      omega
    have h_le_hyp_10896 : K ≤ G^[23] m := hcard.trans (hle 0 23 m (by norm_num))
    have h_step_hyp_37958 : K * (2 * G g₂) ≤ G^[24] m := (h_step_hyp_16020 23 m _ _ h_le_hyp_10896 h_le_hyp_1760).2.1
    have fin_place_ideal_val_le_lem_4 : K * (2 * G g₂) ≤ G^[90] m := h_step_hyp_37958.trans (hle 24 90 m (by norm_num))
    have h_step_hyp_35938 : K * (2 * G g₂) * (finrank ℚ F + G (g' + finrank ℚ F) + G^[20] (m₁ + finrank ℚ F)) ≤
        G^[90] (m + finrank ℚ F) := by
      set matrix_det_ne_zero_of_lin_indep_lem_4 := m + finrank ℚ F with h_ne_zero_hyp_1932
      have hmb : m ≤ matrix_det_ne_zero_of_lin_indep_lem_4 := by rw [h_ne_zero_hyp_1932]; exact Nat.le_add_right _ _
      have h_finrank_le_hyp_66 : finrank ℚ F ≤ matrix_det_ne_zero_of_lin_indep_lem_4 := by rw [h_ne_zero_hyp_1932]; exact Nat.le_add_left _ _
      have PolynomialRingsNs244 : K * (2 * G g₂) ≤ G^[24] matrix_det_ne_zero_of_lin_indep_lem_4 := h_step_hyp_37958.trans (hmono 24 24 m matrix_det_ne_zero_of_lin_indep_lem_4 le_rfl hmb)
      have h_le_hyp_13158 : g' ≤ G^[23] matrix_det_ne_zero_of_lin_indep_lem_4 := (by rw [h_step_hyp_41276]; exact h_le_hyp_1760 : g' ≤ G^[23] m).trans (hmono 23 23 m matrix_det_ne_zero_of_lin_indep_lem_4 le_rfl hmb)
      have hdb : ∀ i, finrank ℚ F ≤ G^[i] matrix_det_ne_zero_of_lin_indep_lem_4 := fun i => hmono 0 i _ _ (Nat.zero_le _) h_finrank_le_hyp_66
      have s := (h_step_hyp_16020 23 matrix_det_ne_zero_of_lin_indep_lem_4 _ _ h_le_hyp_13158 (hdb 23)).1
      have h_step_hyp_21030 : G (g' + finrank ℚ F) ≤ G^[25] matrix_det_ne_zero_of_lin_indep_lem_4 := (h_step_hyp_16020 24 matrix_det_ne_zero_of_lin_indep_lem_4 _ _ s s).2.2.2.2.2
      have h_le_hyp_6606 : m₁ ≤ G^[1] matrix_det_ne_zero_of_lin_indep_lem_4 := hmono 1 1 m matrix_det_ne_zero_of_lin_indep_lem_4 le_rfl hmb
      have s' := (h_step_hyp_16020 1 matrix_det_ne_zero_of_lin_indep_lem_4 _ _ h_le_hyp_6606 (hdb 1)).1
      have h_step_hyp_44544 : G^[20] (m₁ + finrank ℚ F) ≤ G^[22] matrix_det_ne_zero_of_lin_indep_lem_4 :=
        (hmono 20 20 _ _ le_rfl s').trans (Function.iterate_add_apply G 20 2 matrix_det_ne_zero_of_lin_indep_lem_4).symm.le
      have t1 := (h_step_hyp_16020 25 matrix_det_ne_zero_of_lin_indep_lem_4 _ _ (hdb 25) h_step_hyp_21030).1
      have t2 := (h_step_hyp_16020 26 matrix_det_ne_zero_of_lin_indep_lem_4 _ _ t1 (h_step_hyp_44544.trans (hle 22 26 matrix_det_ne_zero_of_lin_indep_lem_4 (by norm_num)))).1
      have matrix_linear_le_lem_2088 := (h_step_hyp_16020 27 matrix_det_ne_zero_of_lin_indep_lem_4 _ _ (PolynomialRingsNs244.trans (hle 24 27 matrix_det_ne_zero_of_lin_indep_lem_4 (by norm_num))) t2).2.1
      exact matrix_linear_le_lem_2088.trans (hle 28 90 matrix_det_ne_zero_of_lin_indep_lem_4 (by norm_num))
    have r1 : (K : ℝ) * (2 * A) ≤ G^[90] m := by rw [h_step_hyp_60346]; exact_mod_cast fin_place_ideal_val_le_lem_4
    have r2 : (K : ℝ) * (2 * A) * (d + c2 + c1) ≤ G^[90] (m + finrank ℚ F) := by
      rw [h_step_hyp_60346, h_step_hyp_27038, h_step_hyp_32708, h_step_hyp_16406]; exact_mod_cast h_step_hyp_35938
    have hK0 : (0 : ℝ) ≤ K * (2 * A) := by positivity
    calc ∑ i, logHeight₁ (x i) ≤ K * Hx := hsum
      _ ≤ K * (2 * A * (d + c2 * D + ST + c1)) := mul_le_mul_of_nonneg_left h_step_hyp_45232 (Nat.cast_nonneg _)
      _ = (K * (2 * A)) * ST + (K * (2 * A)) * (d + c2 * D + c1) := by ring
      _ ≤ G^[90] m * ST + G^[90] (m + finrank ℚ F) * D := by
        have e1 : (K * (2 * A)) * ST ≤ G^[90] m * ST := mul_le_mul_of_nonneg_right r1 h_le_hyp_1740
        have e2 : d + c2 * D + c1 ≤ (d + c2 + c1) * D := by
          have hnn : 0 ≤ (d + c1) * (D - 1) := mul_nonneg (add_nonneg core_arithmetic_exists_lem_828 h_le_hyp_7092) (sub_nonneg.2 hD1)
          have coreArithmeticDef_2274 : d + c2 * D + c1 = (d + c2 + c1) * D - (d + c1) * (D - 1) := by ring
          rw [coreArithmeticDef_2274]; linarith
        have matrix_linear_eq_lem_9940 : (K * (2 * A)) * (d + c2 * D + c1) ≤ (K * (2 * A)) * ((d + c2 + c1) * D) :=
          mul_le_mul_of_nonneg_left e2 hK0
        have matrix_linear_eq_lem_662 : (K * (2 * A)) * ((d + c2 + c1) * D) ≤ G^[90] (m + finrank ℚ F) * D := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right r2 (by linarith)
        linarith

end Corollaries.LogCotangent.ArtinGaloisNs2802
