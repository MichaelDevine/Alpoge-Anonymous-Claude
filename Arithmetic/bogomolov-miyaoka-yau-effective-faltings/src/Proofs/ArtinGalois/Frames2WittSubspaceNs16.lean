module
public import Proofs.PolynomialRings.WittSubspaceNs644CoreArithmeticExists
public import Proofs.PolynomialRings.ArtinGaloisNs2802Value2
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq
public import Proofs.ArtinGalois.ArtinGaloisNs1152WittSubspaceLe
public import Proofs.CombinatoricsGraph.PolynomialRingsNs496CombinatoricsGraphProd

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs644.Frames2
open NumberField Height Module MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm ArtinGaloisNs2802

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {Y : Type} [Fintype Y] {n : ℕ}

abbrev WittSubspaceNs16 (γ : Type) (r : ℕ) (Y : Type) (n : ℕ) : Type := (γ ⊕ Fin (r + 1)) ⊕ (Y × Fin n)

def mvpolyPolyCoeffDef (c : γ → k) (ξ : Fin (r + 1) → K) (y : Y → Fin n → K) : WittSubspaceNs16 γ r Y n → K :=
  Sum.elim (Sum.elim (fun j => algebraMap k K (c j)) ξ) fun p => y p.1 p.2

def ncard_supp_eq_zero_of_lin_indep_lem (U : Finset γ) (T : Finset (Fin (r + 1))) (Y : Type) (n : ℕ) : Finset (WittSubspaceNs16 γ r Y n) :=
  (U.disjSum T).map ⟨Sum.inl, Sum.inl_injective⟩

def linIndepCardDef (U : Finset γ) (T : Finset (Fin (r + 1))) (Y : Type) (n : ℕ) : U ⊕ T ≃ ncard_supp_eq_zero_of_lin_indep_lem U T Y n :=
  Equiv.ofBijective (fun a => ⟨.inl (Sum.map Subtype.val Subtype.val a), by cases a <;> simp [ncard_supp_eq_zero_of_lin_indep_lem]⟩) (by
    constructor
    · intro a b h
      have h' := congrArg Subtype.val h
      cases a <;> cases b <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h' <;>
        first | exact absurd h' id | (congr 1; exact Subtype.ext h')
    · rintro ⟨x, hx⟩
      simp only [ncard_supp_eq_zero_of_lin_indep_lem, Finset.mem_map, Finset.mem_disjSum, Function.Embedding.coeFn_mk] at hx
      obtain ⟨x, (⟨j, hj, rfl⟩ | ⟨t, ht, rfl⟩), rfl⟩ := hx
      · exact ⟨.inl ⟨j, hj⟩, rfl⟩
      · exact ⟨.inr ⟨t, ht⟩, rfl⟩)

variable {c : γ → k} {ξ : Fin (r + 1) → K} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem artin_galois_eq_lem_10608 (y : Y → Fin n → K) (a : U ⊕ T) :
    mvpolyPolyCoeffDef c ξ y (linIndepCardDef U T Y n a) = polynomialRingsDef_1208 c U ξ T a := by
  cases a <;> rfl

theorem artin_galois_eq_lem_3718 (y : Y → Fin n → K) :
    (fun t : ncard_supp_eq_zero_of_lin_indep_lem U T Y n => mvpolyPolyCoeffDef c ξ y t) = polynomialRingsDef_1208 c U ξ T ∘ (linIndepCardDef U T Y n).symm := by
  funext t
  obtain ⟨a, rfl⟩ := (linIndepCardDef U T Y n).surjective t
  simp [artin_galois_eq_lem_10608]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {g : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using h.2

theorem matrix_linear_iff_lem_602 {g : ℕ} {τ τ' R : Type} [CommRing R] {v : τ → R} (e : τ' ≃ τ) {x : R}
    (h : AlgOfSize g v x) : AlgOfSize g (v ∘ e) x := by
  obtain ⟨H, h0, hb, he⟩ := h
  have hf : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h => h0 (rename_injective _ hf (by simpa using h)),
    polynomial_rings_prop_of_mvpoly_poly_lem_1020 hf hb, ?_⟩
  have hc : (fun o : Option τ' => o.elim x (v ∘ e)) ∘ Option.map e.symm = fun o => o.elim x v := by
    funext o
    cases o <;> simp
  rw [aeval_rename, hc, he]

theorem artin_galois_prop_lem_2194 {τ : Type} {v : τ → K} (core_arithmetic_eq_lem_15176 : AlgebraicIndependent ℚ v) {e : ℕ} {x : K}
    (hx : AlgOfSize e v x) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x := by
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_274, hp0, hpx⟩ := PolynomialRingsNs10.ArtinGaloisNs1152.artin_galois_prop_lem_1890 core_arithmetic_eq_lem_15176 hx
  let f : Algebra.adjoin ℚ (Set.range v) →+* IntermediateField.adjoin ℚ (Set.range v) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range v))).toRingHom
  have hf : Function.Injective f := Subalgebra.inclusion_injective _
  refine ⟨matrix_linear_eq_of_mvpoly_poly_lem_274.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  convert hpx using 2
  exact RingHom.ext fun _ => rfl

private theorem sum_mem_lem_590 {β : Type} (d : β → Derivation ℚ K K) (s : Finset β) (a : β → K) (x : K) :
    (∑ b ∈ s, a b • d b) x = ∑ b ∈ s, a b * d b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem tensor_liouville_eq_zero_lem_2 {F : Type} [Field F] (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  rw [CoreArithmeticNs62.val, dif_pos z.A.one_mem]
  exact map_one z.φ

variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ} {o : Fin (r + 1)}

theorem core_arithmetic_le_lem_1182 {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) {Φ : ω.SchemesCurvesNs168 o ξ}
    (hT : Φ.n = T.card) (hind : AlgebraicIndependent ℚ (polynomialRingsDef_1208 c U ξ T)) (y : Y → Fin Φ.n → K)
    (hy0 : ∀ f m, y f m ≠ 0) {m : ℕ}
    (hm : Fintype.card (WittSubspaceNs16 γ r Y Φ.n) + 2 ≤ m)
    (log_height_finrank_log_le_lem_8 : ∀ i, AlgOfSize m (polynomialRingsDef_1208 c U ξ T) (mvpolyPolyCoeffDef c ξ y i)) :
    ∃ (P : AbcStatement.Pair) (IsPrimeLePred116 : Fin P.n → Fin (P.M + 1)) (emb : P.K →+* K) (e : Fin P.n ≃ U ⊕ T)
      (u : Y → Fin P.n → P.K) (σ : T ≃ Fin Φ.n),
      Function.Injective emb ∧ IsWittSubspaceLePred70 (G m) P IsPrimeLePred116 ∧ CoreArithmeticNs3310.IsWittSubspaceEqPred632 P IsPrimeLePred116 ∧
      (∀ i, emb (P.x (IsPrimeLePred116 i)) = polynomialRingsDef_1208 c U ξ T (e i)) ∧
      (∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K F),
        logHeight (fun b => z.val (emb (P.x b))) ≤ ∑ i, logHeight₁ (z.val (mvpolyPolyCoeffDef c ξ y i))) ∧
      (∀ f s, QuotOfSize 1 P.x (u f s)) ∧
      (∀ f s, (∃ j : U, emb (u f s) = algebraMap k K (c j)) ∨ ∃ m, emb (u f s) = y f m) ∧
      ∀ f, matrixDetDef_46 Φ (y f) = (Matrix.of fun i' i => Φ.D i (ξ (σ.symm i'))).det *
        (∏ j : U, algebraMap k K (c j)) * emb (P.matrixDetDef_90 (u f)) := by
  classical
  haveI := WittSubspaceNs988.lin_indep_sum_exists_lem_12 (k := k) (K := K)
  have hrange : Set.range (fun t : ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n => mvpolyPolyCoeffDef c ξ y t) = Set.range (polynomialRingsDef_1208 c U ξ T) := by
    rw [artin_galois_eq_lem_3718, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have h_step_hyp_45668 : AlgebraicIndependent ℚ fun t : ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n => mvpolyPolyCoeffDef c ξ y t := by
    rw [artin_galois_eq_lem_3718]
    exact hind.comp _ (linIndepCardDef U T Y Φ.n).symm.injective
  have h_step_hyp_44398 : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (polynomialRingsDef_1208 c U ξ T))) (mvpolyPolyCoeffDef c ξ y i) :=
    fun i => artin_galois_prop_lem_2194 hind (log_height_finrank_log_le_lem_8 i)
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n => mvpolyPolyCoeffDef c ξ y t))
      (mvpolyPolyCoeffDef c ξ y i) := by
    rw [hrange]
    exact h_step_hyp_44398
  obtain ⟨deriv_sum_eq_of_coeff_lem, h_sum_hyp_218⟩ := polynomial_rings_eq_lem_2502 (mvpolyPolyCoeffDef c ξ y) (ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n) h_step_hyp_45668 halg
  have h_step_hyp_33288 : ∀ i, AlgOfSize m (fun t : ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n => mvpolyPolyCoeffDef c ξ y t) (mvpolyPolyCoeffDef c ξ y i) := fun i => by
    rw [artin_galois_eq_lem_3718]
    exact matrix_linear_iff_lem_602 (linIndepCardDef U T Y Φ.n).symm (log_height_finrank_log_le_lem_8 i)
  have h_le_hyp_15198 := polynomial_rings_prop_of_card_lem_20 hL hG (mvpolyPolyCoeffDef c ξ y) (ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n) deriv_sum_eq_of_coeff_lem m hm h_step_hyp_45668 h_step_hyp_33288
  have h_step_hyp_46074 : ∀ i, mvpolyPolyCoeffDef c ξ y i ≠ 0 →
      ((combinatorics_graph_eq_of_finrank_lem (mvpolyPolyCoeffDef c ξ y) ((Fintype.equivFin (WittSubspaceNs16 γ r Y Φ.n) i).succ) : _) : K) = mvpolyPolyCoeffDef c ξ y i := by
    intro i hi
    simp [combinatorics_graph_eq_of_finrank_lem, cardDef_42, artinGaloisDef_62, hi]
  have h_supp_mem_hyp_54 : ∀ s, mvpolyPolyCoeffDef c ξ y ((ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n).equivFin.symm s) =
      polynomialRingsDef_1208 c U ξ T ((linIndepCardDef U T Y Φ.n).symm ((ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n).equivFin.symm s)) :=
    fun s => congrFun (artin_galois_eq_lem_3718 y) _
  have h_val_hyp_4 : ∀ s, mvpolyPolyCoeffDef c ξ y ((ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n).equivFin.symm s) ≠ 0 := fun s => by
    rw [h_supp_mem_hyp_54]; exact hind.ne_zero _
  have schemes_curves_eq_lem_3492 : ∀ s, ∃ D : Derivation ℚ K K, ∀ x : gen (mvpolyPolyCoeffDef c ξ y),
      D (algebraMap (gen (mvpolyPolyCoeffDef c ξ y)) K x) = algebraMap (gen (mvpolyPolyCoeffDef c ξ y)) K (deriv_sum_eq_of_coeff_lem s x) :=
    fun s => MatrixLinearNs1930.matrix_linear_eq_lem_13060 (deriv_sum_eq_of_coeff_lem s)
  choose PolynomialRingsNs280 h_step_hyp_24056 using schemes_curves_eq_lem_3492
  have h_step_hyp_38932 : ∀ s' s, PolynomialRingsNs280 s (mvpolyPolyCoeffDef c ξ y ((ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n).equivFin.symm s')) = if s' = s then 1 else 0 := by
    intro s' s
    have h := congrArg (algebraMap (gen (mvpolyPolyCoeffDef c ξ y)) K) (h_sum_hyp_218 s' s)
    have hx : algebraMap (gen (mvpolyPolyCoeffDef c ξ y)) K ((polynomial_rings_eq_lem_1972 (mvpolyPolyCoeffDef c ξ y) deriv_sum_eq_of_coeff_lem).x (polynomialRingsDef_90 (ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n) s')) =
        mvpolyPolyCoeffDef c ξ y ((ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n).equivFin.symm s') := h_step_hyp_46074 _ (h_val_hyp_4 s')
    have h2 := (h_step_hyp_24056 s ((polynomial_rings_eq_lem_1972 (mvpolyPolyCoeffDef c ξ y) deriv_sum_eq_of_coeff_lem).x (polynomialRingsDef_90 (ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n) s'))).trans h
    rw [hx] at h2
    rw [h2]
    by_cases hs : s' = s
    · rw [if_pos hs]
      exact (congrArg (algebraMap (gen (mvpolyPolyCoeffDef c ξ y)) K) (if_pos hs)).trans (map_one _)
    · rw [if_neg hs]
      exact (congrArg (algebraMap (gen (mvpolyPolyCoeffDef c ξ y)) K) (if_neg hs)).trans (map_zero _)
  set e : Fin (ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n).card ≃ U ⊕ T := (ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n).equivFin.symm.trans (linIndepCardDef U T Y Φ.n).symm
    with he
  have h_step_hyp_50940 : ∀ s, mvpolyPolyCoeffDef c ξ y ((ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n).equivFin.symm s) = polynomialRingsDef_1208 c U ξ T (e s) := h_supp_mem_hyp_54
  have h_step_hyp_54676 : ∀ a b, PolynomialRingsNs280 (e.symm b) (polynomialRingsDef_1208 c U ξ T a) = if a = b then 1 else 0 := by
    intro a b
    have h := h_step_hyp_38932 (e.symm a) (e.symm b)
    rw [h_step_hyp_50940, Equiv.apply_symm_apply] at h
    rw [h]
    exact if_congr e.symm.injective.eq_iff rfl rfl
  have hchain : ∀ i (x : K), IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (polynomialRingsDef_1208 c U ξ T))) x →
      Φ.D i x = ∑ t : T, Φ.D i (ξ t) * PolynomialRingsNs280 (e.symm (.inr t)) x := by
    intro i x hx
    let complexAnalyticDef_62 : Derivation ℚ K K := (Φ.D i).restrictScalars ℚ - ∑ a : U ⊕ T, Φ.D i (polynomialRingsDef_1208 c U ξ T a) • PolynomialRingsNs280 (e.symm a)
    have h_le_hyp_4568 : complexAnalyticDef_62 x = 0 := by
      refine MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 (E := ℚ) (C := K) (K := K) complexAnalyticDef_62 ?_ hx
      rintro _ ⟨a, rfl⟩
      simp only [complexAnalyticDef_62, Derivation.sub_apply, sum_mem_lem_590, h_step_hyp_54676, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Derivation.coe_restrictScalars, sub_self]
    have h : Φ.D i x - ∑ a, Φ.D i (polynomialRingsDef_1208 c U ξ T a) * PolynomialRingsNs280 (e.symm a) x = 0 := by
      rw [← sum_mem_lem_590]
      exact h_le_hyp_4568
    rw [sub_eq_zero.1 h, Fintype.sum_sum_type]
    simp [polynomialRingsDef_1208]
  obtain ⟨σ₀⟩ : Nonempty (T ≃ Fin Φ.n) := ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])⟩
  obtain ⟨u, h_step_hyp_27284⟩ : ∃ u : Y → Fin (ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n).card → gen (mvpolyPolyCoeffDef c ξ y), u = fun f s =>
      combinatorics_graph_eq_of_finrank_lem (mvpolyPolyCoeffDef c ξ y) ((Fintype.equivFin (WittSubspaceNs16 γ r Y Φ.n)
        (Sum.elim (fun j : U => Sum.inl (Sum.inl j.1)) (fun t : T => Sum.inr (f, σ₀ t)) (e s))).succ) := ⟨_, rfl⟩
  have hc0 : ∀ j : U, algebraMap k K (c j) ≠ 0 := fun j => hind.ne_zero (.inl j)
  have hu : ∀ f s, algebraMap (gen (mvpolyPolyCoeffDef c ξ y)) K (u f s) =
      Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) (e s) := by
    intro f s
    obtain ⟨a, ha⟩ : ∃ a, e s = a := ⟨_, rfl⟩
    rw [h_step_hyp_27284]
    dsimp only
    rw [ha]
    cases a with
    | inl j =>
      simp only [Sum.elim_inl, IntermediateField.algebraMap_apply]
      exact h_step_hyp_46074 (Sum.inl (Sum.inl j.1)) (hc0 j)
    | inr t =>
      simp only [Sum.elim_inr, IntermediateField.algebraMap_apply]
      exact h_step_hyp_46074 (Sum.inr (f, σ₀ t)) (show y f (σ₀ t) ≠ 0 from hy0 f (σ₀ t))
  refine ⟨polynomial_rings_eq_lem_1972 (mvpolyPolyCoeffDef c ξ y) deriv_sum_eq_of_coeff_lem, polynomialRingsDef_90 (ncard_supp_eq_zero_of_lin_indep_lem U T Y Φ.n), algebraMap (gen (mvpolyPolyCoeffDef c ξ y)) K, e, u, σ₀,
    (algebraMap (gen (mvpolyPolyCoeffDef c ξ y)) K).injective, h_le_hyp_15198, h_sum_hyp_218, fun i => (h_step_hyp_46074 _ (h_val_hyp_4 i)).trans (h_step_hyp_50940 i),
    ?_, ?_, ?_, ?_⟩
  ·
    intro F _ _ z
    refine (Arithmetic2.V.PolynomialRingsNs496.log_height_sum_le_lem_16 _).trans ?_
    rw [Fin.sum_univ_succ]
    have h0 : algebraMap (gen (mvpolyPolyCoeffDef c ξ y)) K ((polynomial_rings_eq_lem_1972 (mvpolyPolyCoeffDef c ξ y) deriv_sum_eq_of_coeff_lem).x 0) = 1 := by
      show cardDef_42 (mvpolyPolyCoeffDef c ξ y) 0 = 1
      simp [cardDef_42]
    erw [h0]
    rw [tensor_liouville_eq_zero_lem_2, logHeight₁_one, zero_add]
    refine le_of_eq_of_le (Equiv.sum_comp (Fintype.equivFin (WittSubspaceNs16 γ r Y Φ.n)) (fun b =>
      logHeight₁ (z.val (algebraMap (gen (mvpolyPolyCoeffDef c ξ y)) K ((polynomial_rings_eq_lem_1972 (mvpolyPolyCoeffDef c ξ y) deriv_sum_eq_of_coeff_lem).x b.succ))))).symm
      (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : mvpolyPolyCoeffDef c ξ y i = 0
    · have h1 : algebraMap (gen (mvpolyPolyCoeffDef c ξ y)) K
          ((polynomial_rings_eq_lem_1972 (mvpolyPolyCoeffDef c ξ y) deriv_sum_eq_of_coeff_lem).x ((Fintype.equivFin (WittSubspaceNs16 γ r Y Φ.n)) i).succ) = 1 := by
        show cardDef_42 (mvpolyPolyCoeffDef c ξ y) ((Fintype.equivFin (WittSubspaceNs16 γ r Y Φ.n)) i).succ = 1
        simp [cardDef_42, artinGaloisDef_62, hi]
      rw [h1, tensor_liouville_eq_zero_lem_2, logHeight₁_one]
      exact zero_le_logHeight₁ _
    · exact le_of_eq (congrArg (fun x => logHeight₁ (z.val x)) (h_step_hyp_46074 i hi))
  ·
    intro f s
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin ((polynomial_rings_eq_lem_1972 (mvpolyPolyCoeffDef c ξ y) deriv_sum_eq_of_coeff_lem).M + 1), u f s = (polynomial_rings_eq_lem_1972 (mvpolyPolyCoeffDef c ξ y) deriv_sum_eq_of_coeff_lem).x b₀ :=
      ⟨(Fintype.equivFin (WittSubspaceNs16 γ r Y Φ.n)
        (Sum.elim (fun j : U => Sum.inl (Sum.inl j.1)) (fun t : T => Sum.inr (f, σ₀ t)) (e s))).succ,
        by rw [h_step_hyp_27284]; rfl⟩
    refine ⟨X b₀, 1, ⟨by simp, by rw [support_X]; simp⟩, ⟨by simp, by simp⟩, by simp, ?_⟩
    rw [hb₀, map_one, one_mul, aeval_X]
  ·
    intro f s
    have h := hu f s
    obtain ⟨a, ha⟩ : ∃ a, e s = a := ⟨_, rfl⟩
    rw [ha] at h
    cases a with
    | inl j => exact .inl ⟨j, h⟩
    | inr t => exact .inr ⟨σ₀ t, h⟩
  ·
    intro f
    have diff_on_diff_exists_lem_8 : algebraMap (gen (mvpolyPolyCoeffDef c ξ y)) K ((polynomial_rings_eq_lem_1972 (mvpolyPolyCoeffDef c ξ y) deriv_sum_eq_of_coeff_lem).matrixDetDef_90 (u f)) =
        (Matrix.of fun a b : U ⊕ T => PolynomialRingsNs280 (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a).det := by
      show algebraMap (gen (mvpolyPolyCoeffDef c ξ y)) K (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (u f i) / u f i).det = _
      rw [RingHom.map_det]
      conv_lhs => rw [← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext a b
      have h1 := hu f (e.symm a)
      rw [Equiv.apply_symm_apply] at h1
      simp only [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
      rw [← h1]
      exact congrArg (· / _) (h_step_hyp_24056 (e.symm b) (u f (e.symm a))).symm
    have h_step_hyp_9594 : (Matrix.of fun a b : U ⊕ T => PolynomialRingsNs280 (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a).det =
        (∏ j : U, (algebraMap k K (c j))⁻¹) *
          (Matrix.of fun t t' : T => PolynomialRingsNs280 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det := by
      set N := Matrix.of fun a b : U ⊕ T => PolynomialRingsNs280 (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a with hN
      have h12 : N.toBlocks₁₂ = 0 := by
        ext j t
        have h := h_step_hyp_54676 (.inl j) (.inr t)
        simp only [polynomialRingsDef_1208, Sum.elim_inl] at h
        simp [N, Matrix.toBlocks₁₂, h]
      have h_step_hyp_13094 : N.toBlocks₁₁ = Matrix.diagonal fun j : U => (algebraMap k K (c j))⁻¹ := by
        ext j j'
        have h := h_step_hyp_54676 (.inl j) (.inl j')
        simp only [polynomialRingsDef_1208, Sum.elim_inl] at h
        by_cases hj : j = j'
        · subst hj
          simp [N, Matrix.toBlocks₁₁, h]
        · simp [N, Matrix.toBlocks₁₁, h, hj]
      have h_step_hyp_13280 : N.toBlocks₂₂ = Matrix.of fun t t' : T => PolynomialRingsNs280 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t) := by
        ext t t'
        simp [N, Matrix.toBlocks₂₂]
      rw [← Matrix.fromBlocks_toBlocks N, h12, Matrix.det_fromBlocks_zero₁₂, h_step_hyp_13094, h_step_hyp_13280, Matrix.det_diagonal]
    have h_step_hyp_62560 : matrixDetDef_46 Φ (y f) =
        (Matrix.of fun t t' : T => PolynomialRingsNs280 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det *
          (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det := by
      have hB : (Matrix.of fun m i' : Fin Φ.n => PolynomialRingsNs280 (e.symm (.inr (σ₀.symm i'))) (y f m) / y f m) =
          (Matrix.of fun t t' : T => PolynomialRingsNs280 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).submatrix σ₀.symm σ₀.symm := by
        ext m i'
        simp
      rw [← Matrix.det_submatrix_equiv_self σ₀.symm
        (Matrix.of fun t t' : T => PolynomialRingsNs280 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)), ← hB, ← Matrix.det_mul]
      unfold matrixDetDef_46
      congr 1
      ext m i
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [hchain i (y f m) (h_step_hyp_44398 (.inr (f, m))), Finset.sum_div, ← σ₀.symm.sum_comp]
      refine Finset.sum_congr rfl fun i' _ => ?_
      ring
    have mvpoly_poly_tot_deg_le_lem_206 : (∏ j : U, algebraMap k K (c j)) * ∏ j : U, (algebraMap k K (c j))⁻¹ = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hc0 j)
    have key : matrixDetDef_46 Φ (y f) = (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det *
        (∏ j : U, algebraMap k K (c j)) * ((∏ j : U, (algebraMap k K (c j))⁻¹) *
          (Matrix.of fun t t' : T => PolynomialRingsNs280 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det) := by
      rw [h_step_hyp_62560]
      calc _ = (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det *
            (((∏ j : U, algebraMap k K (c j)) * ∏ j : U, (algebraMap k K (c j))⁻¹) *
              (Matrix.of fun t t' : T => PolynomialRingsNs280 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det) := by
            rw [mvpoly_poly_tot_deg_le_lem_206]; ring
        _ = _ := by ring
    rw [← h_step_hyp_9594, ← diff_on_diff_exists_lem_8] at key
    exact key

end Corollaries.LogCotangent.WittSubspaceNs644.Frames2
