module
public import Proofs.AbelianHeights.CombinatoricsGraphNs610DataMvpolyPolyNat
public import Proofs.WittSubspace.CorollariesInfPlaceProd
public import Proofs.CombinatoricsGraph.CurvesCombinatoricsGraphLe

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610
open NumberField Height Real Module Polynomial IntermediateField Arithmetic2.V.EffectiveForm AbcStatement

namespace CombinatoricsGraphNs908

variable {F : Type} [Field F]

lemma abs_le_lem_2018 (v : AbsoluteValue F ℝ) (c : ℤ) : v (c : F) ≤ |(c : ℝ)| := by
  have hn : ∀ n : ℕ, v (n : F) ≤ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      exact (v.add_le _ _).trans (by rw [map_one]; linarith)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
  · push_cast; exact (hn _).trans (le_abs_self _)
  · push_cast; rw [map_neg_eq_map, abs_neg]; exact (hn _).trans (le_abs_self _)

lemma polynomial_rings_le_of_mvpoly_poly_lem_180 (v : AbsoluteValue F ℝ) {σ : Type} [Fintype σ] {d : ℕ} (P : MvPolynomial σ ℤ)
    (hd : P.totalDegree ≤ d) (x : σ → F) :
    v (MvPolynomial.aeval x P) ≤ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) * ∏ i, max (v (x i)) 1 ^ d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [v.map_mul, v.map_prod]
  have hle : ∀ i, a i ≤ d := fun i => by
    have h1 := MvPolynomial.le_totalDegree ha
    have h2 := Finsupp.le_degree i a
    rw [Finsupp.degree_eq_sum] at h2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    omega
  gcongr
  · exact abs_le_lem_2018 v _
  · rw [v.map_pow]
    exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) (hle _))

lemma polynomial_rings_le_of_mvpoly_poly_lem_162 {v : AbsoluteValue F ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {σ : Type} [Fintype σ]
    {d : ℕ} (P : MvPolynomial σ ℤ) (hd : P.totalDegree ≤ d) (x : σ → F) :
    v (MvPolynomial.aeval x P) ≤ ∏ i, max (v (x i)) 1 ^ d := by
  have hM : (1 : ℝ) ≤ ∏ i, max (v (x i)) 1 ^ d :=
    Finset.prod_induction _ (fun y => 1 ≤ y)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun _ _ => one_le_pow₀ (le_max_right _ _)
  rcases P.support.eq_empty_or_nonempty with h0 | coeff_ne_zero_of_val_lem
  · rw [MvPolynomial.support_eq_empty.1 h0, map_zero, map_zero]; linarith
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (core_arithmetic_eq_lem_15176.apply_sum_le_sup coeff_ne_zero_of_val_lem).trans (Finset.sup'_le _ _ fun a ha => ?_)
  have hle : ∀ i, a i ≤ d := fun i => by
    have h1 := MvPolynomial.le_totalDegree ha
    have h2 := Finsupp.le_degree i a
    rw [Finsupp.degree_eq_sum] at h2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    omega
  rw [v.map_mul, v.map_prod]
  have hc : v (algebraMap ℤ F (P.coeff a)) ≤ 1 := by
    rw [eq_intCast]
    exact core_arithmetic_eq_lem_15176.apply_intCast_le_one (by simp) (map_one v) (fun _ => map_neg_eq_map v _)
  calc v (algebraMap ℤ F (P.coeff a)) * ∏ i, v (x i ^ a i) ≤ 1 * ∏ i, max (v (x i)) 1 ^ d := by
        gcongr
        rw [v.map_pow]
        exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
          (pow_le_pow_right₀ (le_max_right _ _) (hle _))
    _ = _ := one_mul _


section IsPrimeSpectrumIdealNormIdealExistsPred50
variable [AdmissibleAbsValues F]
open AdmissibleAbsValues Function

lemma abs_le_lem_646 (x : F) : (fun v : nonarchAbsVal ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [HasFiniteMulSupport]
  refine Set.Finite.subset (hasFiniteMulSupport hx) fun v core_arithmetic_eq_lem_15176 ↦ ?_
  simp only [mem_mulSupport] at core_arithmetic_eq_lem_15176 ⊢
  exact fun h ↦ core_arithmetic_eq_lem_15176 (by rw [h, max_self])

lemma mvpoly_poly_abs_le_lem_30 {a : ℝ} (ha : 0 ≤ a) (d : ℕ) : max (a ^ d) 1 = max a 1 ^ d := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right h, one_pow, max_eq_right (pow_le_one₀ ha h)]
  · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]

lemma mvpoly_poly_prod_le_lem_12 {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ} (hP : Sized2 d h P)
    (hh : 0 ≤ h) (x : σ → F) :
    mulHeight₁ (MvPolynomial.aeval x P) ≤ exp h ^ totalWeight F * ∏ i, mulHeight₁ (x i ^ d) := by
  have hM : ∀ v : AbsoluteValue F ℝ, 1 ≤ ∏ i, max (v (x i ^ d)) 1 := fun v ↦ Finset.prod_induction _ (fun y ↦ 1 ≤ y)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun _ _ ↦ le_max_right _ _
  have hrw : ∀ v : AbsoluteValue F ℝ, ∏ i, max (v (x i)) 1 ^ d = ∏ i, max (v (x i ^ d)) 1 := fun v ↦
    Finset.prod_congr rfl fun i _ ↦ by rw [v.map_pow, mvpoly_poly_abs_le_lem_30 (v.nonneg _)]
  have arch : ∀ v : AbsoluteValue F ℝ, max (v (MvPolynomial.aeval x P)) 1 ≤ exp h * ∏ i, max (v (x i ^ d)) 1 := by
    intro v
    refine max_le ?_ ((hM v).trans (le_mul_of_one_le_left (by linarith [hM v]) (one_le_exp_iff.2 hh)))
    rw [← hrw]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_180 v P hP.1 x).trans (by gcongr; exact hP.2)
  have witt_subspace_exists_of_fin_place_lem_12 : ∀ v : nonarchAbsVal (K := F), max (v.val (MvPolynomial.aeval x P)) 1 ≤
      ∏ i, max (v.val (x i ^ d)) 1 := by
    intro v
    refine max_le ?_ (hM v.val)
    rw [← hrw]
    exact polynomial_rings_le_of_mvpoly_poly_lem_162 (isNonarchimedean _ v.prop) P hP.1 x
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ fun i _ ↦ abs_le_lem_646 (x i ^ d), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦ arch v
  · exact finprod_le_finprod₀ (abs_le_lem_646 _) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun i ↦ abs_le_lem_646 _) _) witt_subspace_exists_of_fin_place_lem_12


lemma mvpoly_poly_log_height_le_lem_4 {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ}
    (hP : Sized2 d h P) (hh : 0 ≤ h) (x : σ → F) :
    logHeight₁ (MvPolynomial.aeval x P) ≤ totalWeight F * h + d * ∑ i, logHeight₁ (x i) := by
  have hpos : ∀ i, 0 < mulHeight₁ (x i ^ d) := fun i ↦ mulHeight₁_pos _
  rw [logHeight₁_eq_log_mulHeight₁]
  calc log (mulHeight₁ _) ≤ log (exp h ^ totalWeight F * ∏ i, mulHeight₁ (x i ^ d)) :=
        log_le_log (mulHeight₁_pos _) (mvpoly_poly_prod_le_lem_12 hP hh x)
    _ = _ := by
        rw [log_mul (by positivity) (Finset.prod_ne_zero_iff.2 fun i _ ↦ (hpos i).ne'), log_pow, log_exp,
          log_prod (fun i _ ↦ (hpos i).ne'), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← logHeight₁_eq_log_mulHeight₁, logHeight₁_pow]


end IsPrimeSpectrumIdealNormIdealExistsPred50

lemma sum_le_of_mvpoly_poly_lem_42 [NumberField F] {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ}
    (hP : Sized2 d h P) (hh : 0 ≤ h) (x : σ → F) :
    ht (MvPolynomial.aeval x P) ≤ h + d * ∑ i, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := mvpoly_poly_log_height_le_lem_4 hP hh x
  rw [totalWeight_eq_finrank] at key
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ hd, add_mul, mul_div_assoc', div_mul_cancel₀ _ hd.ne']
  linarith

instance artin_galois_prop_lem_548 (S : Set (AlgebraicClosure ℚ)) [Finite S] : NumberField (adjoin ℚ S) where
  to_finiteDimensional := finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x

def combinatoricsGraphDef_622 (x : AlgebraicClosure ℚ) : ℝ := ht (AdjoinSimple.gen ℚ x)

lemma combinatorics_graph_eq_lem_2746 {E : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField E] (x : E) :
    ht x = combinatoricsGraphDef_622 x := by
  have hle : ℚ⟮(x : AlgebraicClosure ℚ)⟯ ≤ E := adjoin_simple_le_iff.2 x.2
  let : Algebra ℚ⟮(x : AlgebraicClosure ℚ)⟯ E := (inclusion hle).toRingHom.toAlgebra
  rw [combinatoricsGraphDef_622, ← Corollaries.witt_subspace_eq_lem_1570 (L := E) (AdjoinSimple.gen ℚ (x : AlgebraicClosure ℚ))]
  rfl

lemma combinatorics_graph_eq_zero_lem_370 : combinatoricsGraphDef_622 0 = 0 := by
  rw [combinatoricsGraphDef_622, show AdjoinSimple.gen ℚ (0 : AlgebraicClosure ℚ) = 0 from Subtype.ext (AdjoinSimple.coe_gen ℚ 0)]
  simp [ht]

lemma artin_galois_eq_lem_826 {σ : Type} [Finite σ] (x : σ → AlgebraicClosure ℚ) :
    adjoin ℚ (Set.range fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x))) = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  have mvpoly_poly_coeff_eq_lem_106 : (adjoin ℚ (Set.range fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))).map
      (adjoin ℚ (Set.range x)).val = adjoin ℚ (Set.range x) := by
    rw [adjoin_map, ← Set.range_comp]
    rfl
  have hy : (y : AlgebraicClosure ℚ) ∈ (adjoin ℚ (Set.range fun i ↦
      (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))).map (adjoin ℚ (Set.range x)).val := by
    rw [mvpoly_poly_coeff_eq_lem_106]; exact y.2
  obtain ⟨z, hz, hzy⟩ := hy
  rwa [show z = y from Subtype.ext hzy] at hz

lemma finrank_nat_deg_le_lem_16 {m : ℕ} (u : Fin m → AlgebraicClosure ℚ) (t : AlgebraicClosure ℚ)
    (p : (adjoin ℚ (Set.range u))[X]) (hp : p ≠ 0) (matrix_linear_exists_lem_288 : aeval t p = 0) :
    finrank ℚ (adjoin ℚ (Set.range u ∪ {t})) ≤ finrank ℚ (adjoin ℚ (Set.range u)) * p.natDegree := by
  rw [← adjoin_adjoin_left]
  change finrank ℚ (adjoin (adjoin ℚ (Set.range u)) {t}) ≤ _
  have hint : IsIntegral (adjoin ℚ (Set.range u)) t := (Algebra.IsIntegral.isIntegral (R := ℚ) t).tower_top
  have : FiniteDimensional (adjoin ℚ (Set.range u)) (adjoin (adjoin ℚ (Set.range u)) {t}) :=
    adjoin.finiteDimensional hint
  rw [← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range u)), adjoin.finrank hint]
  gcongr
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ t hp matrix_linear_exists_lem_288)

lemma mvpoly_poly_prop_lem_276 {σ : Type} (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (ξ : σ → E) :
    (algebraMap E (AlgebraicClosure ℚ)).comp (MvPolynomial.aeval (R := ℤ) ξ).toRingHom =
      (MvPolynomial.aeval (R := ℤ) fun i ↦ (ξ i : AlgebraicClosure ℚ)).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r ↦ by simp) fun i ↦ ?_
  change algebraMap E (AlgebraicClosure ℚ) (MvPolynomial.aeval ξ (MvPolynomial.X i)) =
    MvPolynomial.aeval (fun i ↦ (ξ i : AlgebraicClosure ℚ)) (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rfl

lemma coeff_sum_le_of_poly_nat_deg_lem [NumberField F] {n : ℕ} (hn : 0 < n) {a : F} (ha : a ≠ 0) (b : ℕ → F) (t : F)
    (hrel : a * t ^ n + ∑ i ∈ Finset.range n, b i * t ^ i = 0) :
    ht t ≤ Real.log n + ∑ i ∈ Finset.range n, ht (b i / a) := by
  have hx : t ^ n + ∑ i ∈ Finset.range n, b i / a * t ^ i = 0 := by
    have : t ^ n + ∑ i ∈ Finset.range n, b i / a * t ^ i = a⁻¹ * (a * t ^ n + ∑ i ∈ Finset.range n, b i * t ^ i) := by
      rw [mul_add, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp
    rw [this, hrel, mul_zero]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h := Corollaries.Curves.CombinatoricsGraphNs58.log_height_log_sum_le_lem hn (fun i ↦ b i / a) t hx
  rw [totalWeight_eq_finrank] at h
  unfold ht
  rw [div_le_iff₀ hd, add_mul, Finset.sum_mul]
  simp_rw [div_mul_cancel₀ _ hd.ne']
  linarith

variable (G : ℕ → ℕ)

lemma matrix_linear_eq_lem_192 (elim : CombinatoricsGraphNs612 G) {m g X : ℕ} {h : ℝ} {I : Set (MvPolynomial (Fin (m + 1)) ℤ)} (hm : m + 1 ≤ g)
    (h_le_hyp_11190 : G g ≤ X) (h_le_hyp_724 : g ≤ G g) (hh : 0 ≤ h) (hS : ∀ f ∈ I, Sized2 g h f) (coeff_ne_zero_of_val_lem : ∃ f ∈ I, f ≠ 0)
    (hz : ∃ u : Fin (m + 1) → AlgebraicClosure ℚ, MatrixLinearNs134 I u)
    (ih : ∀ (h' : ℝ) (I' : Set (MvPolynomial (Fin m) ℤ)), 0 ≤ h' → (∀ f ∈ I', Sized2 (G g) h' f) →
      (∃ u : Fin m → AlgebraicClosure ℚ, MatrixLinearNs134 I' u) → ∃ u : Fin m → AlgebraicClosure ℚ, MatrixLinearNs134 I' u ∧
        finrank ℚ (adjoin ℚ (Set.range u)) ≤ X ∧ ∀ i, combinatoricsGraphDef_622 (u i) ≤ X * (1 + h')) :
    ∃ v : Fin (m + 1) → AlgebraicClosure ℚ, MatrixLinearNs134 I v ∧ finrank ℚ (adjoin ℚ (Set.range v)) ≤ X * g ∧
      ∀ i, combinatoricsGraphDef_622 (v i) ≤ 13 * (X : ℝ) ^ 5 * (1 + h) := by
  obtain ⟨c, P, a, I', hc, ha, hlead, IsPolyCoeffNatDegLePred6, h_step_hyp_40776, hI', witt_subspace_eq_zero_lem_174⟩ := elim g m h I (by omega) hh hS coeff_ne_zero_of_val_lem
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := hz
  have hw : MatrixLinearNs134 I' fun i ↦ u₀ i.succ - c i * u₀ 0 := by
    refine ((witt_subspace_eq_zero_lem_174 _ _).1 (u₀ 0) ?_).1
    convert h_ne_zero_hyp_810 using 1
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  obtain ⟨u, hu, h_step_hyp_14026, h_step_hyp_60536⟩ := ih _ I' (by positivity) hI' ⟨_, hw⟩
  obtain ⟨t, hvt⟩ := (witt_subspace_eq_zero_lem_174 _ u).2 inferInstance hu
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := ((witt_subspace_eq_zero_lem_174 _ u).1 t hvt).2
  have h_mem_hyp_3346 : P.coeff P.natDegree = MvPolynomial.C a := hlead
  refine ⟨_, hvt, ?_, ?_⟩
  ·
    set K := adjoin ℚ (Set.range u)
    let IsMatrixCardIffPred : Fin m → K := fun i ↦ ⟨u i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    let p : K[X] := P.map (MvPolynomial.aeval (R := ℤ) IsMatrixCardIffPred).toRingHom
    have hp : p ≠ 0 := by
      intro h0
      have := congrArg (fun q : K[X] ↦ q.coeff P.natDegree) h0
      simp only [p, coeff_map, h_mem_hyp_3346, coeff_zero] at this
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at this
      exact ha this
    have matrix_linear_exists_lem_288 : aeval t p = 0 := by
      rw [aeval_def, eval₂_map, mvpoly_poly_prop_lem_276 K IsMatrixCardIffPred]
      exact witt_subspace_prop_of_mvpoly_poly_lem_138
    calc finrank ℚ (adjoin ℚ (Set.range (Fin.cons t fun i ↦ u i + c i * t : Fin (m + 1) → AlgebraicClosure ℚ)))
        ≤ finrank ℚ (adjoin ℚ (Set.range u ∪ {t})) := by
          refine finrank_le_of_le_right (adjoin_le_iff.2 ?_)
          rintro _ ⟨j, rfl⟩
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · exact subset_adjoin ℚ _ (Or.inr rfl)
          · simp only [Fin.cons_succ]
            exact add_mem (subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩))
              (mul_mem (_root_.natCast_mem _ _) (subset_adjoin ℚ _ (Or.inr rfl)))
      _ ≤ finrank ℚ K * p.natDegree := finrank_nat_deg_le_lem_16 u t p hp matrix_linear_exists_lem_288
      _ ≤ X * g := Nat.mul_le_mul h_step_hyp_14026 ((natDegree_map_le).trans IsPolyCoeffNatDegLePred6)
  ·
    set E := adjoin ℚ (Set.range u ∪ {t})
    let submoduleDef_44 : Fin m → E := fun i ↦ ⟨u i, subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)⟩
    let finrank_submodule_exists_of_card_zmod_lem : E := ⟨t, subset_adjoin ℚ _ (Or.inr rfl)⟩
    set n := P.natDegree with h_step_hyp_57984
    let b : ℕ → E := fun i ↦ MvPolynomial.aeval submoduleDef_44 (P.coeff i)
    have core_arithmetic_prop_lem_3428 : b n = (a : E) := by
      show MvPolynomial.aeval submoduleDef_44 (P.coeff n) = _
      rw [h_mem_hyp_3346, MvPolynomial.aeval_C, eq_intCast]
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : P.eval₂ (MvPolynomial.aeval (R := ℤ) submoduleDef_44).toRingHom finrank_submodule_exists_of_card_zmod_lem = 0 := by
      apply (algebraMap E (AlgebraicClosure ℚ)).injective
      rw [hom_eval₂, mvpoly_poly_prop_lem_276 E submoduleDef_44, map_zero]
      exact witt_subspace_prop_of_mvpoly_poly_lem_138
    have hrel : (a : E) * finrank_submodule_exists_of_card_zmod_lem ^ n + ∑ i ∈ Finset.range n, b i * finrank_submodule_exists_of_card_zmod_lem ^ i = 0 := by
      rw [eval₂_eq_sum_range, Finset.sum_range_succ] at matrix_linear_eq_of_mvpoly_poly_lem_12
      rw [← core_arithmetic_prop_lem_3428, add_comm]
      exact matrix_linear_eq_of_mvpoly_poly_lem_12
    have h_mem_hyp_4078 : (a : E) ≠ 0 := Int.cast_ne_zero.2 ha
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at hrel
        simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero] at hrel
        exact absurd hrel h_mem_hyp_4078
      · exact h0
    have hX1 : 1 ≤ X := by omega
    have h_step_hyp_62182 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hgr : (g : ℝ) ≤ X := by exact_mod_cast h_le_hyp_724.trans h_le_hyp_11190
    have h_mem_hyp_3442 : (G g : ℝ) ≤ X := by exact_mod_cast h_le_hyp_11190
    have h_le_hyp_10594 : (m : ℝ) ≤ X := by exact_mod_cast (by omega : m ≤ X)
    have hnr : (n : ℝ) ≤ X := by exact_mod_cast IsPolyCoeffNatDegLePred6.trans (h_le_hyp_724.trans h_le_hyp_11190)
    have hk : (1 : ℝ) ≤ 1 + h := by linarith
    have hp2 : (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 5 := pow_le_pow_right₀ h_step_hyp_62182 (by norm_num)
    have h_le_hyp_6776 : (X : ℝ) ^ 4 ≤ (X : ℝ) ^ 5 := pow_le_pow_right₀ h_step_hyp_62182 (by norm_num)
    have hp1 : (X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
    have prop_fld_1748 : (X : ℝ) ^ 5 ≤ (X : ℝ) ^ 5 * (1 + h) := le_mul_of_one_le_right (by positivity) hk
    have h_mem_hyp_1296 : ∀ j, ht (submoduleDef_44 j) ≤ 2 * (X : ℝ) ^ 2 * (1 + h) := fun j ↦ by
      rw [combinatorics_graph_eq_lem_2746]
      refine (h_step_hyp_60536 j).trans ?_
      have : (G g : ℝ) * (1 + h) ≤ X * (1 + h) := by gcongr
      nlinarith
    have hsum : ∑ j, ht (submoduleDef_44 j) ≤ 2 * (X : ℝ) ^ 3 * (1 + h) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ h_mem_hyp_1296 j).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (0 : ℝ) ≤ 2 * (X : ℝ) ^ 2 * (1 + h) := by positivity
      nlinarith
    have hb : ∀ i, ht (b i) ≤ 3 * (X : ℝ) ^ 4 * (1 + h) := fun i ↦ by
      refine (sum_le_of_mvpoly_poly_lem_42 (h_step_hyp_40776 i) (by positivity) submoduleDef_44).trans ?_
      have h1 : (g : ℝ) * ∑ j, ht (submoduleDef_44 j) ≤ X * (2 * (X : ℝ) ^ 3 * (1 + h)) :=
        mul_le_mul hgr hsum (Finset.sum_nonneg fun j _ ↦ log_height_le_lem_88 _) (by positivity)
      have h2 : (X : ℝ) ≤ X ^ 4 := by nlinarith
      nlinarith
    have ha' : ht (a : E) ≤ 3 * (X : ℝ) ^ 4 * (1 + h) := by
      rw [← core_arithmetic_prop_lem_3428]
      exact hb n
    have h_mem_hyp_104 : ht finrank_submodule_exists_of_card_zmod_lem ≤ 7 * (X : ℝ) ^ 5 * (1 + h) := by
      refine (coeff_sum_le_of_poly_nat_deg_lem hn h_mem_hyp_4078 b finrank_submodule_exists_of_card_zmod_lem hrel).trans ?_
      have diff_on_diff_exists_lem_8 : Real.log n ≤ X := (Real.log_le_sub_one_of_pos (by exact_mod_cast hn)).trans (by linarith)
      have hs : ∑ i ∈ Finset.range n, ht (b i / a) ≤ n * (6 * (X : ℝ) ^ 4 * (1 + h)) := by
        refine (Finset.sum_le_card_nsmul _ _ (6 * (X : ℝ) ^ 4 * (1 + h)) fun i _ ↦
          (Corollaries.log_height_le_lem_150 _ _).trans (by linarith [hb i, ha'])).trans ?_
        rw [Finset.card_range, nsmul_eq_mul]
      have : (n : ℝ) * (6 * (X : ℝ) ^ 4 * (1 + h)) ≤ X * (6 * (X : ℝ) ^ 4 * (1 + h)) := by gcongr
      nlinarith
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [Fin.cons_zero]
      rw [show t = ((finrank_submodule_exists_of_card_zmod_lem : E) : AlgebraicClosure ℚ) from rfl, ← combinatorics_graph_eq_lem_2746]
      nlinarith
    · simp only [Fin.cons_succ]
      rw [show u i + c i * t = ((submoduleDef_44 i + (c i : E) * finrank_submodule_exists_of_card_zmod_lem : E) : AlgebraicClosure ℚ) by push_cast; rfl,
        ← combinatorics_graph_eq_lem_2746]
      have hc' : ht ((c i : ℕ) : E) ≤ X := by
        rw [← Int.cast_natCast, Corollaries.log_abs_le_lem_132]
        have hcg : ((c i : ℤ) : ℝ) ≤ X := by
          push_cast
          exact (Nat.cast_le.2 (hc i)).trans hgr
        have hpos : (0 : ℝ) < max |((c i : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
        refine (Real.log_le_sub_one_of_pos hpos).trans ?_
        rw [abs_of_nonneg (by positivity)]
        have := max_le hcg h_step_hyp_62182
        linarith
      have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      calc ht (submoduleDef_44 i + (c i : E) * finrank_submodule_exists_of_card_zmod_lem) ≤ ht (submoduleDef_44 i) + ht ((c i : E) * finrank_submodule_exists_of_card_zmod_lem) + Real.log 2 := Corollaries.log_le_lem_156 _ _
        _ ≤ ht (submoduleDef_44 i) + (ht ((c i : ℕ) : E) + ht finrank_submodule_exists_of_card_zmod_lem) + Real.log 2 := by gcongr; exact Corollaries.log_height_le_lem_132 _ _
        _ ≤ 13 * (X : ℝ) ^ 5 * (1 + h) := by
          have e1 : (X : ℝ) ^ 2 * (1 + h) ≤ (X : ℝ) ^ 5 * (1 + h) := by gcongr
          have e2 : (X : ℝ) ≤ (X : ℝ) ^ 5 := hp1.trans hp2
          have matrix_linear_eq_lem_9940 : (1 : ℝ) ≤ (X : ℝ) ^ 5 := h_step_hyp_62182.trans e2
          linarith [h_mem_hyp_1296 i]

lemma norm_le_lem_12 (hG : CoreArithmeticNs3170 G) (elim : CombinatoricsGraphNs612 G) : ∀ (m g : ℕ) (h : ℝ) (I : Set (MvPolynomial (Fin m) ℤ)),
    m ≤ g → 0 ≤ h → (∀ f ∈ I, Sized2 g h f) → (∃ u : Fin m → AlgebraicClosure ℚ, MatrixLinearNs134 I u) →
      ∃ u : Fin m → AlgebraicClosure ℚ, MatrixLinearNs134 I u ∧ finrank ℚ (adjoin ℚ (Set.range u)) ≤ G^[3 * m + 1] g ∧
        ∀ i, combinatoricsGraphDef_622 (u i) ≤ G^[3 * m + 1] g * (1 + h) := by
  intro m
  induction m with
  | zero =>
    intro g h I _ _ _ hz
    obtain ⟨u, hu⟩ := hz
    refine ⟨u, hu, ?_, fun i ↦ i.elim0⟩
    rw [Set.range_eq_empty, adjoin_empty, IntermediateField.finrank_bot]
    have := hG.artin_galois_le_lem_3310 (3 * 0 + 1) g
    omega
  | succ m ih =>
    intro g h I hm hh hS hz
    have matrix_linear_le_lem_796 : 1 ≤ G^[3 * (m + 1) + 1] g := by
      have := hG.artin_galois_le_lem_3310 (3 * (m + 1) + 1) g
      omega
    by_cases coeff_ne_zero_of_val_lem : ∃ f ∈ I, f ≠ 0
    · have hX : G^[3 * m + 1] (G g) = G^[3 * m + 2] g := (Function.iterate_succ_apply G (3 * m + 1) g).symm
      have h_le_hyp_11190 : G g ≤ G^[3 * m + 1] (G g) := hG.core_arithmetic_le_lem_262 _ _
      obtain ⟨v, core_arithmetic_eq_lem_15176, IsPolyCoeffNatDegLePred6, h_eq_hyp_7622⟩ := matrix_linear_eq_lem_192 G elim (X := G^[3 * m + 1] (G g)) hm h_le_hyp_11190 (hG.core_arithmetic_le_lem_36 g).le hh hS coeff_ne_zero_of_val_lem hz
        fun h' I' hh' hS' hz' ↦ ih (G g) h' I' (by have := (hG.core_arithmetic_le_lem_36 g).le; omega) hh' hS' hz'
      rw [hX] at IsPolyCoeffNatDegLePred6 h_eq_hyp_7622
      have h_eq_hyp_3916 : G^[3 * m + 2] g * g ≤ G^[3 * m + 3] g := hG.tensor_liouville_le_lem_8 le_rfl (hG.core_arithmetic_le_lem_262 _ _)
      have h2 : G^[3 * m + 2] g + G^[3 * m + 2] g ≤ G^[3 * m + 3] g := hG.log_le_lem_14 le_rfl le_rfl
      have core_arithmetic_eq_lem_23628 : 6 ≤ G^[3 * m + 3] g := by
        have := hG.up (hG.core_arithmetic_le_lem_2840 g) (by omega : 2 ≤ 3 * m + 3)
        omega
      have deriv_coeff_nat_deg_le_lem_6 : (G^[3 * m + 2] g + G^[3 * m + 2] g) ^ 6 ≤ G^[3 * (m + 1) + 1] g := hG.artin_galois_le_of_nat_deg_lem h2 core_arithmetic_eq_lem_23628
      refine ⟨v, core_arithmetic_eq_lem_15176, IsPolyCoeffNatDegLePred6.trans (h_eq_hyp_3916.trans (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)), fun i ↦ (h_eq_hyp_7622 i).trans ?_⟩
      have hr : (13 : ℝ) * (G^[3 * m + 2] g : ℝ) ^ 5 ≤ G^[3 * (m + 1) + 1] g := by
        have h1 : (1 : ℝ) ≤ G^[3 * m + 2] g := by
          have := hG.artin_galois_le_lem_3310 (3 * m + 2) g
          exact_mod_cast (by omega : 1 ≤ G^[3 * m + 2] g)
        have hc : ((G^[3 * m + 2] g + G^[3 * m + 2] g) ^ 6 : ℕ) ≤ (G^[3 * (m + 1) + 1] g : ℝ) := by
          exact_mod_cast deriv_coeff_nat_deg_le_lem_6
        push_cast at hc
        have h5 : (0 : ℝ) ≤ (G^[3 * m + 2] g : ℝ) ^ 5 := by positivity
        nlinarith
      gcongr
    · push Not at coeff_ne_zero_of_val_lem
      have hbot : adjoin ℚ (Set.range (0 : Fin (m + 1) → AlgebraicClosure ℚ)) = ⊥ := by
        refine adjoin_eq_bot_iff.2 ?_
        rintro _ ⟨i, rfl⟩
        exact zero_mem _
      refine ⟨0, fun f hf ↦ by rw [coeff_ne_zero_of_val_lem f hf, map_zero], ?_, fun i ↦ ?_⟩
      · rw [hbot, IntermediateField.finrank_bot]
        exact matrix_linear_le_lem_796
      · rw [Pi.zero_apply, combinatorics_graph_eq_zero_lem_370]
        positivity

lemma polynomial_rings_prop_of_mvpoly_poly_lem_1026 {σ τ : Type} (e : σ ≃ τ) {g : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ} (hP : Sized2 g h P) :
    Sized2 g h (MvPolynomial.rename e P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le _ _).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective e.injective,
    Finset.sum_image fun a _ b _ hab ↦ Finsupp.mapDomain_injective e.injective hab]
  simp_rw [MvPolynomial.coeff_rename_mapDomain _ e.injective]
  exact hP.2

end CombinatoricsGraphNs908

open CombinatoricsGraphNs908 in
theorem combinatorics_graph_prop_lem_1260 (G G' : ℕ → ℕ) (hG : CoreArithmeticNs78 1 G G') (facts : Curves.DiscrFinrankLogStruct6 G) (elim : CombinatoricsGraphNs612 G) :
    CombinatoricsGraphNs908 G' := by
  intro g h σ _ I hcard hh hS hz
  classical
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := hz
  set m := Fintype.card σ
  let e : σ ≃ Fin m := Fintype.equivFin σ
  obtain ⟨w, hw, IsPolyCoeffNatDegLePred6, h_eq_hyp_7622⟩ := norm_le_lem_12 G hG.1 elim m g h (MvPolynomial.rename e '' I) hcard hh
    (by rintro _ ⟨f, hf, rfl⟩; exact polynomial_rings_prop_of_mvpoly_poly_lem_1026 e (hS f hf))
    ⟨u₀ ∘ e.symm, by
      rintro _ ⟨f, hf, rfl⟩
      rw [MvPolynomial.aeval_rename]
      convert h_ne_zero_hyp_810 f hf
      funext i
      simp⟩
  set u : σ → AlgebraicClosure ℚ := w ∘ e
  have hr : Set.range u = Set.range w := e.surjective.range_comp w
  set N := G^[3 * m + 1] g
  set E := adjoin ℚ (Set.range u)
  let submoduleDef_44 : σ → E := fun i ↦ ⟨u i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hd : finrank ℚ E ≤ N := by
    show finrank ℚ (adjoin ℚ (Set.range u)) ≤ N
    rw [hr]
    exact IsPolyCoeffNatDegLePred6
  have hdr : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have htu : ∀ i, ht (submoduleDef_44 i) ≤ N * (1 + h) := fun i ↦ by
    rw [combinatorics_graph_eq_lem_2746]
    exact h_eq_hyp_7622 (e i)
  have h_le_hyp_724 := hG.1
  have h_step_hyp_46212 : ∀ k ≤ 3 * m + 3, G^[k] g ≤ G' g := fun k hk ↦ by
    have hsq : 3 * g + 3 ≤ (g + 2) ^ (g + 2) :=
      (by nlinarith : 3 * g + 3 ≤ (g + 2) ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h_step_hyp_53004 : 3 * m + 3 ≤ G^[99] g :=
      (by omega : 3 * m + 3 ≤ 3 * g + 3).trans (hsq.trans ((h_le_hyp_724.2 g).trans (h_le_hyp_724.core_arithmetic_le_lem_2330 (i := 1) (j := 99) (by omega) le_rfl)))
    have := hG.2 g
    rw [Function.iterate_one] at this
    exact (h_le_hyp_724.core_arithmetic_le_lem_2330 hk le_rfl).trans ((h_le_hyp_724.core_arithmetic_le_lem_3712 (h_step_hyp_53004.trans' le_rfl)).trans this)
  have hN1 : 1 + N ≤ G^[3 * m + 2] g := h_le_hyp_724.log_le_lem_14 (by have := h_le_hyp_724.artin_galois_le_lem_3310 (3 * m + 1) g; omega) le_rfl
  have h_log_le_hyp_542 : G N = G^[3 * m + 2] g := (Function.iterate_succ_apply' G (3 * m + 1) g).symm
  have mvpoly_poly_tot_deg_le_lem_206 : G N * (1 + N) ≤ G' g := (h_le_hyp_724.tensor_liouville_le_lem_8 (h_log_le_hyp_542.le) hN1).trans (h_step_hyp_46212 _ le_rfl)
  have hNN : N * N ≤ G' g := (h_le_hyp_724.tensor_liouville_le_lem_8 le_rfl le_rfl).trans (h_step_hyp_46212 _ (by omega))
  have h_ne_zero_hyp_1574 : N ≤ G' g := h_step_hyp_46212 _ (by omega)
  refine ⟨E, inferInstance, inferInstance, submoduleDef_44, ⟨hd.trans h_ne_zero_hyp_1574, ?_⟩, ?_, fun i ↦ ?_⟩
  · have hdisc := (facts E).1 (Set.range submoduleDef_44) (N * (1 + h)) (artin_galois_eq_lem_826 u) (by positivity)
      (by rintro _ ⟨i, rfl⟩; exact htu i)
    refine hdisc.trans ?_
    have h_eq_hyp_7670 : (G (finrank ℚ E) : ℝ) ≤ G N := by exact_mod_cast h_le_hyp_724.1 hd
    have hc : ((G N * (1 + N) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast mvpoly_poly_tot_deg_le_lem_206
    push_cast at hc
    have log_le_fld_16 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    calc (G (finrank ℚ E) : ℝ) * (1 + N * (1 + h)) ≤ G N * ((1 + N) * (1 + h)) := by
          gcongr
          nlinarith
      _ = G N * (1 + N) * (1 + h) := by ring
      _ ≤ G' g * (1 + h) := by gcongr
  · intro f hf
    apply (algebraMap E (AlgebraicClosure ℚ)).injective
    have := congrArg (fun φ : MvPolynomial σ ℤ →+* AlgebraicClosure ℚ ↦ φ f) (mvpoly_poly_prop_lem_276 E submoduleDef_44)
    simp only [RingHom.comp_apply] at this
    rw [map_zero]
    refine this.trans ?_
    have h0 := hw _ ⟨f, hf, rfl⟩
    rw [MvPolynomial.aeval_rename] at h0
    exact h0
  · have h1 : logHeight₁ (submoduleDef_44 i) = finrank ℚ E * ht (submoduleDef_44 i) := by
      rw [ht]
      field_simp
    rw [h1]
    have hc : ((N * N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hNN
    push_cast at hc
    have h_le_hyp_7720 : (finrank ℚ E : ℝ) ≤ N := by exact_mod_cast hd
    calc (finrank ℚ E : ℝ) * ht (submoduleDef_44 i) ≤ N * (N * (1 + h)) :=
          mul_le_mul h_le_hyp_7720 (htu i) (log_height_le_lem_88 _) (Nat.cast_nonneg _)
      _ = N * N * (1 + h) := by ring
      _ ≤ G' g * (1 + h) := by gcongr
end Corollaries.CombinatoricsGraphNs610
