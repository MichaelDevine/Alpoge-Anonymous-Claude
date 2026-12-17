module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace95
public import Proofs.NumberField.NumberFieldPlacePolyEq2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe61

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3895
open NumberField Height Real Module Polynomial IntermediateField aux_sym_5167.V.aux_sym_7037 aux_sym_4157

namespace AuxNs5824

variable {F : Type} [Field F]

lemma aux_le_lem_8665 (v : AbsoluteValue F ℝ) (c : ℤ) : v (c : F) ≤ |(c : ℝ)| := by
  have hn : ∀ n : ℕ, v (n : F) ≤ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      exact (v.add_le _ _).trans (by rw [map_one]; linarith)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
  · push_cast; exact (hn _).trans (le_abs_self _)
  · push_cast; rw [map_neg_eq_map, abs_neg]; exact (hn _).trans (le_abs_self _)

lemma aeval_le_of_mvpoly_lem_17 (v : AbsoluteValue F ℝ) {σ : Type} [Fintype σ] {d : ℕ} (P : MvPolynomial σ ℤ)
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
  · exact aux_le_lem_8665 v _
  · rw [v.map_pow]
    exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) (hle _))

lemma aeval_le_of_mvpoly_lem_14 {v : AbsoluteValue F ℝ} (aux_sym_6589 : IsNonarchimedean v) {σ : Type} [Fintype σ]
    {d : ℕ} (P : MvPolynomial σ ℤ) (hd : P.totalDegree ≤ d) (x : σ → F) :
    v (MvPolynomial.aeval x P) ≤ ∏ i, max (v (x i)) 1 ^ d := by
  have hM : (1 : ℝ) ≤ ∏ i, max (v (x i)) 1 ^ d :=
    Finset.prod_induction _ (fun y => 1 ≤ y)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun _ _ => one_le_pow₀ (le_max_right _ _)
  rcases P.support.eq_empty_or_nonempty with h0 | aux_sym_8036
  · rw [MvPolynomial.support_eq_empty.1 h0, map_zero, map_zero]; linarith
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (aux_sym_6589.apply_sum_le_sup aux_sym_8036).trans (Finset.sup'_le _ _ fun a ha => ?_)
  have hle : ∀ i, a i ≤ d := fun i => by
    have h1 := MvPolynomial.le_totalDegree ha
    have h2 := Finsupp.le_degree i a
    rw [Finsupp.degree_eq_sum] at h2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    omega
  rw [v.map_mul, v.map_prod]
  have hc : v (algebraMap ℤ F (P.coeff a)) ≤ 1 := by
    rw [eq_intCast]
    exact aux_sym_6589.apply_intCast_le_one (by simp) (map_one v) (fun _ => map_neg_eq_map v _)
  calc v (algebraMap ℤ F (P.coeff a)) * ∏ i, v (x i ^ a i) ≤ 1 * ∏ i, max (v (x i)) 1 ^ d := by
        gcongr
        rw [v.map_pow]
        exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
          (pow_le_pow_right₀ (le_max_right _ _) (hle _))
    _ = _ := one_mul _


section auxDef_12271
variable [AdmissibleAbsValues F]
open AdmissibleAbsValues Function

lemma aux_sym_3236 (x : F) : (fun v : nonarchAbsVal ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [HasFiniteMulSupport]
  refine Set.Finite.subset (hasFiniteMulSupport hx) fun v aux_sym_6589 ↦ ?_
  simp only [mem_mulSupport] at aux_sym_6589 ⊢
  exact fun h ↦ aux_sym_6589 (by rw [h, max_self])

lemma aux_sym_7964 {a : ℝ} (ha : 0 ≤ a) (d : ℕ) : max (a ^ d) 1 = max a 1 ^ d := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right h, one_pow, max_eq_right (pow_le_one₀ ha h)]
  · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]

lemma mvpoly_exp_le_lem_5 {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ} (hP : AuxNs302 d h P)
    (hh : 0 ≤ h) (x : σ → F) :
    mulHeight₁ (MvPolynomial.aeval x P) ≤ exp h ^ totalWeight F * ∏ i, mulHeight₁ (x i ^ d) := by
  have hM : ∀ v : AbsoluteValue F ℝ, 1 ≤ ∏ i, max (v (x i ^ d)) 1 := fun v ↦ Finset.prod_induction _ (fun y ↦ 1 ≤ y)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun _ _ ↦ le_max_right _ _
  have hrw : ∀ v : AbsoluteValue F ℝ, ∏ i, max (v (x i)) 1 ^ d = ∏ i, max (v (x i ^ d)) 1 := fun v ↦
    Finset.prod_congr rfl fun i _ ↦ by rw [v.map_pow, aux_sym_7964 (v.nonneg _)]
  have arch : ∀ v : AbsoluteValue F ℝ, max (v (MvPolynomial.aeval x P)) 1 ≤ exp h * ∏ i, max (v (x i ^ d)) 1 := by
    intro v
    refine max_le ?_ ((hM v).trans (le_mul_of_one_le_left (by linarith [hM v]) (one_le_exp_iff.2 hh)))
    rw [← hrw]
    exact (aeval_le_of_mvpoly_lem_17 v P hP.1 x).trans (by gcongr; exact hP.2)
  have aux_sym_10548 : ∀ v : nonarchAbsVal (K := F), max (v.val (MvPolynomial.aeval x P)) 1 ≤
      ∏ i, max (v.val (x i ^ d)) 1 := by
    intro v
    refine max_le ?_ (hM v.val)
    rw [← hrw]
    exact aeval_le_of_mvpoly_lem_14 (isNonarchimedean _ v.prop) P hP.1 x
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ fun i _ ↦ aux_sym_3236 (x i ^ d), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦ arch v
  · exact finprod_le_finprod₀ (aux_sym_3236 _) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun i ↦ aux_sym_3236 _) _) aux_sym_10548


lemma aeval_sum_le_lem {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ}
    (hP : AuxNs302 d h P) (hh : 0 ≤ h) (x : σ → F) :
    logHeight₁ (MvPolynomial.aeval x P) ≤ totalWeight F * h + d * ∑ i, logHeight₁ (x i) := by
  have hpos : ∀ i, 0 < mulHeight₁ (x i ^ d) := fun i ↦ mulHeight₁_pos _
  rw [logHeight₁_eq_log_mulHeight₁]
  calc log (mulHeight₁ _) ≤ log (exp h ^ totalWeight F * ∏ i, mulHeight₁ (x i ^ d)) :=
        log_le_log (mulHeight₁_pos _) (mvpoly_exp_le_lem_5 hP hh x)
    _ = _ := by
        rw [log_mul (by positivity) (Finset.prod_ne_zero_iff.2 fun i _ ↦ (hpos i).ne'), log_pow, log_exp,
          log_prod (fun i _ ↦ (hpos i).ne'), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← logHeight₁_eq_log_mulHeight₁, logHeight₁_pow]


end auxDef_12271

lemma aeval_sum_le_of_mvpoly_lem_2 [NumberField F] {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ}
    (hP : AuxNs302 d h P) (hh : 0 ≤ h) (x : σ → F) :
    ht (MvPolynomial.aeval x P) ≤ h + d * ∑ i, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := aeval_sum_le_lem hP hh x
  rw [totalWeight_eq_finrank] at key
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ hd, add_mul, mul_div_assoc', div_mul_cancel₀ _ hd.ne']
  linarith

instance number_field_lem_2 (S : Set (AlgebraicClosure ℚ)) [Finite S] : NumberField (adjoin ℚ S) where
  to_finiteDimensional := finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x

def auxDef_12853 (x : AlgebraicClosure ℚ) : ℝ := ht (AdjoinSimple.gen ℚ x)

lemma eq_of_intermediate_field_number_field_lem_4 {E : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField E] (x : E) :
    ht x = auxDef_12853 x := by
  have hle : ℚ⟮(x : AlgebraicClosure ℚ)⟯ ≤ E := adjoin_simple_le_iff.2 x.2
  let : Algebra ℚ⟮(x : AlgebraicClosure ℚ)⟯ E := (inclusion hle).toRingHom.toAlgebra
  rw [auxDef_12853, ← AuxNs3019.alg_hom_eq_of_number_field_lem_2 (L := E) (AdjoinSimple.gen ℚ (x : AlgebraicClosure ℚ))]
  rfl

lemma aux_eq_zero_lem_1302 : auxDef_12853 0 = 0 := by
  rw [auxDef_12853, show AdjoinSimple.gen ℚ (0 : AlgebraicClosure ℚ) = 0 from Subtype.ext (AdjoinSimple.coe_gen ℚ 0)]
  simp [ht]

lemma aux_eq_lem_1443 {σ : Type} [Finite σ] (x : σ → AlgebraicClosure ℚ) :
    adjoin ℚ (Set.range fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x))) = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  have aux_sym_5060 : (adjoin ℚ (Set.range fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))).map
      (adjoin ℚ (Set.range x)).val = adjoin ℚ (Set.range x) := by
    rw [adjoin_map, ← Set.range_comp]
    rfl
  have hy : (y : AlgebraicClosure ℚ) ∈ (adjoin ℚ (Set.range fun i ↦
      (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))).map (adjoin ℚ (Set.range x)).val := by
    rw [aux_sym_5060]; exact y.2
  obtain ⟨z, hz, hzy⟩ := hy
  rwa [show z = y from Subtype.ext hzy] at hz

lemma poly_finrank_le_of_aeval_lem_2 {m : ℕ} (u : Fin m → AlgebraicClosure ℚ) (t : AlgebraicClosure ℚ)
    (p : (adjoin ℚ (Set.range u))[X]) (hp : p ≠ 0) (aux_sym_2202 : aeval t p = 0) :
    finrank ℚ (adjoin ℚ (Set.range u ∪ {t})) ≤ finrank ℚ (adjoin ℚ (Set.range u)) * p.natDegree := by
  rw [← adjoin_adjoin_left]
  change finrank ℚ (adjoin (adjoin ℚ (Set.range u)) {t}) ≤ _
  have hint : IsIntegral (adjoin ℚ (Set.range u)) t := (Algebra.IsIntegral.isIntegral (R := ℚ) t).tower_top
  have : FiniteDimensional (adjoin ℚ (Set.range u)) (adjoin (adjoin ℚ (Set.range u)) {t}) :=
    adjoin.finiteDimensional hint
  rw [← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range u)), adjoin.finrank hint]
  gcongr
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ t hp aux_sym_2202)

lemma mvpoly_alg_hom_of_intermediate_field_lem {σ : Type} (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (ξ : σ → E) :
    (algebraMap E (AlgebraicClosure ℚ)).comp (MvPolynomial.aeval (R := ℤ) ξ).toRingHom =
      (MvPolynomial.aeval (R := ℤ) fun i ↦ (ξ i : AlgebraicClosure ℚ)).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r ↦ by simp) fun i ↦ ?_
  change algebraMap E (AlgebraicClosure ℚ) (MvPolynomial.aeval ξ (MvPolynomial.X i)) =
    MvPolynomial.aeval (fun i ↦ (ξ i : AlgebraicClosure ℚ)) (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rfl

lemma aux_le_lem_6085 [NumberField F] {n : ℕ} (hn : 0 < n) {a : F} (ha : a ≠ 0) (b : ℕ → F) (t : F)
    (hrel : a * t ^ n + ∑ i ∈ Finset.range n, b i * t ^ i = 0) :
    ht t ≤ Real.log n + ∑ i ∈ Finset.range n, ht (b i / a) := by
  have hx : t ^ n + ∑ i ∈ Finset.range n, b i / a * t ^ i = 0 := by
    have : t ^ n + ∑ i ∈ Finset.range n, b i / a * t ^ i = a⁻¹ * (a * t ^ n + ∑ i ∈ Finset.range n, b i * t ^ i) := by
      rw [mul_add, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp
    rw [this, hrel, mul_zero]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h := AuxNs3019.AuxNs6255.AuxNs551.log_le_lem_301 hn (fun i ↦ b i / a) t hx
  rw [totalWeight_eq_finrank] at h
  unfold ht
  rw [div_le_iff₀ hd, add_mul, Finset.sum_mul]
  simp_rw [div_mul_cancel₀ _ hd.ne']
  linarith

variable (G : ℕ → ℕ)

lemma aux_sym_302 (elim : AuxNs3896 G) {m g X : ℕ} {h : ℝ} {I : Set (MvPolynomial (Fin (m + 1)) ℤ)} (hm : m + 1 ≤ g)
    (h_step_40088 : G g ≤ X) (h_step_2695 : g ≤ G g) (hh : 0 ≤ h) (hS : ∀ f ∈ I, AuxNs302 g h f) (aux_sym_8036 : ∃ f ∈ I, f ≠ 0)
    (hz : ∃ u : Fin (m + 1) → AlgebraicClosure ℚ, AuxNs434 I u)
    (ih : ∀ (h' : ℝ) (I' : Set (MvPolynomial (Fin m) ℤ)), 0 ≤ h' → (∀ f ∈ I', AuxNs302 (G g) h' f) →
      (∃ u : Fin m → AlgebraicClosure ℚ, AuxNs434 I' u) → ∃ u : Fin m → AlgebraicClosure ℚ, AuxNs434 I' u ∧
        finrank ℚ (adjoin ℚ (Set.range u)) ≤ X ∧ ∀ i, auxDef_12853 (u i) ≤ X * (1 + h')) :
    ∃ v : Fin (m + 1) → AlgebraicClosure ℚ, AuxNs434 I v ∧ finrank ℚ (adjoin ℚ (Set.range v)) ≤ X * g ∧
      ∀ i, auxDef_12853 (v i) ≤ 13 * (X : ℝ) ^ 5 * (1 + h) := by
  obtain ⟨c, P, a, I', hc, ha, hlead, aux_sym_8921, h_step_36023, hI', aux_sym_6647⟩ := elim g m h I (by omega) hh hS aux_sym_8036
  obtain ⟨u₀, h_step_22970⟩ := hz
  have hw : AuxNs434 I' fun i ↦ u₀ i.succ - c i * u₀ 0 := by
    refine ((aux_sym_6647 _ _).1 (u₀ 0) ?_).1
    convert h_step_22970 using 1
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  obtain ⟨u, hu, h_step_12376, h_step_53577⟩ := ih _ I' (by positivity) hI' ⟨_, hw⟩
  obtain ⟨t, hvt⟩ := (aux_sym_6647 _ u).2 inferInstance hu
  have aux_sym_5102 := ((aux_sym_6647 _ u).1 t hvt).2
  have h_step_43576 : P.coeff P.natDegree = MvPolynomial.C a := hlead
  refine ⟨_, hvt, ?_, ?_⟩
  ·
    set K := adjoin ℚ (Set.range u)
    let aux_sym_2527 : Fin m → K := fun i ↦ ⟨u i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    let p : K[X] := P.map (MvPolynomial.aeval (R := ℤ) aux_sym_2527).toRingHom
    have hp : p ≠ 0 := by
      intro h0
      have := congrArg (fun q : K[X] ↦ q.coeff P.natDegree) h0
      simp only [p, coeff_map, h_step_43576, coeff_zero] at this
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at this
      exact ha this
    have aux_sym_2202 : aeval t p = 0 := by
      rw [aeval_def, eval₂_map, mvpoly_alg_hom_of_intermediate_field_lem K aux_sym_2527]
      exact aux_sym_5102
    calc finrank ℚ (adjoin ℚ (Set.range (Fin.cons t fun i ↦ u i + c i * t : Fin (m + 1) → AlgebraicClosure ℚ)))
        ≤ finrank ℚ (adjoin ℚ (Set.range u ∪ {t})) := by
          refine finrank_le_of_le_right (adjoin_le_iff.2 ?_)
          rintro _ ⟨j, rfl⟩
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · exact subset_adjoin ℚ _ (Or.inr rfl)
          · simp only [Fin.cons_succ]
            exact add_mem (subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩))
              (mul_mem (_root_.natCast_mem _ _) (subset_adjoin ℚ _ (Or.inr rfl)))
      _ ≤ finrank ℚ K * p.natDegree := poly_finrank_le_of_aeval_lem_2 u t p hp aux_sym_2202
      _ ≤ X * g := Nat.mul_le_mul h_step_12376 ((natDegree_map_le).trans aux_sym_8921)
  ·
    set E := adjoin ℚ (Set.range u ∪ {t})
    let aux_sym_1326 : Fin m → E := fun i ↦ ⟨u i, subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)⟩
    let aux_sym_8294 : E := ⟨t, subset_adjoin ℚ _ (Or.inr rfl)⟩
    set n := P.natDegree with h_step_51294
    let b : ℕ → E := fun i ↦ MvPolynomial.aeval aux_sym_1326 (P.coeff i)
    have aux_sym_9715 : b n = (a : E) := by
      show MvPolynomial.aeval aux_sym_1326 (P.coeff n) = _
      rw [h_step_43576, MvPolynomial.aeval_C, eq_intCast]
    have aux_sym_398 : P.eval₂ (MvPolynomial.aeval (R := ℤ) aux_sym_1326).toRingHom aux_sym_8294 = 0 := by
      apply (algebraMap E (AlgebraicClosure ℚ)).injective
      rw [hom_eval₂, mvpoly_alg_hom_of_intermediate_field_lem E aux_sym_1326, map_zero]
      exact aux_sym_5102
    have hrel : (a : E) * aux_sym_8294 ^ n + ∑ i ∈ Finset.range n, b i * aux_sym_8294 ^ i = 0 := by
      rw [eval₂_eq_sum_range, Finset.sum_range_succ] at aux_sym_398
      rw [← aux_sym_9715, add_comm]
      exact aux_sym_398
    have h_step_52434 : (a : E) ≠ 0 := Int.cast_ne_zero.2 ha
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at hrel
        simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero] at hrel
        exact absurd hrel h_step_52434
      · exact h0
    have hX1 : 1 ≤ X := by omega
    have h_step_55049 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hgr : (g : ℝ) ≤ X := by exact_mod_cast h_step_2695.trans h_step_40088
    have h_step_44704 : (G g : ℝ) ≤ X := by exact_mod_cast h_step_40088
    have h_step_37784 : (m : ℝ) ≤ X := by exact_mod_cast (by omega : m ≤ X)
    have hnr : (n : ℝ) ≤ X := by exact_mod_cast aux_sym_8921.trans (h_step_2695.trans h_step_40088)
    have hk : (1 : ℝ) ≤ 1 + h := by linarith
    have hp2 : (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 5 := pow_le_pow_right₀ h_step_55049 (by norm_num)
    have h_step_24319 : (X : ℝ) ^ 4 ≤ (X : ℝ) ^ 5 := pow_le_pow_right₀ h_step_55049 (by norm_num)
    have hp1 : (X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
    have aux_sym_8215 : (X : ℝ) ^ 5 ≤ (X : ℝ) ^ 5 * (1 + h) := le_mul_of_one_le_right (by positivity) hk
    have h_step_15817 : ∀ j, ht (aux_sym_1326 j) ≤ 2 * (X : ℝ) ^ 2 * (1 + h) := fun j ↦ by
      rw [eq_of_intermediate_field_number_field_lem_4]
      refine (h_step_53577 j).trans ?_
      have : (G g : ℝ) * (1 + h) ≤ X * (1 + h) := by gcongr
      nlinarith
    have hsum : ∑ j, ht (aux_sym_1326 j) ≤ 2 * (X : ℝ) ^ 3 * (1 + h) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ h_step_15817 j).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (0 : ℝ) ≤ 2 * (X : ℝ) ^ 2 * (1 + h) := by positivity
      nlinarith
    have hb : ∀ i, ht (b i) ≤ 3 * (X : ℝ) ^ 4 * (1 + h) := fun i ↦ by
      refine (aeval_sum_le_of_mvpoly_lem_2 (h_step_36023 i) (by positivity) aux_sym_1326).trans ?_
      have h1 : (g : ℝ) * ∑ j, ht (aux_sym_1326 j) ≤ X * (2 * (X : ℝ) ^ 3 * (1 + h)) :=
        mul_le_mul hgr hsum (Finset.sum_nonneg fun j _ ↦ aux_sym_6339 _) (by positivity)
      have h2 : (X : ℝ) ≤ X ^ 4 := by nlinarith
      nlinarith
    have ha' : ht (a : E) ≤ 3 * (X : ℝ) ^ 4 * (1 + h) := by
      rw [← aux_sym_9715]
      exact hb n
    have h_step_1203 : ht aux_sym_8294 ≤ 7 * (X : ℝ) ^ 5 * (1 + h) := by
      refine (aux_le_lem_6085 hn h_step_52434 b aux_sym_8294 hrel).trans ?_
      have aux_sym_5417 : Real.log n ≤ X := (Real.log_le_sub_one_of_pos (by exact_mod_cast hn)).trans (by linarith)
      have hs : ∑ i ∈ Finset.range n, ht (b i / a) ≤ n * (6 * (X : ℝ) ^ 4 * (1 + h)) := by
        refine (Finset.sum_le_card_nsmul _ _ (6 * (X : ℝ) ^ 4 * (1 + h)) fun i _ ↦
          (AuxNs3019.aux_le_lem_9477 _ _).trans (by linarith [hb i, ha'])).trans ?_
        rw [Finset.card_range, nsmul_eq_mul]
      have : (n : ℝ) * (6 * (X : ℝ) ^ 4 * (1 + h)) ≤ X * (6 * (X : ℝ) ^ 4 * (1 + h)) := by gcongr
      nlinarith
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [Fin.cons_zero]
      rw [show t = ((aux_sym_8294 : E) : AlgebraicClosure ℚ) from rfl, ← eq_of_intermediate_field_number_field_lem_4]
      nlinarith
    · simp only [Fin.cons_succ]
      rw [show u i + c i * t = ((aux_sym_1326 i + (c i : E) * aux_sym_8294 : E) : AlgebraicClosure ℚ) by push_cast; rfl,
        ← eq_of_intermediate_field_number_field_lem_4]
      have hc' : ht ((c i : ℕ) : E) ≤ X := by
        rw [← Int.cast_natCast, AuxNs3019.log_lem_44]
        have hcg : ((c i : ℤ) : ℝ) ≤ X := by
          push_cast
          exact (Nat.cast_le.2 (hc i)).trans hgr
        have hpos : (0 : ℝ) < max |((c i : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
        refine (Real.log_le_sub_one_of_pos hpos).trans ?_
        rw [abs_of_nonneg (by positivity)]
        have := max_le hcg h_step_55049
        linarith
      have aux_sym_7560 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      calc ht (aux_sym_1326 i + (c i : E) * aux_sym_8294) ≤ ht (aux_sym_1326 i) + ht ((c i : E) * aux_sym_8294) + Real.log 2 := AuxNs3019.aux_le_lem_992 _ _
        _ ≤ ht (aux_sym_1326 i) + (ht ((c i : ℕ) : E) + ht aux_sym_8294) + Real.log 2 := by gcongr; exact AuxNs3019.aux_sym_8418 _ _
        _ ≤ 13 * (X : ℝ) ^ 5 * (1 + h) := by
          have e1 : (X : ℝ) ^ 2 * (1 + h) ≤ (X : ℝ) ^ 5 * (1 + h) := by gcongr
          have e2 : (X : ℝ) ≤ (X : ℝ) ^ 5 := hp1.trans hp2
          have aux_sym_7858 : (1 : ℝ) ≤ (X : ℝ) ^ 5 := h_step_55049.trans e2
          linarith [h_step_15817 i]

lemma aux_lem_443 (hG : aux_sym_8606 G) (elim : AuxNs3896 G) : ∀ (m g : ℕ) (h : ℝ) (I : Set (MvPolynomial (Fin m) ℤ)),
    m ≤ g → 0 ≤ h → (∀ f ∈ I, AuxNs302 g h f) → (∃ u : Fin m → AlgebraicClosure ℚ, AuxNs434 I u) →
      ∃ u : Fin m → AlgebraicClosure ℚ, AuxNs434 I u ∧ finrank ℚ (adjoin ℚ (Set.range u)) ≤ G^[3 * m + 1] g ∧
        ∀ i, auxDef_12853 (u i) ≤ G^[3 * m + 1] g * (1 + h) := by
  intro m
  induction m with
  | zero =>
    intro g h I _ _ _ hz
    obtain ⟨u, hu⟩ := hz
    refine ⟨u, hu, ?_, fun i ↦ i.elim0⟩
    rw [Set.range_eq_empty, adjoin_empty, IntermediateField.finrank_bot]
    have := hG.aux_le_lem_9459 (3 * 0 + 1) g
    omega
  | succ m ih =>
    intro g h I hm hh hS hz
    have aux_sym_3753 : 1 ≤ G^[3 * (m + 1) + 1] g := by
      have := hG.aux_le_lem_9459 (3 * (m + 1) + 1) g
      omega
    by_cases aux_sym_8036 : ∃ f ∈ I, f ≠ 0
    · have hX : G^[3 * m + 1] (G g) = G^[3 * m + 2] g := (Function.iterate_succ_apply G (3 * m + 1) g).symm
      have h_step_40088 : G g ≤ G^[3 * m + 1] (G g) := hG.aux_sym_582 _ _
      obtain ⟨v, aux_sym_6589, aux_sym_8921, h_step_43670⟩ := aux_sym_302 G elim (X := G^[3 * m + 1] (G g)) hm h_step_40088 (hG.aux_sym_117 g).le hh hS aux_sym_8036 hz
        fun h' I' hh' hS' hz' ↦ ih (G g) h' I' (by have := (hG.aux_sym_117 g).le; omega) hh' hS' hz'
      rw [hX] at aux_sym_8921 h_step_43670
      have h_step_22154 : G^[3 * m + 2] g * g ≤ G^[3 * m + 3] g := hG.aux_sym_351 le_rfl (hG.aux_sym_582 _ _)
      have h2 : G^[3 * m + 2] g + G^[3 * m + 2] g ≤ G^[3 * m + 3] g := hG.aux_sym_266 le_rfl le_rfl
      have aux_sym_10106 : 6 ≤ G^[3 * m + 3] g := by
        have := hG.up (hG.aux_le_lem_4309 g) (by omega : 2 ≤ 3 * m + 3)
        omega
      have aux_sym_5406 : (G^[3 * m + 2] g + G^[3 * m + 2] g) ^ 6 ≤ G^[3 * (m + 1) + 1] g := hG.aux_sym_32 h2 aux_sym_10106
      refine ⟨v, aux_sym_6589, aux_sym_8921.trans (h_step_22154.trans (hG.aux_sym_3857 (by omega) le_rfl)), fun i ↦ (h_step_43670 i).trans ?_⟩
      have hr : (13 : ℝ) * (G^[3 * m + 2] g : ℝ) ^ 5 ≤ G^[3 * (m + 1) + 1] g := by
        have h1 : (1 : ℝ) ≤ G^[3 * m + 2] g := by
          have := hG.aux_le_lem_9459 (3 * m + 2) g
          exact_mod_cast (by omega : 1 ≤ G^[3 * m + 2] g)
        have hc : ((G^[3 * m + 2] g + G^[3 * m + 2] g) ^ 6 : ℕ) ≤ (G^[3 * (m + 1) + 1] g : ℝ) := by
          exact_mod_cast aux_sym_5406
        push_cast at hc
        have h5 : (0 : ℝ) ≤ (G^[3 * m + 2] g : ℝ) ^ 5 := by positivity
        nlinarith
      gcongr
    · push Not at aux_sym_8036
      have hbot : adjoin ℚ (Set.range (0 : Fin (m + 1) → AlgebraicClosure ℚ)) = ⊥ := by
        refine adjoin_eq_bot_iff.2 ?_
        rintro _ ⟨i, rfl⟩
        exact zero_mem _
      refine ⟨0, fun f hf ↦ by rw [aux_sym_8036 f hf, map_zero], ?_, fun i ↦ ?_⟩
      · rw [hbot, IntermediateField.finrank_bot]
        exact aux_sym_3753
      · rw [Pi.zero_apply, aux_eq_zero_lem_1302]
        positivity

lemma aux_sym_10035 {σ τ : Type} (e : σ ≃ τ) {g : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ} (hP : AuxNs302 g h P) :
    AuxNs302 g h (MvPolynomial.rename e P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le _ _).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective e.injective,
    Finset.sum_image fun a _ b _ hab ↦ Finsupp.mapDomain_injective e.injective hab]
  simp_rw [MvPolynomial.coeff_rename_mapDomain _ e.injective]
  exact hP.2

end AuxNs5824

open AuxNs5824 in
theorem aux_sym_8672 (G G' : ℕ → ℕ) (hG : AuxNs156 1 G G') (facts : AuxNs6255.intermediateFieldNumberFieldFinrankDef_5 G) (elim : AuxNs3896 G) :
    AuxNs5824 G' := by
  intro g h σ _ I hcard hh hS hz
  classical
  obtain ⟨u₀, h_step_22970⟩ := hz
  set m := Fintype.card σ
  let e : σ ≃ Fin m := Fintype.equivFin σ
  obtain ⟨w, hw, aux_sym_8921, h_step_43670⟩ := aux_lem_443 G hG.1 elim m g h (MvPolynomial.rename e '' I) hcard hh
    (by rintro _ ⟨f, hf, rfl⟩; exact aux_sym_10035 e (hS f hf))
    ⟨u₀ ∘ e.symm, by
      rintro _ ⟨f, hf, rfl⟩
      rw [MvPolynomial.aeval_rename]
      convert h_step_22970 f hf
      funext i
      simp⟩
  set u : σ → AlgebraicClosure ℚ := w ∘ e
  have hr : Set.range u = Set.range w := e.surjective.range_comp w
  set N := G^[3 * m + 1] g
  set E := adjoin ℚ (Set.range u)
  let aux_sym_1326 : σ → E := fun i ↦ ⟨u i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hd : finrank ℚ E ≤ N := by
    show finrank ℚ (adjoin ℚ (Set.range u)) ≤ N
    rw [hr]
    exact aux_sym_8921
  have hdr : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have htu : ∀ i, ht (aux_sym_1326 i) ≤ N * (1 + h) := fun i ↦ by
    rw [eq_of_intermediate_field_number_field_lem_4]
    exact h_step_43670 (e i)
  have h_step_2695 := hG.1
  have h_step_40805 : ∀ k ≤ 3 * m + 3, G^[k] g ≤ G' g := fun k hk ↦ by
    have hsq : 3 * g + 3 ≤ (g + 2) ^ (g + 2) :=
      (by nlinarith : 3 * g + 3 ≤ (g + 2) ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h_step_46925 : 3 * m + 3 ≤ G^[99] g :=
      (by omega : 3 * m + 3 ≤ 3 * g + 3).trans (hsq.trans ((h_step_2695.2 g).trans (h_step_2695.aux_sym_3857 (i := 1) (j := 99) (by omega) le_rfl)))
    have := hG.2 g
    rw [Function.iterate_one] at this
    exact (h_step_2695.aux_sym_3857 hk le_rfl).trans ((h_step_2695.aux_le_lem_5661 (h_step_46925.trans' le_rfl)).trans this)
  have hN1 : 1 + N ≤ G^[3 * m + 2] g := h_step_2695.aux_sym_266 (by have := h_step_2695.aux_le_lem_9459 (3 * m + 1) g; omega) le_rfl
  have h_step_27925 : G N = G^[3 * m + 2] g := (Function.iterate_succ_apply' G (3 * m + 1) g).symm
  have aux_sym_8200 : G N * (1 + N) ≤ G' g := (h_step_2695.aux_sym_351 (h_step_27925.le) hN1).trans (h_step_40805 _ le_rfl)
  have hNN : N * N ≤ G' g := (h_step_2695.aux_sym_351 le_rfl le_rfl).trans (h_step_40805 _ (by omega))
  have h_step_43032 : N ≤ G' g := h_step_40805 _ (by omega)
  refine ⟨E, inferInstance, inferInstance, aux_sym_1326, ⟨hd.trans h_step_43032, ?_⟩, ?_, fun i ↦ ?_⟩
  · have hdisc := (facts E).1 (Set.range aux_sym_1326) (N * (1 + h)) (aux_eq_lem_1443 u) (by positivity)
      (by rintro _ ⟨i, rfl⟩; exact htu i)
    refine hdisc.trans ?_
    have h_step_43943 : (G (finrank ℚ E) : ℝ) ≤ G N := by exact_mod_cast h_step_2695.1 hd
    have hc : ((G N * (1 + N) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast aux_sym_8200
    push_cast at hc
    have aux_sym_3331 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    calc (G (finrank ℚ E) : ℝ) * (1 + N * (1 + h)) ≤ G N * ((1 + N) * (1 + h)) := by
          gcongr
          nlinarith
      _ = G N * (1 + N) * (1 + h) := by ring
      _ ≤ G' g * (1 + h) := by gcongr
  · intro f hf
    apply (algebraMap E (AlgebraicClosure ℚ)).injective
    have := congrArg (fun φ : MvPolynomial σ ℤ →+* AlgebraicClosure ℚ ↦ φ f) (mvpoly_alg_hom_of_intermediate_field_lem E aux_sym_1326)
    simp only [RingHom.comp_apply] at this
    rw [map_zero]
    refine this.trans ?_
    have h0 := hw _ ⟨f, hf, rfl⟩
    rw [MvPolynomial.aeval_rename] at h0
    exact h0
  · have h1 : logHeight₁ (aux_sym_1326 i) = finrank ℚ E * ht (aux_sym_1326 i) := by
      rw [ht]
      field_simp
    rw [h1]
    have hc : ((N * N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hNN
    push_cast at hc
    have h_step_27621 : (finrank ℚ E : ℝ) ≤ N := by exact_mod_cast hd
    calc (finrank ℚ E : ℝ) * ht (aux_sym_1326 i) ≤ N * (N * (1 + h)) :=
          mul_le_mul h_step_27621 (htu i) (aux_sym_6339 _) (Nat.cast_nonneg _)
      _ = N * N * (1 + h) := by ring
      _ ≤ G' g * (1 + h) := by gcongr
end AuxNs3019.AuxNs3895
