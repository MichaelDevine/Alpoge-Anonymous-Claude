import Proofs.ArtinGalois.ArtinGaloisNs2366SubmoduleSumExists
import Proofs.WittSubspace.ArtinGaloisNs2366WittSubspaceEq
import Proofs.WittSubspace.WittSubspaceNs492WittSubspace748
import Proofs.ArtinGalois.CoreArithmeticNs2522WittSubspaceLe
import Proofs.ArtinGalois.CoreArithmeticNs2522CoreArithmeticSum
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixSumMatrixPart2

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open NumberField Height Matrix Module Polynomial Real

variable {g M H n : ℕ} {K : Type} [Field K] [NumberField K]

theorem WittSubspaceNs800.log_height_exists_lem (z : WittSubspaceNs800 g M K) (M₀ : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) :
    ∃ (y : _ → K) (κ : ℂ), matrixSumMatrixDef_10 z.Ω = κ • (z.i ∘ y) ∧ logHeight y ≤ logHeight z.y := by
  obtain ⟨x, ⟨κ, -, hκ⟩, hx⟩ := abelian_heights_eq_lem_2260 g 8 M K z M₀ h_dvd_hyp_98 0
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨j, rfl⟩ := h_dvd_hyp_98
  have j₀ : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have e : z.i (ζ ^ j ^ 2) = Complex.exp (π * Complex.I / 64) := by
    rw [map_pow, hζ, wittSubspaceDef_304, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    norm_num
  generalize ζ ^ j ^ 2 = η at e
  have one : η ^ 128 = 1 := z.i.injective (by
    rw [map_pow, e, map_one, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  refine ⟨fun c => η ^ (∑ i, (c.1 i * c.2 i : ℕ)) * x c, κ, funext fun c => ?_,
    (log_height_eq_lem_36 fun v c => ?_).trans_le hx⟩
  · have t : core_arithmetic_eq_lem_118 (ν := Fin g) (8 * j) 0 = 0 := by ext <;> simp [core_arithmetic_eq_lem_118, wittSubspaceDef_170]
    rw [Pi.smul_apply, Function.comp_apply, map_mul, map_pow, e, smul_eq_mul, mul_left_comm,
      show κ * z.i (x c) = _ from (congrFun hκ c).symm, t, ← Complex.exp_nat_mul]
    simp only [core_arithmetic_nonempty_lem, matrixDef_10, of_apply, matrixSumMatrixDef_26, wittSubspaceDef_82, zero_add, Prod.fst_zero,
      Prod.snd_zero, dotProduct_zero, sub_zero,
      wittSubspaceDef_304, Option.elim, one_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        ← tsum_mul_left, matrixSumMatrixDef_10]
    refine tsum_congr fun l => ?_
    rw [← Complex.exp_add]
    congr 1
    simp only [matrixDef_680, dotProduct_add]
    push_cast
    rw [mul_add, mul_add, add_left_comm]
    congr 1
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [matrixDef_856]; push_cast; ring
  · have : v η = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 128) (by decide)).1 (by
      rw [← v.map_pow, one, v.map_one])
    simp [this]

theorem fin_place_norm_prod_le_lem (φ : K →+* ℂ) (z : K) : ‖φ z‖ ≤ mulHeight₁ z := by
  classical
  rw [NumberField.mulHeight₁_eq]
  have h1 : (1 : ℝ) ≤ ∏ᶠ v : FinitePlace K, max (v z) 1 := one_le_finprod fun v => le_max_right _ _
  have h2 : ‖φ z‖ ≤ ∏ v : InfinitePlace K, max (v z) 1 ^ v.mult := by
    calc ‖φ z‖ = InfinitePlace.mk φ z := (InfinitePlace.apply φ z).symm
      _ ≤ max (InfinitePlace.mk φ z) 1 := le_max_left _ _
      _ ≤ max (InfinitePlace.mk φ z) 1 ^ (InfinitePlace.mk φ).mult :=
          le_self_pow₀ (le_max_right _ _) (InfinitePlace.mult_ne_zero)
      _ ≤ _ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ))]
        refine le_mul_of_one_le_right (by positivity) ?_
        exact Finset.prod_induction _ (fun a => (1 : ℝ) ≤ a)
          (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
          fun v _ => one_le_pow₀ (le_max_right _ _)
  exact h2.trans (le_mul_of_one_le_right (by positivity) h1)

private theorem abs_mem_lem_406 {b : ℕ} {l : List ℤ} (h : ∀ a ∈ l, a.natAbs ≤ b) :
    l ∈ IsWittSubspaceLePred60 b l.length := by
  induction l with
  | nil => exact .head _
  | cons a l ih =>
    rw [IsWittSubspaceLePred60, List.length_cons, Function.iterate_succ_apply']
    have := h a (.head _)
    exact List.mem_flatMap.2 ⟨l, ih fun c m => h c (.tail _ m), List.mem_map.2 ⟨a, List.mem_map.2
      ⟨(a + b).toNat, List.mem_range.2 (by omega), by omega⟩, rfl⟩⟩

theorem computable_eq_lem_1242 :
    Computable fun H => IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1) := by
  have step : Computable fun x : (ℕ × ℕ) × List (List ℤ) =>
      x.2.flatMap fun l => (LinearRecurrenceNatNs10.polynomialRingsDef_846 x.1.1).map (· :: l) := by fun_prop
  have two : Computable₂ IsWittSubspaceLePred60 := LinearRecurrenceNatNs2.computable_eq_lem_994 step .snd (.const _)
  exact two.comp (by fun_prop) .succ

theorem sum_le_lem_488 (f : ℕ → ℕ) {i k : ℕ} (h : i ≤ k) : f i ≤ ((List.range (k + 1)).map f).sum :=
  List.single_le_sum (fun _ _ =>
    Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le h)))

private theorem sum_eq_lem_1556 {k : ℕ} (a : Fin k → ℤ) (x : ℂ) :
    (List.ofFn a).foldr (fun (a : ℤ) s => a + x * s) 0 = ∑ i, a i * x ^ i.1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [Fin.sum_univ_succ, ih, Finset.mul_sum, pow_succ', mul_left_comm]

theorem witt_subspace_exists_of_finrank_lem_2 (i : K →+* ℂ) {x : K} (hd : finrank ℚ K ≤ H) (hx : mulHeight₁ x ≤ H) :
    ∃ l ∈ IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1), (∃ a ∈ l, a ≠ 0) ∧
      l.foldr (fun (a : ℤ) s => a + i x * s) 0 = 0 := by
  obtain ⟨d, d₀, h_diff_on_diff_hyp_44, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨List.ofFn fun j : Fin (H + 1) => (minpoly ℤ (d * x)).coeff j * d ^ j.1, ?_,
    ⟨_, List.mem_ofFn.2
    ⟨⟨_, Nat.lt_succ_of_le deg⟩, rfl⟩, by simp [(minpoly.monic int).coeff_natDegree, d₀]⟩, ?_⟩
  · refine (List.length_ofFn ▸ abs_mem_lem_406 (List.forall_mem_ofFn_iff.2 fun j => ?_) :)
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (h_diff_on_diff_hyp_44.trans hx) ((fin_place_norm_prod_le_lem φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by
      nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by
      positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (h_diff_on_diff_hyp_44.trans hx) _).trans (pow_le_pow_right₀ H₁ j.is_le)) (by
        positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have e := congrArg i (minpoly.aeval ℤ (d * x))
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le deg), Finset.sum_range, map_sum, map_zero] at e
    rw [sum_eq_lem_1556, ← e]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_pow, mul_assoc]

theorem matrix_le_lem_192 {ι : Type} [Finite ι] (y : ι → K) (c c' : ι) :
    mulHeight₁ (y c / y c') ≤ mulHeight y := by
  refine (mulHeight₁_div_eq_mulHeight _ _).trans_le (le_of_eq_of_le (congrArg _ ?_)
    (mulHeight_comp_le ![c, c'] y))
  ext j
  fin_cases j <;> rfl

theorem coprime_exists_of_sum_lem (K : schemesCurvesDef_174) [NumberField K] (n : ℕ) : ∃ S : Finset (primeSpectrumDef_50 K),
    (∀ w ∉ S, ∀ E : IsWittSubspaceExistsPred246 w, n < E.p) ∧ ∑ w ∈ S,
      log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * n.factorial := by
  have ne : Ideal.span {(n.factorial : 𝓞 K)} ≠ 0 := by simp [Nat.factorial_ne_zero]
  refine ⟨(Ideal.finite_factors ne).toFinset, fun w hw E => not_le.1 fun c => hw ?_, ?_⟩
  · refine (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 (w.asIdeal.mem_of_dvd
      (Nat.cast_dvd_cast (E.prime.out.dvd_factorial.2 c)) ((E.above _).2 ?_)))
    have : E.e (((E.p : 𝓞 K) : K) : ArtinGaloisStruct462) = algebraMap ℚ_[E.p] _ E.p := by simp
    rw [this, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have coeff_ne_zero_of_val_lem (w : primeSpectrumDef_50 K) : Ideal.absNorm w.asIdeal ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  have hd := _root_.map_dvd Ideal.absNorm (Finset.prod_dvd_of_coprime
    (t := (Ideal.finite_factors ne).toFinset)
    (fun v _ w _ c => v.isCoprime_of_ne w c) fun w => (Ideal.finite_factors ne).mem_toFinset.1)
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
  rw [← log_prod fun w _ => Nat.cast_ne_zero.2 (coeff_ne_zero_of_val_lem w), ← Nat.cast_prod]
  refine (log_le_log (Nat.cast_pos.2 (Finset.prod_ne_zero_iff.2 fun w _ => coeff_ne_zero_of_val_lem w).bot_lt)
    (Nat.cast_le.2 (Nat.le_of_dvd (by positivity) hd))).trans ?_
  rw [Nat.cast_pow, log_pow]
  gcongr
  exact log_le_self (Nat.cast_nonneg _)

theorem discr_abs_le_of_finrank_lem_2 {D : ℕ} {s : ℝ} (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (hs : s ≤ finrank ℚ K * n.factorial) : D ≤ D * (n * n.factorial + n + 1) ∧
      D * (s + log |(discr K : ℝ)| + 1) ≤ (D * (n * n.factorial + n + 1) : ℕ) := by
  refine ⟨Nat.le_mul_of_pos_right _ (Nat.succ_pos _), ?_⟩
  push_cast
  gcongr
  · exact hs.trans (by gcongr; exact hK.1)
  · rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact (log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 hK.2)

theorem log_height_finrank_ne_zero_lem_10 {ι : Type} [Finite ι] {y : ι → K} (h : logHeight y ≤ H) :
    mulHeight y ≤ (3 ^ H : ℕ) := by
  rw [← exp_log (mulHeight_pos y), ← logHeight_eq_log_mulHeight, Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le _)
  rwa [exp_one_pow, exp_le_exp]

theorem WittSubspaceNs800.witt_subspace_prop_of_log_height_finrank_lem {L : schemesCurvesDef_174} [NumberField L] (z : WittSubspaceNs800 g M L) (M₀ : M ≠ 0)
    (h_dvd_hyp_98 : 8 ∣ M)
    (hL : finrank ℚ L ≤ H) (h : logHeight z.y ≤ H) : AbelianHeightsNs294 (3 ^ H) z.Ω :=
  have ⟨y, κ, e, hy⟩ := z.log_height_exists_lem M₀ h_dvd_hyp_98
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (Nat.lt_pow_self (by
    decide)).le, log_height_finrank_ne_zero_lem_10 (hy.trans h)⟩

end CoreArithmeticNs2522

end

section

open ExplicitBounds ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ArtinGaloisNs2366
    ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open MvPolynomial Matrix

def IsMatrixExistsPred152 : Prop :=
  ∀ g, ∃ (K : schemesCurvesDef_174) (_ : NumberField K) (X : SchemesCurvesStruct128 K) (σ : K →+* ℂ) (U : _)
  (t : Fin (schemesCurvesDef_674 X) → _) (u : _ →+ SchemesCurvesGaloisNs2 X σ)
    (Ω N : Matrix (Fin (schemesCurvesDef_674 X)) (Fin (schemesCurvesDef_674 X)) ℂ),
  schemesCurvesDef_674 X = g ∧ SchemesCurvesStruct172 (U := U) t u ∧ ComplexAnalyticNs12 Ω ∧ N.det ≠ 0 ∧
    ∀ v, u (N *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin (schemesCurvesDef_674 X) → ℤ, v = fromCols Ω 1 *ᵥ fun j =>
      (m j : ℂ)

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
  {e : artinGaloisDef_782 →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ}

theorem matrix_linear_exists_lem_280 (h : SchemesCurvesNs270 e Λ f) :
    ∃ s : Finset artinGaloisDef_782, ∀ σ : RingAut ℂ, (∀ x ∈ s, σ (e x) = e x) →
    ∀ z, ∃ w, IsSchemesCurvesExistsPred74 f σ z w := by
  classical
  obtain ⟨t, ht, sp⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial ι artinGaloisDef_782)
    {p : MvPolynomial ι artinGaloisDef_782 | ∀ z, eval₂ e (f z) p = 0}).1 (IsNoetherian.noetherian _)
  refine ⟨t.biUnion coeffs, fun σ hσ z => ArtinGaloisNs2972.artin_galois_exists_of_mvpoly_poly_lem_26 ⟨h.diff, h.ne, h.inj,
    h.core_arithmetic_eq_lem_19028, h.matrix_linear_exists_lem_198, h.alg⟩
    (fun k => h.ne z (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))) fun p _
      _ hp => ?_⟩
  refine (Submodule.span_le (p := RingHom.ker (eval₂Hom e fun i => σ (f z i)))).2 (fun q hq => ?_)
    (sp.le (Submodule.subset_span hp))
  have := congrArg σ (ht hq z)
  rw [map_zero, eval₂_eq, map_sum] at this
  refine (eval₂_eq _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun d hd => ?_) this)
  rw [map_mul, hσ _ (Finset.mem_biUnion.2 ⟨q, hq, coeff_mem_coeffs _ (mem_support_iff.1 hd)⟩)]
  simp

theorem prod_eq_lem_202 (h : SchemesCurvesNs270 e Λ f) :
    SchemesCurvesNs270 e (Λ.prod Λ) fun (z : E × E) (x : Fin 3 → ι) => ∏ j,
      f (![z.1, z.2, z.1 + z.2] j) (x j) := by
  let T : E × E →L[ℂ] (Fin 3 → E) := .pi ![.fst ℂ E E, .snd ℂ E E, .fst ℂ E E + .snd ℂ E E]
  have hT : ∀ z, ![z.1, z.2, z.1 + z.2] = T z := fun z => funext fun j => by fin_cases j <;> rfl
  have mem : ∀ z, (T z ∈ AddSubgroup.pi Set.univ fun _ => Λ) ↔ z ∈ Λ.prod Λ := fun z =>
    ⟨fun k => ⟨k 0 trivial, k 1 trivial⟩, fun k j _ => by
      fin_cases j
      exacts [k.1, k.2, add_mem k.1 k.2]⟩
  have p := h.pow 3
  obtain ⟨C, hC, hC'⟩ := h.matrix_linear_exists_lem_198
  simp only [hT]
  refine ⟨p.diff.comp T.differentiable, fun z => p.ne _, fun z w => (p.inj _ _).trans (by
    rw [← map_sub, mem]),
    fun z t c k => ?_, ⟨C ×ˢ C, hC.prod hC, fun z => ?_⟩,
    fun z n n₀ k => p.alg _ n n₀ (by rwa [← map_nsmul, mem])⟩
  · have := p.core_arithmetic_eq_lem_19028 (T z) (T t) c
      ((DFunLike.congr_fun ((p.diff _).hasFDerivAt.comp z T.hasFDerivAt).fderiv t).symm.trans k)
    exact Prod.ext (congrFun this 0) (congrFun this 1)
  · obtain ⟨a, ha, ha'⟩ := hC' z.1
    obtain ⟨b, hb, hb'⟩ := hC' z.2
    exact ⟨(a, b), ⟨ha, hb⟩, ha', hb'⟩

theorem matrix_linear_exists_lem_780 (h : SchemesCurvesNs270 e Λ f) :
    ∃ (K : artinGaloisDef_1604) (_ : NumberField K) (A : SchemesCurvesPointsNs K) (c u : _),
      SchemesCurvesNs624 e A c Λ f u := by
  obtain ⟨s, hs⟩ := matrix_linear_exists_lem_280 (prod_eq_lem_202 h)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set artinGaloisDef_782)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  refine ⟨IntermediateField.adjoin ℚ s, {}, h.surj_exists_lem_12 _ fun σ hσ => ?_⟩
  have key : ∀ z z', ∃ w w', IsSchemesCurvesExistsPred74 f σ z w ∧ IsSchemesCurvesExistsPred74 f σ z' w' ∧
    IsSchemesCurvesExistsPred74 f σ (z + z') (w + w') := fun z z' => by
    obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ hx)) (z, z')
    simp only [map_prod] at k
    have := (schemes_curves_eq_of_prod_lem (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
      h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
    exact ⟨_, _, this 0, this 1, this 2⟩
  refine schemes_curves_prop_lem_876 h (Q := IsSchemesCurvesExistsPred74 f σ) (fun z =>
    (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, v', a', b', k⟩ := key z z'
  rw [schemes_curves_iff_lem_186 h k, add_sub_add_comm]
  exact add_mem ((schemes_curves_iff_lem_186 h a').1 a) ((schemes_curves_iff_lem_186 h b').1 b)

theorem matrix_linear_eq_lem_10984 : IsMatrixExistsPred152 := by
  intro g
  obtain ⟨τ, hτ, -, -, key⟩ := artin_galois_exists_lem_716 Set.finite_empty
  have h := polynomial_rings_eq_lem_6646 (ν := Fin g) hτ
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : artinGaloisDef_782 →+* ℂ := (IsAlgClosed.lift : artinGaloisDef_782 →ₐ[ℚ] ℂ)
  obtain ⟨Λ, hΛ, k⟩ := witt_subspace_iff_lem_132 h
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  have tor : SchemesCurvesNs270 e Λ (matrixDef_642 4 _) :=
    ⟨k.diff, k.ne, k.inj, k.core_arithmetic_eq_lem_19028, k.matrix_linear_exists_lem_198, fun z n n₀ m => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [← map_nsmul, hP, hΛ, witt_subspace_iff_lem_134] at m
    obtain ⟨l, hl⟩ := m
    obtain ⟨L, _, _, z, hz⟩ := key g (4 * n) (by omega) (by omega)
    obtain ⟨x, ⟨κ, -, hx⟩, -⟩ :=
      abelian_heights_eq_lem_2260 g 4 _ L z (by omega) (dvd_mul_right _ _) ((16 : ℤ) • l)
    choose y hy using fun b => PolynomialRingsNs24.matrix_linear_exists_lem_1038 e
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x b)).algHom z.i.toRatAlgHom)
    have e₁ : core_arithmetic_eq_lem_118 (4 * n) ((16 : ℤ) • l) = ((4 : ℕ) : ℝ) • a := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
      rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_zero_lem_986, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [hz, e₁, show core_arithmetic_nonempty_lem 4 _ _ = combinatoricsGraphDef_348 4 _ a from funext fun b =>
      witt_subspace_eq_lem_3402 h _ b, h.complex_analytic_eq_lem_366,
      ← eq_inv_smul_iff₀ (matrix_linear_ne_zero_lem_250 _), smul_smul, ← hP] at hx
    exact ⟨_, y, hx.trans (congrArg _ (funext fun b => (hy b).symm))⟩⟩
  obtain ⟨K, _, A, c, u, hu⟩ := matrix_linear_exists_lem_780 tor
  obtain rfl : schemesCurvesDef_674 ⟨A.X, A.grp, A.proper, A.integral⟩ = g :=
    (hu.finrank_eq_lem_102 tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := core_arithmetic_exists_lem_1310 ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.schemes_curves_eq_lem_3046 tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, U, t, w, _,
    LinearMap.toMatrix' T.symm.toLinearMap, rfl, hw, h,
    ?_, fun v => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨a, rfl⟩ := P.surjective v
  rw [← hP] at hΛ
  have e₁ : ∀ m : _ ⊕ _ → ℤ, (fromCols (diagonal fun _ => τ) 1 *ᵥ fun j => (m j : ℂ)) =
      P (wittSubspaceDef_170 (m ∘ .inl, m ∘ .inr)) := fun m => by
    rw [hP, fromCols_mulVec, one_mulVec]
    rfl
  refine (Eq.congr_left ((hT _).trans (congrArg u (?_ : _ = P a)))).trans
    ((SetLike.ext_iff.1 hu.ker _).trans ((hΛ a).trans (witt_subspace_iff_lem_134.trans ?_)))
  · rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _
  · exact ⟨fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (congrArg P hl).trans (e₁ (Sum.elim l.1 l.2)).symm⟩,
      fun ⟨m, hm⟩ => ⟨_, P.injective (hm.trans (e₁ m))⟩⟩

end CoreArithmeticNs2522

end
