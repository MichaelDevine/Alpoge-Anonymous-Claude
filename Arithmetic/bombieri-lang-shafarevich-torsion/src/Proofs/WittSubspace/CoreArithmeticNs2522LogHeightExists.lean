import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixSumMatrix
import Proofs.CoreArithmetic.CoreArithmeticNs2522MonoPart2
import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightEq
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId

namespace CoreArithmeticNs2522

open NumberField Height Matrix Module SchemesCurvesGaloisNs4 CoreArithmeticNs1168.K Polynomial Real

variable {g M H n : ℕ} {K : Type} [Field K] [NumberField K]

theorem WittSubspaceNs800.log_height_exists_lem (z : WittSubspaceNs800 g M K) (M₀ : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) :
    ∃ (y : _ → K) (κ : ℂ), matrixSumMatrixDef_10 z.Ω = κ • (z.i ∘ y) ∧ logHeight y ≤ logHeight z.y := by
  obtain ⟨x, ⟨κ, -, hκ⟩, hx⟩ := abelian_heights_eq_lem_2260 g 8 M K z M₀ h_dvd_hyp_98 0
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨j, rfl⟩ := h_dvd_hyp_98
  have j₀ : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have e : z.i (ζ ^ j ^ 2) = Complex.exp (π * Complex.I / 64) := by
    rw [map_pow, hζ, ex, ← Complex.exp_nat_mul]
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
  · have t : core_arithmetic_eq_lem_118 (ν := Fin g) (8 * j) 0 = 0 := by ext <;> simp [core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem]
    rw [Pi.smul_apply, Function.comp_apply, map_mul, map_pow, e, smul_eq_mul, mul_left_comm,
      show κ * z.i (x c) = _ from (congrFun hκ c).symm, t, ← Complex.exp_nat_mul]
    simp only [core_arithmetic_nonempty_lem, matrixDef_10, of_apply, mvpoly_poly_ideal_eq_zero_lem_10, sym, zero_add, Prod.fst_zero, Prod.snd_zero, dotProduct_zero, sub_zero,
      ex, Option.elim, one_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← tsum_mul_left, matrixSumMatrixDef_10]
    refine tsum_congr fun l => ?_
    rw [← Complex.exp_add]
    congr 1
    simp only [IsConvexMeasureExistsPred2, dotProduct_add]
    push_cast
    rw [mul_add, mul_add, add_left_comm]
    congr 1
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [artinGaloisDef_132]; push_cast; ring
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

def IsWittSubspaceLePred60 (b k : ℕ) : List (List ℤ) :=
  (fun L => L.flatMap fun l => (ArtinGaloisNs790.CoreArithmeticInjNs2.computable_eq_lem_550 b).map (· :: l))^[k] [[]]

theorem abs_mem_lem_406 {b : ℕ} {l : List ℤ} (h : ∀ a ∈ l, a.natAbs ≤ b) : l ∈ IsWittSubspaceLePred60 b l.length := by
  induction l with
  | nil => exact .head _
  | cons a l ih =>
    rw [IsWittSubspaceLePred60, List.length_cons, Function.iterate_succ_apply']
    have := h a (.head _)
    exact List.mem_flatMap.2 ⟨l, ih fun c m => h c (.tail _ m), List.mem_map.2 ⟨a, List.mem_map.2
      ⟨(a + b).toNat, List.mem_range.2 (by omega), by omega⟩, rfl⟩⟩

theorem computable_eq_lem_1242 : Computable fun H => IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1) := by
  have step : Computable fun x : (ℕ × ℕ) × List (List ℤ) =>
      x.2.flatMap fun l => (ArtinGaloisNs790.CoreArithmeticInjNs2.computable_eq_lem_550 x.1.1).map (· :: l) := by fun_prop
  have two : Computable₂ IsWittSubspaceLePred60 := ArtinGaloisNs790.LinearRecurrenceNatNs8.iterate step .snd (.const _)
  exact two.comp (by fun_prop) .succ

theorem sum_le_lem_488 (f : ℕ → ℕ) {i k : ℕ} (h : i ≤ k) : f i ≤ ((List.range (k + 1)).map f).sum :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le h)))

theorem sum_eq_lem_1556 {k : ℕ} (a : Fin k → ℤ) (x : ℂ) :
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
  refine ⟨List.ofFn fun j : Fin (H + 1) => (minpoly ℤ (d * x)).coeff j * d ^ j.1, ?_, ⟨_, List.mem_ofFn.2
    ⟨⟨_, Nat.lt_succ_of_le deg⟩, rfl⟩, by simp [(minpoly.monic int).coeff_natDegree, d₀]⟩, ?_⟩
  · refine (List.length_ofFn ▸ abs_mem_lem_406 (List.forall_mem_ofFn_iff.2 fun j => ?_) :)
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (h_diff_on_diff_hyp_44.trans hx) ((fin_place_norm_prod_le_lem φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (h_diff_on_diff_hyp_44.trans hx) _).trans (pow_le_pow_right₀ H₁ j.is_le)) (by positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have e := congrArg i (minpoly.aeval ℤ (d * x))
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le deg), Finset.sum_range, map_sum, map_zero] at e
    rw [sum_eq_lem_1556, ← e]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_pow, mul_assoc]

theorem matrix_le_lem_192 {ι : Type} [Finite ι] (y : ι → K) (c c' : ι) : mulHeight₁ (y c / y c') ≤ mulHeight y := by
  refine (mulHeight₁_div_eq_mulHeight _ _).trans_le (le_of_eq_of_le (congrArg _ ?_) (mulHeight_comp_le ![c, c'] y))
  ext j
  fin_cases j <;> rfl

theorem AbelianHeightsNs294.IsCoreArithmeticMemPred22 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : AbelianHeightsNs294 H Ω) :
    IsMatrixExistsPred240 (IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)) Ω := fun c c' => by
  obtain ⟨L, _, i, y, κ, e, hd, hy⟩ := h
  rcases eq_or_ne κ 0 with rfl | inf_place_fld_8
  · simpa [e] using witt_subspace_exists_of_finrank_lem_2 i (x := 0) hd (mulHeight₁_zero.trans_le ((one_le_mulHeight y).trans hy))
  have := witt_subspace_exists_of_finrank_lem_2 i hd ((matrix_le_lem_192 y c c').trans hy)
  simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ inf_place_fld_8, Function.comp_apply] using this

theorem coprime_exists_of_sum_lem (K : AlgClosureLoc10) [NumberField K] (n : ℕ) : ∃ S : Finset (ArtinGaloisNs2550 K),
    (∀ w ∉ S, ∀ E : CoreArithmeticNs40 w, n < E.p) ∧ ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * n.factorial := by
  have ne : Ideal.span {(n.factorial : 𝓞 K)} ≠ 0 := by simp [Nat.factorial_ne_zero]
  refine ⟨(Ideal.finite_factors ne).toFinset, fun w hw E => not_le.1 fun c => hw ?_, ?_⟩
  · refine (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 (w.asIdeal.mem_of_dvd
      (Nat.cast_dvd_cast (E.prime.out.dvd_factorial.2 c)) ((E.above _).2 ?_)))
    have : E.e (((E.p : 𝓞 K) : K) : AlgebraicNumbers) = algebraMap ℚ_[E.p] _ E.p := by simp
    rw [this, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have coeff_ne_zero_of_val_lem (w : ArtinGaloisNs2550 K) : Ideal.absNorm w.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  have hd := _root_.map_dvd Ideal.absNorm (Finset.prod_dvd_of_coprime (t := (Ideal.finite_factors ne).toFinset)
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

theorem log_height_finrank_ne_zero_lem_10 {ι : Type} [Finite ι] {y : ι → K} (h : logHeight y ≤ H) : mulHeight y ≤ (3 ^ H : ℕ) := by
  rw [← exp_log (mulHeight_pos y), ← logHeight_eq_log_mulHeight, Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le _)
  rwa [exp_one_pow, exp_le_exp]

theorem WittSubspaceNs800.witt_subspace_prop_of_log_height_finrank_lem {L : AlgClosureLoc10} [NumberField L] (z : WittSubspaceNs800 g M L) (M₀ : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M)
    (hL : finrank ℚ L ≤ H) (h : logHeight z.y ≤ H) : AbelianHeightsNs294 (3 ^ H) z.Ω :=
  have ⟨y, κ, e, hy⟩ := z.log_height_exists_lem M₀ h_dvd_hyp_98
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (Nat.lt_pow_self (by decide)).le, log_height_finrank_ne_zero_lem_10 (hy.trans h)⟩

theorem witt_subspace_prop_of_computable_lem_6 {P : ℕ → ℕ → Prop} {D : ℕ → ℕ} (hD : Computable D)
    (h : ∀ g d n, P g d → g ≤ n → d ≤ n → ∃ M ≠ 0, 8 ∣ M ∧ ∃ d', d ≤ d' ∧ CoreArithmeticNs1806 g M d' (D n) (D n)) :
    IsDiscrFinrankComputableExistsPred P := by
  have hH : Computable fun n => 3 ^ (D n * (n * n.factorial + n + 1)) := by fun_prop
  refine ⟨_, _, hH, computable_eq_lem_1242.comp hH, fun n K _ A σ U t u p hK hA good x => ?_⟩
  obtain ⟨M, M₀, h_dvd_hyp_98, d, hd, k⟩ := h _ _ n p hA hK.1
  obtain ⟨S, out, size⟩ := coprime_exists_of_sum_lem K n
  obtain ⟨L, _, z, N, Q, deg, q, q', polynomial_rings_ne_zero_of_matrix_abs_lem, ht⟩ := k K A S σ U t u hd rfl
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) x
  have low := z.witt_subspace_prop_of_log_height_finrank_lem M₀ h_dvd_hyp_98 (deg.trans (discr_abs_le_of_finrank_lem_2 hK size).1) (ht.trans (discr_abs_le_of_finrank_lem_2 hK size).2)
  exact ⟨_, N, Q, z.absDef_314, q, q', polynomial_rings_ne_zero_of_matrix_abs_lem, low, low.IsCoreArithmeticMemPred22⟩

theorem discr_finrank_le_of_computable_lem {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : IsComputableExistsPred118) (hM : Computable M)
    (hC : Computable₂ C) (h : IsWittSubspaceNeZeroPred26 M C) : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (n : ℕ) (K : AlgClosureLoc10) [NumberField K]
      (A : SchemesCurvesNs602 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ ArtinGaloisNs1088 A σ)
      (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ), finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
      (∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), n < E.p → ArtinGaloisNs3078 A w) → SchemesCurvesStruct78 (U := U) t u → MatrixLinearNs1282 Ω → N.det ≠ 0 →
      (∀ z, u (N *ᵥ z) = 0 → ∃ m : _ ⊕ Fin (dim A) → ℤ, z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
      (∀ m : _ ⊕ Fin (dim A) → ℤ, n.factorial • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
      ∃ (L : AlgClosureLoc10) (_ : NumberField L) (z : WittSubspaceNs800 (dim A) (M (dim A)) L), z.Ω = Ω ∧ finrank ℚ L ≤ H n ∧
        logHeight z.y ≤ H n := by
  obtain ⟨D, hD, p⟩ := p
  obtain ⟨E, hE, e⟩ : ∃ E : ℕ × ℕ → ℕ, Computable E ∧ ∀ n g, E (n, g) = D (g + M g + n + n.factorial) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => D (x.2 + M x.2 + x.1 + x.1.factorial)), fun _ _ => rfl⟩
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ i ≤ E x, C x.2 i ≤ B x :=
    ⟨fun x => ((List.range (E x + 1)).map (C x.2)).sum, ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_1308 (ArtinGaloisNs790.LinearRecurrenceNatNs8.map (by fun_prop)
      (hC.comp (Computable.snd.comp .fst) .snd)), fun x _ => sum_le_lem_488 _⟩
  obtain ⟨T, hT, a⟩ : ∃ T : ℕ → ℕ, Computable T ∧ ∀ n, ∀ g ≤ n, E (n, g) * B (n, g) + E (n, g) ≤ T n :=
    ⟨fun n => ((List.range (n + 1)).map fun g => E (n, g) * B (n, g) + E (n, g)).sum, by fun_prop,
      fun n _ => sum_le_lem_488 fun g => E (n, g) * B (n, g) + E (n, g)⟩
  refine ⟨fun n => T n * (n * n.factorial + n + 1), by fun_prop, fun n K _ A σ U t u Ω N hK hA good x s d k k' => ?_⟩
  obtain ⟨S, out, size⟩ := coprime_exists_of_sum_lem K n
  obtain ⟨M₀, h_dvd_hyp_98, θ⟩ := h (dim A)
  obtain ⟨L, _, z, rfl, deg, ht⟩ := p _ _ n _ _ _ M₀ h_dvd_hyp_98 n.factorial_ne_zero θ (e n _ ▸ b (n, dim A)) K A S σ U t u Ω N
    hK.1 rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) x s d k k'
  rw [← e] at deg ht
  have : 0 ≤ log |(discr K : ℝ)| := (log_intCast_nonneg _).trans_eq (log_abs _).symm
  exact ⟨L, ‹_›, z, rfl, (deg.trans (le_add_self.trans (a n _ hA))).trans (discr_abs_le_of_finrank_lem_2 hK size).1,
    (ht.trans (by gcongr; exact le_self_add.trans (a n _ hA))).trans (discr_abs_le_of_finrank_lem_2 hK size).2⟩

theorem witt_subspace_prop_of_computable_lem {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : IsComputableExistsPred118) (hM : Computable M)
    (hC : Computable₂ C) (h : IsWittSubspaceNeZeroPred26 M C) : IsDiscrFinrankMatrixExistsPred2 := by
  obtain ⟨H, hH, k⟩ := discr_finrank_le_of_computable_lem p hM hC h
  replace hH : Computable fun n => 3 ^ H n := by fun_prop
  refine ⟨_, _, hH, computable_eq_lem_1242.comp hH, fun n K _ A σ U t u Ω N a b c d e f g i => ?_⟩
  obtain ⟨L, _, z, rfl, deg, ht⟩ := k n K A σ U t u Ω N a b c d e f g i
  have low := z.witt_subspace_prop_of_log_height_finrank_lem (h _).1 (h _).2.1 deg ht
  exact ⟨low, low.IsCoreArithmeticMemPred22⟩

theorem witt_subspace_eq_lem_118 : IsComputableLePred2 := by
  refine ⟨fun h g d => ?_, fun ⟨M, D, _, hD, h⟩ => ?_, fun _ _ => witt_subspace_prop_of_computable_lem⟩
  · obtain ⟨M, M₀, h_dvd_hyp_98, k⟩ := h g
    obtain ⟨D, A, k⟩ := k d
    exact witt_subspace_prop_of_computable_lem_6 (.const (D + A)) fun _ _ _ p _ _ =>
      ⟨M, M₀, h_dvd_hyp_98, d, p.2, p.1 ▸ k.mono le_self_add le_add_self⟩
  refine witt_subspace_prop_of_computable_lem_6 (D := fun n => ((List.range (n + 1)).map (D · n)).sum) (ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_1308 (ArtinGaloisNs790.LinearRecurrenceNatNs8.map
    (by fun_prop) (hD.comp .snd .fst))) fun g d n _ hg hd => ⟨_, (h g).1, (h g).2.1, n, hd, ?_⟩
  exact ((h g).2.2 n).mono (sum_le_lem_488 (D · n) hg) (sum_le_lem_488 (D · n) hg)

end CoreArithmeticNs2522
