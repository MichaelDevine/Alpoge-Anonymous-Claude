import Mathlib
import Proofs.PolynomialRings.CoreArithmeticNs1418PolynomialRings1176
import Proofs.ConvexMeasure.ConvexMeasureNs2090DerivEqDiff
import Proofs.MatrixLinear.MatrixLinearNs2344CardAbsExists
import Proofs.CoreArithmetic.CoreArithmeticNs116CoreArithmetic3652Part2

set_option autoImplicit false

namespace CoreArithmeticNs1418.ConvexMeasureNs2090

open MatrixLinearNs610.K MatrixLinearNs610.K.CoreArithmeticNs1292 MatrixLinearNs610.K.CombinatoricsGraphNs926 MatrixLinearNs610.K.MatrixLinearNs2240 MatrixLinearNs610.K.CoreArithmeticNs2598 MatrixLinearNs610.K.MatrixLinearNs2344 Set Module Function
open MatrixLinearNs2726 (CoreArithmeticNs2252 W pull matrix_eq_lem_36 CoreArithmeticNs3798 IsMatrixLinearMemPred44 Chain2)

variable {I κ : Type} {n d : ℕ} {L : List (CoreArithmeticNs2252 I)}

theorem matrix_linear_iff_lem_616 {e : Fin n × I ↪ κ} {f : CoreArithmeticNs2252 κ} : f ∈ core_arithmetic_eq_of_prime_lem_4 e L ↔ ∃ i, ∃ h ∈ L, pull (fun j => e (i, j)) h = f := by
  simp [core_arithmetic_eq_of_prime_lem_4]

theorem matrix_linear_eq_lem_9704 (e : Fin n × I ↪ κ) (i : Fin n) {f : CoreArithmeticNs2252 I} (h : f ∈ W L ^ d) :
    MatrixLinearNs2040 (absDef_460 (core_arithmetic_eq_of_prime_lem_4 e L)) d fun x => f (x ∘ fun j => e (i, j)) :=
  combinatorics_graph_eq_lem_1116 (C := absDef_460 L) (D := absDef_460 (core_arithmetic_eq_of_prime_lem_4 e L)) _ (fun _ _ => trivial) (by
    rintro _ (⟨j, rfl⟩ | u)
    exacts [Or.inl ⟨e (i, j), rfl⟩, Or.inr (matrix_linear_iff_lem_616.2 ⟨i, _, u, rfl⟩)]) (matrix_linear_mem_lem_756 d f h)

theorem matrix_linear_mem_lem_2038 {L' : List (CoreArithmeticNs2252 I)} (h : ∀ u ∈ L, u ∈ L') {f : CoreArithmeticNs2252 I} (hf : f ∈ W L ^ d) : f ∈ W L' ^ d :=
  submodule_abs_mem_lem_2 (core_arithmetic_prop_lem_2896 (C := absDef_460 L) (C' := absDef_460 L') subset_rfl (union_subset_union_right _ h) (matrix_linear_mem_lem_756 d f hf))

theorem matrix_linear_iff_lem_864 {f : polynomialRingsDef_1176 I} : CoreArithmeticNs2090 L d f ↔ IsCoreArithmeticEqPred2632 (absDef_460 L) d f :=
  ⟨fun h => (matrix_linear_iff_lem_216 d f).2 ⟨matrix_linear_mem_lem_756 d _ h.1, matrix_linear_mem_lem_756 d _ h.2⟩,
    fun h => ((matrix_linear_iff_lem_216 d f).1 h).imp submodule_abs_mem_lem_2 submodule_abs_mem_lem_2⟩

theorem matrix_linear_eq_lem_13096 (e : Fin n × I ↪ κ) (i : Fin n) {f : polynomialRingsDef_1176 I} (h : CoreArithmeticNs2090 L d f) :
    IsCoreArithmeticEqPred2632 (absDef_460 (core_arithmetic_eq_of_prime_lem_4 e L)) d fun x => f (x ∘ fun j => e (i, j)) := (matrix_linear_iff_lem_216 d _).2 ⟨matrix_linear_eq_lem_9704 e i h.1, matrix_linear_eq_lem_9704 e i h.2⟩

variable [Fintype I] [Fintype κ]

theorem matrix_linear_eq_lem_3280 (L : List (CoreArithmeticNs2252 κ)) (l : (κ → ℝ) →L[ℝ] ℝ) : MatrixLinearNs2040 (absDef_460 L) 1 l :=
  convex_measure_eq_lem_2312 (C := absDef_460 L) (F := id) (fun i => .gen (Or.inl ⟨i, rfl⟩)) l

theorem abs_mem_lem_68 {L : List (CoreArithmeticNs2252 κ)} (h : ∀ f ∈ L, CoreArithmeticNs3798 f) : Smooth2 (absDef_460 L) := ⟨isOpen_univ, by
  rintro g (⟨i, rfl⟩ | hg)
  exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (h g hg 1).contDiffOn]⟩

theorem matrix_linear_mem_lem_2400 (e : Fin n × I ↪ κ) (h : ∀ f ∈ L, CoreArithmeticNs3798 f) : ∀ f ∈ core_arithmetic_eq_of_prime_lem_4 e L, CoreArithmeticNs3798 f := fun f hf k => by
  obtain ⟨i, g, hg, rfl⟩ := matrix_linear_iff_lem_616.1 hf
  exact (h g hg k).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)

theorem deriv_eq_lem_270 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (I → ℝ) → V} (h : ContDiff ℝ 1 f) (ε : I → κ)
    (x ζ : κ → ℝ) : fderiv ℝ (fun x => f (x ∘ ε)) x ζ = fderiv ℝ f (x ∘ ε) (ζ ∘ ε) := by
  rw [HasFDerivAt.fderiv (f := fun x => f (x ∘ ε)) ((h.differentiable one_ne_zero _).hasFDerivAt.comp x
    (ContinuousLinearMap.pi fun j => (.proj (ε j) : (κ → ℝ) →L[ℝ] ℝ)).hasFDerivAt)]
  rfl

variable [DecidableEq I] [DecidableEq κ]

theorem sum_eq_lem_1058 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : (I → ℝ) →L[ℝ] V) (η : I → ℝ) :
    l η = ∑ k, η k • l (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' η]
  simp only [map_sum, map_smul]

theorem matrix_linear_eq_lem_6120 (e : Fin n × I ↪ κ) (h : IsMatrixLinearMemPred44 d L) : IsMatrixLinearMemPred44 d (core_arithmetic_eq_of_prime_lem_4 e L) := fun f hf =>
  ⟨matrix_linear_mem_lem_2400 e (fun g hg => (h g hg).1) f hf, fun j => by
    obtain ⟨i, g, hg, rfl⟩ := matrix_linear_iff_lem_616.1 hf
    exact submodule_abs_mem_lem_2 (.congr (fun x _ => (deriv_eq_lem_270 ((h g hg).1 1) _ x _).trans (sum_eq_lem_1058 _ _))
      (sum_mem_lem_332 Finset.univ fun k => matrix_linear_eq_lem_13268 (matrix_linear_eq_lem_9704 e i ((h g hg).2 k)) _))⟩

theorem cont_deriv_abs_eq_lem (h : IsMatrixLinearMemPred44 d L) (h2 : 2 ≤ d) : MatrixLinearNs2216 (absDef_460 L) d fun _ => ContinuousLinearMap.id ℝ _ := by
  refine ⟨abs_mem_lem_68 fun g hg => (h g hg).1, fun _ _ => bijective_id, ?_, ?_, fun x _ ζ u => ?_⟩
  · rintro _ (⟨i, rfl⟩ | hg) e
    · exact .congr (fun x _ => by rw [(hasFDerivAt_apply i x).fderiv]; rfl) (.mono d.zero_le (.const (e i)))
    · exact .congr (fun x _ => sum_eq_lem_1058 _ e) (sum_mem_lem_332 Finset.univ fun k => matrix_linear_eq_lem_13268 (matrix_linear_mem_lem_756 d _ ((h _ hg).2 k)) _)
  · obtain ⟨ρ, a, b⟩ := (cont_eq_lem_298 (Y := I → ℝ) h2).matrix_linear_prop_lem_1924
    obtain ⟨f, u, v⟩ := combinatorics_graph_exists_lem_350 (C := absDef_460 L) id 1 (by rintro _ ⟨l, rfl⟩; exact ⟨l, matrix_linear_eq_lem_3280 L l, fun _ _ => rfl⟩) a
    exact ⟨ρ, .congr v (one_mul d ▸ u), b⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 u
    exact ⟨_, Or.inl ⟨i, rfl⟩, by rw [(hasFDerivAt_apply i x).fderiv]; exact hi⟩

omit [DecidableEq κ] in
theorem deriv_inj_iff_lem {L : List (CoreArithmeticNs2252 κ)} (hL : Smooth2 (absDef_460 L)) {H : κ → CoreArithmeticNs2252 κ} (h : ∀ i, MatrixLinearNs2040 (absDef_460 L) d (H i)) (p : κ → ℝ) :
    MatrixLinearNs2726.MatrixLinearNs2330 H p ↔ Injective (fderiv ℝ (fun x i => H i x) p) := by
  rw [fderiv_pi fun i => diff_prop_lem_30 hL (h i) (mem_univ p), injective_iff_map_eq_zero]
  exact forall_congr' fun ζ => imp_congr_left funext_iff.symm

theorem matrix_linear_eq_lem_3104 {c b S : ℕ} (h : CardStruct90 L c b) (hL : ∀ f ∈ L, CoreArithmeticNs3798 f) (e : Fin n × I ↪ κ) (h1 : b ≤ S) (h2 : n ≤ S) :
    IsFinrankLePred52 (absDef_460 (core_arithmetic_eq_of_prime_lem_4 e L)) fun M => MatrixLinearNs2726.absDef_436 c (max M S) := by
  intro M V _ _ _ hM
  let g := (Module.finBasis ℝ V).equivFunL
  let φ := ((ContinuousLinearEquiv.refl ℝ (κ → ℝ)).prodCongr g).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ κ (Fin (finrank ℝ V)) fun _ => ℝ).symm
  have matrix_linear_le_lem_2338 := abs_mem_lem_68 (matrix_linear_mem_lem_2400 (e.trans (Embedding.inl (β := Fin (finrank ℝ V)))) hL)
  refine combinatorics_graph_prop_of_diff_deriv_lem φ 1 M _ matrix_linear_le_lem_2338 (isOpen_univ.prod isOpen_univ) (fun _ _ => trivial) φ.injective.injOn
    (fun y _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact φ.bijective⟩) ?_ fun V' _ _ _ F hF Z IsConvexMeasureExistsPred82 => ?_
  · rintro _ (⟨_, ⟨i, rfl⟩ | u, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, .gen (Or.inl ⟨.inl i, rfl⟩), fun _ _ => rfl⟩
    · obtain ⟨i, f, hf, rfl⟩ := matrix_linear_iff_lem_616.1 u
      exact ⟨_, .gen (Or.inr (matrix_linear_iff_lem_616.2 ⟨i, f, hf, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, matrix_linear_eq_lem_3280 _ ((l.comp (.snd ℝ _ _)).comp φ.symm.toContinuousLinearMap), fun y _ =>
        congrArg (fun p : _ × V => l p.2) (φ.symm_apply_apply y).symm⟩
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact Nat.zero_le _
  obtain ⟨u⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap (IsConvexMeasureExistsPred82 z hz).2.2).finrank_eq.symm
  have pu := fun i => hF ((ContinuousLinearMap.proj (φ := fun _ => ℝ) i).comp u.toContinuousLinearMap)
  refine h _ n _ (max M S) (fun i x => u (F x) i) Z (le_max_of_le_right h1) (le_max_of_le_left (by simpa using hM))
    (le_max_of_le_right h2) (fun i => submodule_abs_mem_lem_2 ((pu i).mono (by omega))) fun p hp =>
      ⟨fun i => by rw [(IsConvexMeasureExistsPred82 p hp).2.1, map_zero]; rfl, (deriv_inj_iff_lem matrix_linear_le_lem_2338 pu p).2 ?_⟩
  show Injective (fderiv ℝ (u ∘ F) p)
  rw [u.comp_fderiv]
  exact u.injective.comp (IsConvexMeasureExistsPred82 p hp).2.2.1

theorem abs_le_lem_734 {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : MatrixLinearNs2726.absDef_436 a x ≤ MatrixLinearNs2726.absDef_436 b y := (MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.2.2 a b x y).2.1 h h'
theorem witt_subspace_eq_lem_1726 (a b x : ℕ) : MatrixLinearNs2726.absDef_436 a (MatrixLinearNs2726.absDef_436 b x) = MatrixLinearNs2726.absDef_436 (a + b) x := (MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.2.2 a b x x).1
theorem matrix_linear_le_lem_512 {x : ℕ} (h : 16 ≤ x) : x ^ 4 ≤ 2 ^ x := (MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.2.2 0 0 x x).2.2 h

theorem matrix_linear_eq_lem_244 : PolynomialRingsStruct140 := by
  intro I _ _ L b hb hl hL κ _ _ n e S H P h1 h2 h3 hH hP
  have a := matrix_linear_le_lem_512 (hb.trans h1)
  have c : ∀ T : List (Fin n), Chain2 b (T.flatMap fun i => L.map (pull fun j => e (i, j))) := fun T => by
    induction T with
    | nil => trivial
    | cons i T ih => exact ((MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.1 κ _ b 0).2.2.2.2.2.2.1
        (((MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.1 I L b 0).2.2.2.2.2.2.1 hL).2.2.2 κ _)).2.2.1 _ ih
  have l : (core_arithmetic_eq_of_prime_lem_4 e L).length ≤ S * S := by simpa [core_arithmetic_eq_of_prime_lem_4] using Nat.mul_le_mul h3 (hl.trans h1)
  have s : S * S + S ≤ S ^ 4 := by nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  exact (MatrixLinearNs2726.CoreArithmeticNs116.core_arithmetic_eq_lem_2052.1 κ (2 ^ S) (core_arithmetic_eq_of_prime_lem_4 e L) H P ⟨by omega, by omega, ((MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.1 κ _ b 0).2.2.2.2.2.2.1 (c _)).2.1 _
    (by omega)⟩ (fun i => submodule_abs_mem_lem_28 _ (by omega) (hH i)) hP).trans_eq (witt_subspace_eq_lem_1726 3 1 S)

theorem card_iff_lem_20 : IsFinrankPrimeValExistsPred := by
  intro I _ _ L c b hb hc hL h
  refine ⟨⟨fun {κ} _ _ S L₁ => b ≤ S ∧ Fintype.card κ ≤ S ∧ ∃ n ≤ S, ∃ e : Fin n × I ↪ κ, ∀ f, f ∈ L₁ ↔ f ∈ core_arithmetic_eq_of_prime_lem_4 e L,
    hc, ?_⟩, fun κ _ _ e S h1 h2 => ⟨h1, h2, 1, by omega, (Equiv.uniqueProd I (Fin 1)).toEmbedding.trans e,
      fun f => by simp [matrix_linear_iff_lem_616]⟩⟩
  rintro κ _ _ S L₁ ⟨h1, h2, n, h3, e, he⟩
  refine ⟨by omega, h2, fun f hf => (matrix_linear_eq_lem_6120 e hL f ((he f).1 hf)).imp_right fun u j =>
    submodule_abs_mem_lem_28 _ h1 (matrix_linear_mem_lem_2038 (fun g hg => (he g).2 hg) (u j)), fun S' u => ⟨by omega, by omega, n, by omega, e, he⟩,
    ⟨by omega, by simp only [Fintype.card_option, Fintype.card_sum]; omega, n + n, by omega,
      (((finSumFinEquiv.symm.prodCongr (Equiv.refl I)).trans (Equiv.sumProdDistrib _ _ _)).toEmbedding.trans
        (e.sumMap e)).trans Embedding.some, fun f => ?_⟩,
    fun H P hH => h κ n e S H P h1 h2 h3 fun i => matrix_linear_mem_lem_2038 (fun g hg => (he g).1 hg) (hH i)⟩
  simp only [List.mem_append, List.mem_map, he, matrix_linear_iff_lem_616]
  rw [finSumFinEquiv.surjective.exists, Sum.exists]
  simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply]
  exact or_congr ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩
    ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩

theorem deriv_eq_lem_652 (l : ℂ →L[ℝ] ℝ) {f : polynomialRingsDef_1176 I} (h : IsPolynomialRingsEqPred1404 f) (j : I) : matrix_eq_lem_36 j (fun x => l (f x)) = fun x => l (derivDef_70 j f x) :=
  funext fun x => by
    rw [matrix_eq_lem_36, HasFDerivAt.fderiv (f := fun x => l (f x))
      (l.hasFDerivAt.comp x ((h 1).differentiable (by simp) x).hasFDerivAt)]; rfl

theorem matrix_linear_eq_lem_9220 : NormStruct40 := by
  intro I _ _ L D D' f f'
  have IsAbelianHeightsLePred24 : ∀ (d : ℕ) (z : ℂ), CoreArithmeticNs2090 L d fun _ => z := fun d z => matrix_linear_iff_lem_864.2 fun l => .mono d.zero_le (.const _)
  have mono : ∀ {d d' g}, CoreArithmeticNs2090 L d g → d ≤ d' → CoreArithmeticNs2090 L d' g := fun h u => h.imp (submodule_abs_mem_lem_28 L u) (submodule_abs_mem_lem_28 L u)
  have add : ∀ {d g g'}, CoreArithmeticNs2090 L d g → CoreArithmeticNs2090 L d g' → CoreArithmeticNs2090 L d (g + g') := fun h u => ⟨add_mem h.1 u.1, add_mem h.2 u.2⟩
  have mul : ∀ {d d' g g'}, CoreArithmeticNs2090 L d g → CoreArithmeticNs2090 L d' g' → CoreArithmeticNs2090 L (d + d') (g * g') := fun h u =>
    matrix_linear_iff_lem_864.2 ((matrix_linear_eq_lem_2720 _ _).2.2.2.2.2.2 _ _ _ _ (matrix_linear_iff_lem_864.1 h) (matrix_linear_iff_lem_864.1 u))
  refine ⟨IsAbelianHeightsLePred24 D, fun u hu => ⟨hu, zero_mem _⟩, fun h => ⟨mono h, add h, mul h, ?_, fun L' u => h.imp (matrix_linear_mem_lem_2038 u) (matrix_linear_mem_lem_2038 u),
    fun α hα => ?_⟩, fun ν F P hF hP => ?_, fun ν _ F => ?_⟩
  · rw [two_mul, pow_add, funext fun x => Complex.sq_norm (f x)]
    exact add_mem (Submodule.mul_mem_mul h.1 h.1) (Submodule.mul_mem_mul h.2 h.2)
  · have a := ((MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.1 I L α D).2.2.2.2.2.2.2 hα).1
    have s : IsPolynomialRingsEqPred1404 f := fun k => Complex.equivRealProdCLM.comp_contDiff_iff.1 (((a _ h.1).1 k).prodMk ((a _ h.2).1 k))
    exact ⟨s, fun j => ⟨deriv_eq_lem_652 Complex.reCLM s j ▸ (a _ h.1).2 j, deriv_eq_lem_652 Complex.imCLM s j ▸ (a _ h.2).2 j⟩⟩
  · classical
    have tensorPower : ∀ a k, CoreArithmeticNs2090 L (k * D) (F a ^ k) := fun a k => by
      induction k with
      | zero => exact IsAbelianHeightsLePred24 _ 1
      | succ k ih => rw [pow_succ, add_one_mul]; exact mul ih (hF a)
    have pr : ∀ (s : Finset ν) (m : ν →₀ ℕ), CoreArithmeticNs2090 L ((∑ a ∈ s, m a) * D) (∏ a ∈ s, F a ^ m a) := fun s m => by
      induction s using Finset.induction_on with
      | empty => exact IsAbelianHeightsLePred24 _ 1
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, add_mul]; exact mul (tensorPower a _) ih
    rw [show (fun x => MvPolynomial.eval (fun a => F a x) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) *
      ∏ a ∈ m.support, F a ^ m a from funext fun x => by simp [MvPolynomial.eval_eq]]
    exact Finset.sum_induction _ _ (fun _ _ => add) (IsAbelianHeightsLePred24 _ 0) fun m hm => mono (mul (IsAbelianHeightsLePred24 0 _) (pr _ m))
      ((zero_add _).le.trans (Nat.mul_le_mul_right D ((MvPolynomial.le_totalDegree hm).trans hP)))
  obtain ⟨L', hL⟩ : ∃ L' : List (CoreArithmeticNs2252 I), ∀ g, g ∈ L' ↔ g ∈ L ∨ ∃ a, g = (fun x => (F a x).re) ∨ g = fun x => (F a x).im :=
    ⟨L ++ Finset.univ.toList.flatMap fun a => [fun x => (F a x).re, fun x => (F a x).im], fun g => by simp⟩
  have sub := fun u (h : u ∈ L) => (hL u).2 (Or.inl h)
  refine ⟨L', fun g => (hL g).1, sub, fun a => ⟨submodule_abs_mem_lem_2 (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inl rfl⟩)))),
    submodule_abs_mem_lem_2 (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inr rfl⟩))))⟩, fun h hF g hg => ?_⟩
  rcases (hL g).1 hg with u | ⟨a, rfl | rfl⟩
  · exact (h g u).imp_right fun v j => matrix_linear_mem_lem_2038 sub (v j)
  · exact ⟨fun k => Complex.reCLM.contDiff.comp ((hF a).1 k), fun j => (deriv_eq_lem_652 Complex.reCLM (hF a).1 j).symm ▸ ((hF a).2 j).1⟩
  · exact ⟨fun k => Complex.imCLM.contDiff.comp ((hF a).1 k), fun j => (deriv_eq_lem_652 Complex.imCLM (hF a).1 j).symm ▸ ((hF a).2 j).2⟩

end CoreArithmeticNs1418.ConvexMeasureNs2090
