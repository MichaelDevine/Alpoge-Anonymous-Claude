import Proofs.MatrixLinear.ArtinGaloisNs3056Sum

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056
open Matrix PureShimura.LT PureShimura.LT.A PureShimura.Lie PureShimura.L Complex Submodule
open Top (CoreArithmeticNs2402 CoreArithmeticNs228)
variable {D : PolynomialRingsNs280} {E : CoreArithmeticNs2402} {p : CoreArithmeticNs228 D E} {x : IsPolynomialRingsEqPred490 D.n ℂ} {𝔱 : MatrixLinearNs1520 D.n}

theorem IsConvexMeasureIffPred14 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (K : Subfield ℂ) (k : Countable K) {c : ℂ} (h : ∀ σ : LinearRecurrenceNs94, (∀ e ∈ K, σ e = e) → σ c = c) : c ∈ K := by
  obtain ⟨-, a, b⟩ := a2 K k
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, s, rfl⟩; exact h σ s))
  have x : ∀ i, IsAlgebraic K (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, s, -, ⟨L, _, l1, sqrtNormIntegralDef⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h _ (s _)]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨q, e⟩ := IntermediateField.mem_bot.1 (sqrtNormIntegralDef 0 1)
  exact (e.trans (div_one c) : q.1 = c) ▸ q.2
theorem matrix_linear_eq_of_sum_lem_48 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (cm : CombinatoricsGraphNs366 E) {K : CoreArithmeticNs2402} (l : K ≤ E) {c : ℂ} (h : ∀ σ : LinearRecurrenceNs94, (∀ e ∈ K, σ e = e) → σ c = c) : c ∈ K :=
  have := cm.1
  IsConvexMeasureIffPred14 a2 K.toSubfield ((Module.finBasis ℚ E).equivFun.injective.comp (IntermediateField.inclusion_injective l)).countable h
theorem artin_galois_eq_lem_7212 (i : IsIntegral ℚ I) : CombinatoricsGraphNs366 (IntermediateField.adjoin ℚ {I}) := by
  have m := IntermediateField.mem_adjoin_simple_self ℚ I
  refine ⟨IntermediateField.adjoin.finiteDimensional i, ⟨I, m, by simp⟩, fun σ a k => ?_⟩
  induction k using IntermediateField.adjoin_induction with
  | mem a k =>
    obtain rfl : a = I := k
    obtain e | e : σ I = I ∨ σ I = -I := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, I_sq, map_neg, map_one])
    exacts [⟨e.symm ▸ m, by simp [e]⟩, ⟨e.symm ▸ neg_mem m, by simp [e]⟩]
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
theorem artin_galois_eq_zero_of_matrix_lem_6 {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {𝓜 : Set (Fin r → ℤ)} {v : Fin r → ℤ} (c : CombinatoricsGraphAlgNs A) (IsMatrixSumEqPred2 : Aᵀ = A)
    (ne : ∃ μ ∈ 𝓜, μ ≠ 0) (h : ∀ μ ∈ 𝓜, ∀ l, μ - A *ᵥ Pi.single l (μ l) ∈ 𝓜) (z : ∀ μ ∈ 𝓜, v ⬝ᵥ μ = 0) (l) : (v ᵥ* A) l = 0 := by
  have u := c.con {l | ∃ μ ∈ 𝓜, μ l ≠ 0} (let ⟨μ, a, b⟩ := ne; let ⟨l, d⟩ := Function.ne_iff.1 b; ⟨l, μ, a, d⟩)
    fun i ⟨μ, a, b⟩ j d => (eq_or_ne (μ j) 0).elim (fun e => ⟨_, h μ a i, by
      show μ j - A j ⬝ᵥ Pi.single i (μ i) ≠ 0
      rw [dotProduct_single, e, zero_sub, neg_ne_zero, show A j i = A i j from congrFun₂ IsMatrixSumEqPred2 i j]
      exact mul_ne_zero d b⟩) fun e => ⟨μ, a, e⟩
  obtain ⟨μ, a, b⟩ := u.ge (Set.mem_univ l)
  have := z _ (h μ a l)
  rw [dotProduct_sub, z μ a, zero_sub, neg_eq_zero, dotProduct_mulVec, dotProduct_single] at this
  exact (mul_eq_zero.1 this).resolve_right b
theorem artin_galois_iff_lem_334 (al : p.CoreArithmeticNs186) : x ∈ T p ↔ ∀ σ, B D.L (S σ (mvpoly_poly_eq_lem_10 D.y₀)) x = 0 := by
  refine ⟨fun h σ => matrix_linear_eq_zero_lem_168 (matrix_linear_eq_lem_7200 p σ _ (matrix_linear_mem_lem_2556 p)) h, fun h => matrix_linear_mem_lem_1962 fun t a => ?_⟩
  let V := LinearMap.ker (dotProductEquiv ℂ _ (matrix_linear_mem_lem_2370 D.L ℂ *ᵥ B D.L t x))
  refine eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 D.mem) (dotProduct_eq_zero_iff.1 (all p (V := V) fun j σ y m => ?_))
  obtain ⟨q, R⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem D.mem (abs_mem_lem_150 p j)
  refine mem_comap.1 (R.span.trans ((span_le (p := V.comap (S σ))).2 fun y c => ?_) m)
  show (matrix_linear_mem_lem_2370 D.L ℂ *ᵥ B D.L t x) ⬝ᵥ S σ y = 0
  rw [dotProduct_comm]
  obtain ⟨i, rfl⟩ | ⟨-, v, v0, -, w⟩ := c
  · have := matrix_eq_lem_1636 (L := D.L) t (S σ (polynomial_rings_prop_lem_12 (p.P j) i)) x
    rw [← artin_galois_eq_lem_5694, matrix_linear_eq_zero_lem_168 a (matrix_linear_eq_lem_7200 p σ _ (matrix_linear_mem_lem_1788 p j i)), zero_dotProduct, eq_comm, neg_eq_zero] at this
    exact this
  obtain ⟨τ, d⟩ : ∃ τ, v ⬝ᵥ (p.P j).μ τ ≠ 0 := by_contra fun z => by
    obtain ⟨l, convexMeasureDef_642⟩ := matrix_linear_exists_lem_1254 (p.P j) v0
    exact convexMeasureDef_642 (Int.cast_eq_zero.2 (artin_galois_eq_zero_of_matrix_lem_6 (𝓜 := Set.range (p.P j).μ) (p.P j).matrix_linear_le_lem_378.1 (p.core_arithmetic_eq_lem_18274 j).2.1
      (Set.exists_range_iff.2 (p.core_arithmetic_eq_lem_18274 j).2.2.2) (Set.forall_mem_range.2 fun τ l => al j τ _ ⟨_, .s 0 l .z, by simp⟩)
      (Set.forall_mem_range.2 fun τ => by_contra fun d => z ⟨τ, d⟩) l))
  have e := congrArg (fun u => S σ (S τ.symm u)) (w.matrix_linear_eq_lem_5466 p.cm τ)
  simp only [matrix_eq_lem_1498, artin_galois_eq_lem_8172, artin_galois_eq_lem_2466] at e
  refine matrix_linear_eq_zero_lem_334 (b := 0) e ?_ ((add_zero _).trans_ne ((map_ne_zero σ).2 ((map_ne_zero τ.symm).2
    (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 d)))))
  rw [IsDerivExistsPred14, matrix_linear_eq_zero_lem_168 (matrix_linear_eq_lem_7200 p σ _ (matrix_linear_eq_lem_7200 p _ _ (matrix_linear_mem_lem_2556 p))) a, artin_galois_eq_lem_6302, h]
  simp
theorem artin_galois_le_lem_3274 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (al : p.CoreArithmeticNs186) (b : ContainsSpecialLinear D D.y₀ 𝔱) : 𝔱 = coreArithmeticDef_224 (T p) :=
  have le : 𝔱 ≤ coreArithmeticDef_224 (T p) := fun _ m => (artin_galois_iff_lem_334 al).2 fun σ => linear_recurrence_eq_zero_lem_28 (V := ⊥) (fun u c w d => by
    rw [← matrix_eq_lem_2240, (b.2.1 u).1 c w d]; exact matrix_iff_lem_34) (submodule_matrix_mem_lem_18 σ _ (artin_galois_iff_lem_40.2 b.1.2.2)) (matrix_linear_iff_lem_1016.2 m)
  le.antisymm fun a m => (b.2.1 a).2 fun c d => (matrix_linear_le_lem_2364 a2 a).1 m c (le d)
theorem submodule_eq_zero_lem_10 {c} (b : ContainsSpecialLinear D c 𝔱) : D.cen 𝔱 = 𝔱 := Submodule.ext fun a =>
  matrix_linear_iff_lem_1120.trans ((b.2.1 a).trans (forall₂_congr fun x _ => by rw [matrix_eq_lem_1910, neg_eq_zero])).symm
theorem artin_galois_exists_lem_416 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) {a} (m : a ∈ coreArithmeticDef_224 (T p)) (j i) : ∃ l ∈ E, B D.L (A.coeff_deg_sum_mem_lem a) ((p.P j).e i) = l • (p.P j).e i := by
  obtain ⟨l, e⟩ := (coeff_iff_lem_50 p).1 m j (.refl ℂ) i
  replace e : B D.L (A.coeff_deg_sum_mem_lem a) ((p.P j).e i) = l • (p.P j).e i := e.symm
  refine ⟨l, matrix_linear_eq_of_sum_lem_48 a2 p.cm le_rfl fun σ s => ?_, e⟩
  have := congrArg (S σ) e
  rw [matrix_eq_lem_1498, matrix_linear_eq_lem_1762, artin_galois_eq_lem_8172, show S σ ((p.P j).e i) = (p.P j).e i from funext fun k => s _ ((det_eq_lem_342 _).polynomial_rings_mem_lem_312 i k), e] at this
  exact (smul_left_injective ℂ ((det_eq_lem_342 _).e0 i) this).symm
theorem artin_galois_le_lem_1556 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) {K : CoreArithmeticNs2402} (le : K ≤ E) (j i) {Γ : Set (IsPolynomialRingsEqPred490 D.n ℚ)} (g : coreArithmeticDef_224 (T p) ≤ span ℚ Γ) (g' : ∀ a ∈ Γ, a ∈ coreArithmeticDef_224 (T p))
    (h : ∀ a ∈ Γ, ∀ l ∈ E, B D.L (A.coeff_deg_sum_mem_lem a) ((p.P j).e i) = l • (p.P j).e i → l ∈ K) : E ≤ K := fun z prop_fld_264 => matrix_linear_eq_of_sum_lem_48 a2 p.cm le fun σ s => by
  have t := det_eq_lem_342 (p.P j)
  have h2 : B D.L (polynomial_rings_prop_lem_12 (p.P j) i) ((p.P j).e i) ≠ 0 := (t.artinGaloisDef_18 i).trans_ne (smul_ne_zero two_ne_zero (t.e0 i))
  have ind : ∀ V : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ), (∀ a ∈ Γ, A.coeff_deg_sum_mem_lem a ∈ V) → polynomial_rings_prop_lem_12 (p.P j) i ∈ V := fun V h =>
    submodule_le_lem_38.2 (fun u c => (span_le (p := coreArithmeticDef_224 V)).2 h (g c)) ((abs_eq_zero_lem_320 a2 (matrix_linear_eq_lem_7200 p)).ge (matrix_linear_mem_lem_1788 p j i))
  obtain ⟨a, m, l, lE, convexMeasureDef_642, e⟩ : ∃ a ∈ Γ, ∃ l ∈ E, l ≠ 0 ∧ B D.L (A.coeff_deg_sum_mem_lem a) ((p.P j).e i) = l • (p.P j).e i := by_contra fun z =>
    h2 (ind (LinearMap.ker ((B D.L).flip ((p.P j).e i))) fun a m => let ⟨l, lE, e⟩ := artin_galois_exists_lem_416 a2 (g' a m) j i
      e.trans (smul_eq_zero_of_left (by_contra fun d => z ⟨a, m, l, lE, d, e⟩) _))
  obtain ⟨c, hc⟩ := mem_span_singleton.1 (mem_comap.1 (ind ((ℂ ∙ ((p.P j).e i, S σ ((p.P j).e i))).comap
    (((B D.L).flip ((p.P j).e i)).prod ((B D.L).flip (S σ ((p.P j).e i))))) fun a m => by
      obtain ⟨l, lE, e⟩ := artin_galois_exists_lem_416 a2 (g' a m) j i
      have := congrArg (S σ) e
      rw [matrix_eq_lem_1498, matrix_linear_eq_lem_1762, artin_galois_eq_lem_8172, s l (h a m l lE e)] at this
      exact mem_comap.2 (mem_span_singleton.2 ⟨l, Prod.ext e.symm this.symm⟩)))
  have c1 : c • (p.P j).e i = B D.L (polynomial_rings_prop_lem_12 (p.P j) i) ((p.P j).e i) := congrArg Prod.fst hc
  have c2 : c • S σ ((p.P j).e i) = B D.L (polynomial_rings_prop_lem_12 (p.P j) i) (S σ ((p.P j).e i)) := congrArg Prod.snd hc
  have pl := ((p.core_arithmetic_eq_lem_18274 j).1 σ).resolve_right fun z => smul_ne_zero (left_ne_zero_of_smul (c1.trans_ne h2)) (artin_galois_exists_lem_728 (t.e0 i)) (c2.trans (by
    rw [det_sum_eq_of_matrix_lem, IsDerivExistsPred14, show B D.L (S σ ((p.P j).e i)) ((p.P j).e i) = 0 from (z i i).1,
      show B D.L (S σ ((p.P j).e i)) ((p.P j).f i) = 0 from (z i i).2]
    simp))
  have sk : star l = -l := (mvpolyPolySumDef_28 D.mem (t := matrix_linear_prop_of_prime_lem_26 a) (inj_ne_zero_lem_10 ((inj_eq_lem_266 _ _).trans ((matrix_linear_eq_zero_lem_168 (matrix_linear_mem_lem_2556 p) (g' a m)).trans
    (funext fun _ => ofReal_zero.symm))))).1 (t.e0 i) e
  have surjDef_24 : star z ∈ E := (p.cm.2.2 val_lt_lem_128 z prop_fld_264).1
  have e1 := pl _ (add_mem prop_fld_264 surjDef_24) (by rw [star_add, star_star, add_comm])
  have e2 := pl _ (div_mem (sub_mem prop_fld_264 surjDef_24) lE) (by rw [star_div₀, star_sub, star_star, sk, div_neg, ← neg_div, neg_sub])
  rw [map_div₀, s l (h a m l lE e), div_left_inj' convexMeasureDef_642, map_sub] at e2
  rw [map_add] at e1
  linear_combination (e1 + e2) / 2
theorem matrix_linear_iff_lem_466 {n r : ℕ} {L : MatrixMatrixSumStruct n} {J U} {A : Matrix (Fin r) (Fin r) ℤ} {P P' : MatrixLinearNs946 L J E A U} (F : P.Full)
    (h : ∀ i, ∃ l : ℂ, P'.e i = l • P.e i ∧ P.f i = l • P'.f i) : P'.Full := fun σ => (F σ).imp_right fun z i j => by
  obtain ⟨l, a, -⟩ := h i
  obtain ⟨m, b, c⟩ := h j
  have matrix_linear_mem_lem_1776 : B L (S σ (P.e i)) (P.e j) = 0 := (z i j).1
  have matrix_linear_ne_zero_lem_38 : B L (S σ (P.e i)) (P.f j) = 0 := (z i j).2
  rw [c, map_smul, smul_eq_zero_iff_right (left_ne_zero_of_smul (b.symm.trans_ne (P'.mem j).1))] at matrix_linear_ne_zero_lem_38
  show B L (S σ (P'.e i)) (P'.e j) = 0 ∧ B L (S σ (P'.e i)) (P'.f j) = 0
  rw [a, b, artin_galois_eq_lem_8172, map_smul (B L), LinearMap.smul_apply, LinearMap.smul_apply, map_smul, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, smul_zero, smul_zero]
  exact ⟨rfl, rfl⟩

end PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056
