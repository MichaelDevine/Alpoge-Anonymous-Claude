import Proofs.MatrixLinear.MatrixLinearNs1698CoreArithmeticNs3878
import Proofs.AbelianHeights.ArtinGaloisNs1548ArtinGaloisLt
import Proofs.PolynomialRings.MatrixLinearNs790PolynomialRingsEqPart2
import Proofs.PolynomialRings.MatrixLinearNs790PolynomialRingsEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def CoreArithmeticInjNs2 (f : ℝ → ℝ) : Prop := ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c
namespace CoreArithmeticInjNs2
variable {f f' : ℝ → ℝ}
theorem const (a : ℕ) : CoreArithmeticInjNs2 fun _ => a := ⟨a, fun A hA => ⟨Nat.cast_nonneg a,
  le_trans (show (a : ℝ) ≤ 2 ^ a by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hA a)⟩⟩
theorem mvpoly_poly_eq_lem : CoreArithmeticInjNs2 fun _ => 1 := by simpa using const 1
theorem IsCoreArithmeticEqPred2 : CoreArithmeticInjNs2 fun _ => 2 := by simpa using const 2
theorem polynomial_rings_eq_lem_6 : CoreArithmeticInjNs2 fun A => A := ⟨1, fun A h => ⟨by linarith, by simp⟩⟩
theorem mul (h : CoreArithmeticInjNs2 f) (h' : CoreArithmeticInjNs2 f') : CoreArithmeticInjNs2 fun A => f A * f' A := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  exact ⟨c + c', fun A hA => ⟨mul_nonneg (h A hA).1 (h' A hA).1, by
    rw [pow_add]; exact mul_le_mul (h A hA).2 (h' A hA).2 (h' A hA).1 (by positivity)⟩⟩
theorem add (h : CoreArithmeticInjNs2 f) (h' : CoreArithmeticInjNs2 f') : CoreArithmeticInjNs2 fun A => f A + f' A := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun A hA => ⟨add_nonneg (h A hA).1 (h' A hA).1, ?_⟩⟩
  have a := (h A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c'))
  have b := (h' A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c' c))
  have := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ (c + c') by positivity)
  rw [pow_succ]
  show f A + f' A ≤ _
  linarith
theorem pow (h : CoreArithmeticInjNs2 f) (n : ℕ) : CoreArithmeticInjNs2 fun A => f A ^ n := by
  obtain ⟨c, h⟩ := h
  exact ⟨c * n, fun A hA => ⟨pow_nonneg (h A hA).1 n, by rw [pow_mul]; exact pow_le_pow_left₀ (h A hA).1 (h A hA).2 n⟩⟩
end CoreArithmeticInjNs2

theorem matrix_linear_eq_lem_3854 {P Q : ℕ → Prop} (h : ConvexMeasureNs412 P) (h' : ConvexMeasureNs412 Q) : ConvexMeasureNs412 fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M h0 hd => ⟨h₁ M h0 ((dvd_mul_right a b).trans hd), h₂ M h0 ((dvd_mul_left b a).trans hd)⟩⟩
theorem supp_le_lem_24 {P Q : ℕ → Prop} (h : ConvexMeasureNs412 P) (h' : ∀ M, 0 < M → P M → Q M) : ConvexMeasureNs412 Q :=
  let ⟨a, ha, h₁⟩ := h
  ⟨a, ha, fun M h0 hd => h' M h0 (h₁ M h0 hd)⟩
theorem abs_exists_lem_100 (P : ℕ → ℕ → Prop) (n : ℕ) (h : ∀ a < n, ConvexMeasureNs412 (P a)) : ConvexMeasureNs412 fun M => ∀ a < n, P a M := by
  induction n with
  | zero => exact ⟨1, one_pos, fun _ _ _ a ha => absurd ha (Nat.not_lt_zero a)⟩
  | succ n ih =>
    exact supp_le_lem_24 (matrix_linear_eq_lem_3854 (ih fun a ha => h a (Nat.lt_succ_of_lt ha)) (h n n.lt_succ_self)) fun M _ x a ha =>
      (Nat.lt_succ_iff_lt_or_eq.1 ha).elim (x.1 a) fun e => e ▸ x.2
theorem sum_exists_lem_152 (f : ℕ → ℕ) (n : ℕ) : ∃ c, ∀ a ≤ n, f a ≤ c := ⟨∑ a ∈ Finset.range (n + 1), f a, fun _ ha =>
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le ha))⟩

theorem linear_recurrence_eq_lem_6 : MatrixLinearNs790.PolynomialRingsNs1186 := MatrixLinearNs790.linear_recurrence_eq_lem_6 MatrixLinearNs790.polynomial_rings_eq_lem_3572
theorem sum_exists_of_lin_indep_lem (k : AlgClosureLoc10) [FiniteDimensional ℚ k] : NumberField k := NumberField.of_module_finite ℚ k
theorem artin_galois_mem_lem_1034 {k k' : AlgClosureLoc10} (h : k ≤ k') [FiniteDimensional ℚ k'] : FiniteDimensional ℚ k :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective
theorem mvpoly_poly_exists_of_ideal_prime_lem (k : AlgClosureLoc10) [FiniteDimensional ℚ k] {x : ℂ} (h : x ∈ k) : IsAlgebraic ℚ x :=
  IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨x, h⟩ : k))
theorem artin_galois_mem_lem_616 (σ : ℂ ≃+* ℂ) {s : Set ℂ} {k : AlgClosureLoc10} (h : ∀ a ∈ s, σ a ∈ k) :
    ∀ a ∈ IntermediateField.adjoin ℚ s, σ a ∈ k := fun _ ha =>
  IntermediateField.adjoin_le_iff (T := k.comap (σ : ℂ →+* ℂ).toRatAlgHom).2 h ha
theorem artin_galois_eq_lem_3514 (σ σ' : ℂ ≃+* ℂ) {s : Set ℂ} (h : ∀ a ∈ s, σ a = σ' a) : ∀ a ∈ IntermediateField.adjoin ℚ s, σ a = σ' a :=
  fun _ ha => IntermediateField.adjoin_le_iff (T := ((σ : ℂ →+* ℂ).eqLocusField (σ' : ℂ →+* ℂ)).toIntermediateField
    fun q => by simp [RingHom.mem_eqLocusField]).2 h ha

theorem card_le_of_mvpoly_poly_lem_20 {k k' : AlgClosureLoc10} (h : k ≤ k') [FiniteDimensional ℚ k'] {κ : Type} (x : κ → k') {E : ℝ}
    (hE : (Module.finrank ℚ k' : ℝ) ≤ E * Module.finrank ℚ k) : ∃ S : Finset (κ → ℂ), (S.card : ℝ) ≤ E ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → (fun i => σ (x i)) ∈ S := by
  classical
  have := artin_galois_mem_lem_1034 h
  have a : FiniteDimensional ℚ (IntermediateField.extendScalars h) := ‹FiniteDimensional ℚ k'›
  have b : FiniteDimensional k (IntermediateField.extendScalars h) := Module.Finite.of_restrictScalars_finite ℚ _ _
  have c : Module.finrank ℚ k * Module.finrank k (IntermediateField.extendScalars h) = Module.finrank ℚ k' :=
    Module.finrank_mul_finrank ℚ k (IntermediateField.extendScalars h)
  refine ⟨Finset.univ.image fun (φ : IntermediateField.extendScalars h →ₐ[k] ℂ) i => φ ⟨x i, (x i).2⟩, ?_,
    fun σ hσ => Finset.mem_image.2 ⟨⟨(σ : ℂ →+* ℂ).comp (algebraMap _ ℂ), fun a => hσ a a.2⟩, Finset.mem_univ _, rfl⟩⟩
  refine le_trans (Nat.cast_le.2 (Finset.card_image_le.trans (AlgHom.card k _ ℂ).le)) ?_
  rw [← c, Nat.cast_mul, mul_comm] at hE
  exact le_of_mul_le_mul_right hE (Nat.cast_pos.2 Module.finrank_pos)

theorem artin_galois_eq_lem_440 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : ArtinGaloisNs1728 O σ) : ArtinGaloisNs1728 O σ.symm := by
  intro a ha hO
  obtain ⟨b, rfl⟩ := σ.surjective a
  have hb : IsAlgebraic ℚ b := by simpa using ha.algHom (σ.symm : ℂ →+* ℂ).toRatAlgHom
  rw [σ.symm_apply_apply, Valuation.map_sub_swap]
  refine h b hb (by_contra fun n => ?_)
  have matrix_linear_eq_lem_4104 : b ≠ 0 := by rintro rfl; exact n (zero_mem O)
  have l : O.valuation b⁻¹ < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]; exact .inr n
  have := O.valuation.map_add_lt (h _ hb.inv ((O.valuation_le_one_iff _).1 l.le)) l
  rw [sub_add_cancel, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, map_inv₀, inv_inv] at this
  exact this.elim (inv_ne_zero ((map_ne_zero σ).2 matrix_linear_eq_lem_4104)) fun x => x hO

theorem artin_galois_eq_of_val_lem {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : ArtinGaloisNs1728 O σ) {M : ℕ} (M0 : 0 < M) (h_dvd_hyp_98 : 8 ∣ M)
    (v : O.valuation (M : ℂ) = 1) : σ (MatrixLinearNs1842.hasDerivDef_8 M) = MatrixLinearNs1842.hasDerivDef_8 M := by
  obtain ⟨a, ha⟩ := h_dvd_hyp_98
  refine ComplexAnalyticNs108.ArtinGaloisNs1548.abelian_heights_eq_of_val_lem_14 (n := M ^ 3) h (by rw [Nat.cast_pow, map_pow, v, one_pow]) ?_
  rw [show M ^ 3 = 8 * M ^ 2 * a by rw [pow_succ]; nth_rewrite 2 [ha]; ring, pow_mul]
  exact (congrArg (· ^ a) (ComplexAnalyticNs108.ArtinGaloisNs1548.abelian_heights_ne_zero_lem_20 M0).1).trans (one_pow a)
theorem artin_galois_eq_lem_3138 {σ : ℂ ≃+* ℂ} {M : ℕ} (M0 : 0 < M) (h : σ (MatrixLinearNs1842.hasDerivDef_8 M) = MatrixLinearNs1842.hasDerivDef_8 M) : σ (MatrixLinearNs2372.hasDerivDef_8 M) = MatrixLinearNs2372.hasDerivDef_8 M := by
  rw [← (ComplexAnalyticNs108.ArtinGaloisNs1548.abelian_heights_ne_zero_lem_20 M0).2, map_pow]; exact congrArg (· ^ 4) h

section
variable {κ : Type}
theorem artin_galois_eq_lem_1958 {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) : IsMvpolyPolyCoeffNeZeroPred y = IsMvpolyPolyCoeffNeZeroPred x := by
  obtain ⟨s, s0, rfl⟩ := h
  ext k; simp [IsMvpolyPolyCoeffNeZeroPred, mul_div_mul_left _ _ s0]
theorem combinatorics_graph_eq_lem_6242 (σ : ℂ ≃+* ℂ) (x : κ → ℂ) : IsMvpolyPolyCoeffNeZeroPred (fun i => σ (x i)) = fun i => σ (IsMvpolyPolyCoeffNeZeroPred x i) := by ext i; simp [IsMvpolyPolyCoeffNeZeroPred]
theorem artin_galois_iff_lem_850 {x y : κ → ℂ} (h : IsMvpolyPolyCoeffNeZeroPred y = IsMvpolyPolyCoeffNeZeroPred x) : ConvexMeasureNs1122 x y := by
  have z : ∀ j, y j = 0 ↔ x j = 0 := fun j => by
    have : y j / y j = x j / x j := congrFun h (j, j)
    by_cases a : x j = 0 <;> by_cases b : y j = 0 <;> simp_all
  by_cases hx : ∀ j, x j = 0
  · exact ⟨1, one_ne_zero, funext fun j => by simp [hx j, (z j).2 (hx j)]⟩
  obtain ⟨j, hj⟩ := not_forall.1 hx
  have hy : y j ≠ 0 := fun e => hj ((z j).1 e)
  refine ⟨y j / x j, div_ne_zero hy hj, funext fun i => ?_⟩
  have : y i / y j = x i / x j := congrFun h (i, j)
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at this ⊢
  linear_combination this
variable [Fintype κ]
theorem log_height_le_lem_88 {k : AlgClosureLoc10} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem artin_galois_le_of_card_lem_20 (h0 : CardStruct) {v : κ → ℂ} (σ : ℂ ≃+* ℂ) {k k' : AlgClosureLoc10} [NumberField k] [NumberField k'] {y : κ × κ → k}
    {y' : κ × κ → k'} (hy : ∀ i, (y i : ℂ) = IsMvpolyPolyCoeffNeZeroPred v i) (hy' : ∀ i, (y' i : ℂ) = σ (IsMvpolyPolyCoeffNeZeroPred v i)) {q : ℕ}
    (hq : Fintype.card κ ^ 2 ≤ q) : ht y' ≤ q * ht y := by
  rcases eq_or_ne v 0 with rfl | v0
  · have : y' = 0 := funext fun i => Subtype.ext (by simp [hy', IsMvpolyPolyCoeffNeZeroPred])
    rw [this]
    exact le_trans (by simp [ht]) (mul_nonneg (Nat.cast_nonneg q) (log_height_le_lem_88 y))
  have a := ((h0.1 κ fun i => σ (v i)).2.2.2 k' y' (fun e => v0 (funext fun i => by simpa using congrFun e i))
    (by rw [combinatorics_graph_eq_lem_6242]; exact hy')).2
  rw [(h0.1 κ v).2.2.1] at a
  exact a.trans ((mul_le_mul_of_nonneg_left ((h0.1 κ v).2.2.2 k y v0 hy).1 (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (log_height_le_lem_88 y)))
end

section
variable {k : AlgClosureLoc10} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {t t' : ℝ}
theorem combinatorics_graph_le_lem_994 (h : ConvexMeasureNs1494 k P t) (hQ : ∀ O, Q O → P O) (ht : t ≤ t') : ConvexMeasureNs1494 k Q t' := fun S hS =>
  (h S fun v core_arithmetic_eq_lem_15176 => (hS v core_arithmetic_eq_lem_15176).imp fun O a => ⟨hQ O a.1, a.2⟩).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
theorem abs_eq_lem_1320 (ht : 0 ≤ t) (h : ∀ O, P O → ConvexMeasureNs1494 k P t) : ConvexMeasureNs1494 k P t := fun S hS => by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, core_arithmetic_eq_lem_15176⟩
  · simpa using mul_nonneg ht (Nat.cast_nonneg _)
  · obtain ⟨O, a, -⟩ := hS v core_arithmetic_eq_lem_15176
    exact h O a S hS
theorem artin_galois_prop_of_prime_val_lem_2 (wt : CoreArithmeticNs3752) (h : ConvexMeasureNs1494 k P t) (h' : ConvexMeasureNs1494 k P' t')
    (hQ : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → P O ∨ P' O) : ConvexMeasureNs1494 k Q (t + t') := by
  have := (wt k).1 Bool Finset.univ (fun b => cond b P P') (fun b => cond b t t') Q (by rintro (_ | _) - <;> assumption)
    fun O a b => (hQ O a b).elim (fun x => ⟨true, Finset.mem_univ _, x⟩) fun x => ⟨false, Finset.mem_univ _, x⟩
  simpa using this
theorem card_prop_of_prime_val_lem (wt : CoreArithmeticNs3752) {ι : Type} (s : Finset ι) (R : ι → ValuationSubring ℂ → Prop) (h : ∀ i ∈ s, ConvexMeasureNs1494 k (R i) t)
    (hQ : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → ∃ i ∈ s, R i O) : ConvexMeasureNs1494 k Q (s.card * t) := by
  simpa using (wt k).1 ι s R (fun _ => t) Q h hQ
theorem log_val_eq_lem (wt : CoreArithmeticNs3752) {M : ℕ} (M0 : 0 < M) (h : ConvexMeasureNs1494 k (fun O => Q O ∧ O.valuation (M : ℂ) = 1) t) : ConvexMeasureNs1494 k Q (t + M) :=
  combinatorics_graph_le_lem_994 (artin_galois_prop_of_prime_val_lem_2 wt h ((wt k).2.1 M M0) fun O _ b =>
    ((O.valuation_le_one_iff _).2 (natCast_mem O M)).eq_or_lt.imp (fun x => ⟨b, x⟩) _root_.id) (fun _ => _root_.id)
    (by linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) M)])
end

theorem matrix_linear_eq_of_matrix_lem_1150 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : MatrixLinearNs1724 U N) (hN : N ≤ N') : MatrixLinearNs1724 U N' :=
  le_trans h (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Int.ofNat_le.2 hN), c⟩)
theorem convex_measure_eventually_lem_94 {𝔩 : Lie (g + r)} {N N' : ℕ} (h : MatrixLinearNs466 𝔩 N) (hN : N ≤ N') : MatrixLinearNs466 𝔩 N' := h.imp fun _ x => ⟨x.1,
  le_trans x.2 (Submodule.span_mono fun _ y => ⟨y.1, y.2.imp fun _ z => ⟨fun i j => (z.1 i j).trans (Int.ofNat_le.2 hN), z.2⟩⟩)⟩
theorem inj_sum_prod_exists_lem {𝔲 : Sub r} {X X' : ℝ} {T T' : ArtinGaloisNs1088 (g + r)} (h : IsCoreArithmeticExistsPred424 𝔲 X T T') (hX : X ≤ X') : IsCoreArithmeticExistsPred424 𝔲 X' T T' :=
  let ⟨q, N, a, b⟩ := h
  ⟨q, N, a.trans hX, b⟩
theorem artin_galois_le_lem_3668 {𝔲 : Sub r} {X : ℝ} {T T' : ArtinGaloisNs1088 (g + r)} (h : IsCoreArithmeticExistsPred424 𝔲 X T T') : 0 ≤ X :=
  let ⟨_, N, a, _⟩ := h
  (Nat.cast_nonneg N).trans a
theorem artin_galois_eq_lem_10584 {𝔲 : Sub r} {B B' : ℕ} {T : ArtinGaloisNs1088 (g + r)} (h : IsCoreArithmeticExistsPred482 𝔲 B T) (hB : B ≤ B') : IsCoreArithmeticExistsPred482 𝔲 B' T :=
  let ⟨n, a, b, c, d⟩ := h
  ⟨n, a, b, c, convex_measure_eventually_lem_94 d hB⟩
theorem artin_galois_eq_lem_314 {X X' : ℝ} {T : ArtinGaloisNs1088 (g + r)} (h : CoreArithmeticStruct472 X T) (hX : X ≤ X') : CoreArithmeticStruct472 X' T :=
  let ⟨γ, N, a, b, c⟩ := h
  ⟨γ, N, a, b.trans hX, c⟩
theorem artin_galois_eq_lem_4930 {𝔲 𝔳 : Sub r} (h : PolynomialRingsNs2078 𝔲) (h' : PolynomialRingsNs2078 𝔳) : PolynomialRingsNs2078 (𝔲 ⊔ 𝔳) := fun S hS => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hS
  exact (h a ha).add (h' b hb)
end OptimalSubvarieties.MatrixLinearNs1698
