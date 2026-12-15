import Proofs.WittSubspace.UWittSubspaceNs114
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 ArtinGaloisNs1728 mvpoly_poly_coeff_ne_zero_lem)
open scoped IntermediateField

def CoreArithmeticNs96 (W : Finset ℕ → Prop) (n : ℕ) (b : ℝ) (𝒬 : Finset ℕ) : Prop :=
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ n ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ b ∧ ∀ s ∈ ℱ, W s
namespace CoreArithmeticNs96
variable {W W' : Finset ℕ → Prop} {n n' : ℕ} {b b' : ℝ} {𝒬 : Finset ℕ}
theorem mvpoly_poly_eq_lem (h : W 𝒬) : CoreArithmeticNs96 W 1 0 𝒬 := ⟨{𝒬}, by simp, by simp, by simpa⟩
theorem mvpoly_poly_eq_lem_20 (h : ∑ p ∈ 𝒬, Real.log p ≤ b) : CoreArithmeticNs96 W 0 b 𝒬 := ⟨∅, le_rfl, by simpa using h, by simp⟩
theorem mono (h : CoreArithmeticNs96 W n b 𝒬) (w : ∀ s, W s → W' s) (e : n ≤ n') (f : b ≤ b') : CoreArithmeticNs96 W' n' b' 𝒬 :=
  let ⟨F, x, y, z⟩ := h; ⟨F, x.trans e, y.trans f, fun s a => w s (z s a)⟩
theorem convex_measure_prop_of_measurable_lem {ι : Type} [Fintype ι] (R : ι → ℕ → Prop) (n : ι → ℕ) (b : ι → ℝ) (matrix_linear_eq_lem_4104 : ∀ i, 0 ≤ b i) (h : ∀ p ∈ 𝒬, ∃ i, R i p)
    (o : ∀ i (s : Finset ℕ), s.Nonempty → (∀ p ∈ s, R i p) → CoreArithmeticNs96 W (n i) (b i) s) : CoreArithmeticNs96 W (∑ i, n i) (∑ i, b i) 𝒬 := by
  classical
  choose F x y z using fun i => show CoreArithmeticNs96 W (n i) (b i) (𝒬.filter (R i)) from (𝒬.filter (R i)).eq_empty_or_nonempty.elim
    (fun e => (mvpoly_poly_eq_lem_20 (by simpa [e] using matrix_linear_eq_lem_4104 i)).mono (fun _ => id) (Nat.zero_le _) le_rfl)
    fun e => o i _ e fun p a => (Finset.mem_filter.1 a).2
  refine ⟨Finset.univ.biUnion F, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => x i),
    SchemesCurvesNs32 (fun i p => p ∈ 𝒬.filter (R i) \ (F i).sup id) b _ (fun p a => ?_) fun i s a => (Finset.sum_le_sum_of_subset_of_nonneg a
      fun p _ _ => Real.log_natCast_nonneg p).trans (y i), fun s a => let ⟨i, _, c⟩ := Finset.mem_biUnion.1 a; z i s c⟩
  obtain ⟨a, c⟩ := Finset.mem_sdiff.1 a
  exact (h p a).imp fun i d => Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨a, d⟩,
    fun e => c (Finset.sup_mono (f := id) (Finset.subset_biUnion_of_mem F (Finset.mem_univ i)) e)⟩
theorem card_prop_lem_14 {ι : Type} [Fintype ι] (R : ι → ℕ → Prop) (matrix_linear_eq_lem_4104 : 0 ≤ b) (h : ∀ p ∈ 𝒬, ∃ i, R i p)
    (o : ∀ i (s : Finset ℕ), s.Nonempty → (∀ p ∈ s, R i p) → CoreArithmeticNs96 W n b s) : CoreArithmeticNs96 W (Fintype.card ι * n) (Fintype.card ι * b) 𝒬 := by
  simpa using convex_measure_prop_of_measurable_lem R (fun _ => n) (fun _ => b) (fun _ => matrix_linear_eq_lem_4104) h o
theorem core_arithmetic_eq_lem_128 (R : ℕ → Prop) (matrix_linear_eq_lem_4104 : 0 ≤ b) (mvpoly_poly_eq_lem_1986 : 0 ≤ b') (o : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ 𝒬 ∧ R p) → ∑ p ∈ s, Real.log p ≤ b)
    (o' : ∀ s : Finset ℕ, s.Nonempty → (∀ p ∈ s, p ∈ 𝒬 ∧ ¬ R p) → CoreArithmeticNs96 W n b' s) : CoreArithmeticNs96 W n (b + b') 𝒬 := by
  simpa using convex_measure_prop_of_measurable_lem (W := W) (𝒬 := 𝒬) (fun (t : Bool) p => cond t (p ∈ 𝒬 ∧ R p) (p ∈ 𝒬 ∧ ¬ R p)) (cond · 0 n) (cond · b b')
    (Bool.forall_bool.2 ⟨mvpoly_poly_eq_lem_1986, matrix_linear_eq_lem_4104⟩) (fun p a => (em (R p)).elim (fun r => ⟨true, a, r⟩) fun r => ⟨false, a, r⟩)
    (Bool.forall_bool.2 ⟨o', fun s _ a => mvpoly_poly_eq_lem_20 (o s a)⟩)
theorem log_card_sum_le_lem_2 (h : CoreArithmeticNs96 W n b 𝒬) {B : ℝ} (constantZero : 0 ≤ B) (w : ∀ s, W s → ∑ p ∈ s, Real.log p ≤ B) :
    ∑ p ∈ 𝒬, Real.log p ≤ b + n * B := by
  obtain ⟨F, x, y, z⟩ := h
  have l := fun {s t : Finset ℕ} (a : s ⊆ t) => Finset.sum_le_sum_of_subset_of_nonneg a fun p _ _ => Real.log_natCast_nonneg p
  have := SchemesCurvesNs32 (ι := Option F) (fun i p => p ∈ i.elim (𝒬 \ F.sup id) (·.1)) (·.elim b fun _ => B) 𝒬 (fun p a => by
      by_cases c : p ∈ F.sup id
      exacts [let ⟨s, d, e⟩ := Finset.mem_sup.1 c; ⟨some ⟨s, d⟩, e⟩, ⟨none, Finset.mem_sdiff.2 ⟨a, c⟩⟩])
    (Option.forall.2 ⟨fun s a => (l a).trans y, fun t s a => (l a).trans (w _ (z _ t.2))⟩)
  simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at this
  exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 x) constantZero))
end CoreArithmeticNs96

variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (ζ : ℂ) (m₀ m c : ℕ)
def ConvexMeasureGenNs (B : ℕ) (η : ℝ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (v : CoreArithmeticNs1920 D.n ℤ) (s : Finset ℕ) : Prop :=
  ∃ (I : CoreArithmeticNs30 C m) (x : _) (k' : AlgClosureLoc10) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ ArtinGaloisNs1958 I ζ x (fun i => y' i) ∧
    y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ B ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ B * (η + 1) ∧
    ∀ P', B ≤ P' → Is I P' y' ∧ IsArtinGaloisPropPred134 I ζ m₀ c P' x y' v s w
variable {C ζ m₀ m c}
theorem ConvexMeasureGenNs.mono {B B' c' : ℕ} {η : ℝ} {y v s} (h : ConvexMeasureGenNs C ζ m₀ m c B η y v s) (val_fld_3528 : 0 ≤ η) (e : B ≤ B') (f : c ≤ c') :
    ConvexMeasureGenNs C ζ m₀ m c' B' η y v s := by
  obtain ⟨I, x, k, _, y', w, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := h
  refine ⟨I, x, k, ‹_›, y', w, a1, a2, a3, polynomial_rings_le_lem_1128.trans e, polynomial_rings_le_lem_1056.trans (by gcongr), fun P p => (polynomial_rings_exists_lem_148 P (e.trans p)).imp_right fun g =>
    ⟨g.1, fun l Y Λ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 => ?_⟩⟩
  obtain ⟨N, v', d1, d2, d3⟩ := g.2 l Y Λ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  exact ⟨N, v', d1, d2.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) f)), d3⟩
abbrev MatrixLinearNs1768 (r : ℕ) (E : Type) := Bool ⊕ Bool ⊕ Bool × Fin r ⊕ Fin r ⊕ Finset (Fin r) ⊕ E
def coreArithmeticDef_924 {E : Type} (e : MatrixLinearNs1768 (C.r 3) E ↪ Fin m) (c₀ : Fin (C.r 3)) (t : Bool) : CoreArithmeticNs30 C m :=
  ⟨e (.inl true), e (.inl false), fun j => e (.inr (.inl j)), fun j c => e (.inr (.inr (.inl (j, c)))),
    fun c => e (.inr (.inr (.inr (.inl c)))), fun T => e (.inr (.inr (.inr (.inr (.inl T))))), c₀, t⟩
theorem combinatorics_graph_eq_of_finrank_lem {E F : Type} [Zero F] (e : MatrixLinearNs1768 (C.r 3) E ↪ Fin m) (c₀ t) (z ω : F) (χ : Bool → F) (u : Bool → Fin (C.r 3) → F)
    (ρ : Fin (C.r 3) → F) (μ : Finset (Fin (C.r 3)) → F) (ε : E → F) : ∃ y : Fin m → F, y (coreArithmeticDef_924 e c₀ t).z = z ∧ y (coreArithmeticDef_924 e c₀ t).ζ = ω ∧
    (∀ j, y ((coreArithmeticDef_924 e c₀ t).χ j) = χ j) ∧ (∀ j c, y ((coreArithmeticDef_924 e c₀ t).u j c) = u j c) ∧ (∀ c, y ((coreArithmeticDef_924 e c₀ t).ρ c) = ρ c) ∧
    (∀ T, y ((coreArithmeticDef_924 e c₀ t).μ T) = μ T) ∧ (∀ a, y (e (.inr (.inr (.inr (.inr (.inr a)))))) = ε a) ∧ ∀ W : F → Prop, W 0 → W z → W ω →
      (∀ j, W (χ j)) → (∀ j c, W (u j c)) → (∀ c, W (ρ c)) → (∀ T, W (μ T)) → (∀ a, W (ε a)) → ∀ i, W (y i) := by
  have h := e.injective.extend_apply (Sum.elim (cond · z ω) (Sum.elim χ (Sum.elim (fun p => u p.1 p.2) (Sum.elim ρ (Sum.elim μ ε))))) 0
  refine ⟨_, h _, h _, fun _ => h _, fun _ _ => h _, fun _ => h _, fun _ => h _, fun _ => h _, fun W polynomial_rings_lt_lem_158 abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 complexAnalyticDef_66 h_le_hyp_11112 mvpolyPolyDef_388 core_arithmetic_eq_lem_9966 i => ?_⟩
  by_cases c : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := c
    rw [h]
    rcases j with (_ | _) | j | j | j | j | j
    exacts [complexAnalyticDef_38, abelianHeightsDef_260, complexAnalyticDef_128 _, complexAnalyticDef_66 _ _, h_le_hyp_11112 _, mvpolyPolyDef_388 _, core_arithmetic_eq_lem_9966 _]
  · rw [Function.extend_apply' _ _ _ c]; exact polynomial_rings_lt_lem_158
theorem mvpoly_poly_coeff_le_lem_2 {k y η} (h : C.PolynomialRingsNs56 k y η) {c₀} (n0 : C.θ 3 y c₀ ≠ 0) : ∃ s ∈ k, s ≠ 0 ∧ WittSubspaceNs114 η s ∧ ∀ c, WittSubspaceNs114 η (s * linear_recurrence_le_lem (C.θ 3) c₀ y c) := by
  obtain ⟨-, s, s0, h⟩ := h
  exact ⟨_, (h c₀).1, mul_ne_zero s0 n0, (h c₀).2, fun c => by rw [linear_recurrence_le_lem, mul_assoc, mul_div_cancel₀ _ n0]; exact (h c).2⟩

theorem artin_galois_eq_lem_3290 : IsPolynomialRingsEqPred322 := by
  intro core_arithmetic_le_lem_6338 matrix_linear_ne_zero_lem_412 cls s1 s2 S matrix_linear_le_lem_378 matrix_linear_le_lem_2338 norm_le_lem_740 D
  obtain ⟨ζ, m₀, z, matrix_linear_le_lem_2338⟩ := matrix_linear_le_lem_2338 D
  choose m c sp using fun t => (show MatrixLinearNs812 t by cases t; exacts [s2, s1]) D _ ζ z m₀ (matrix_linear_le_lem_378 D)
  choose e he using fun t => cls D _ ζ z m₀ (m t) (c t) (norm_le_lem_740 D) matrix_linear_le_lem_2338
  choose d hd using fun t => ((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow (c t)).add (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const 1)).add
    ((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow (c t)).mul ((((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow (c t)).mul (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow (c t))).mul MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.polynomial_rings_eq_lem_6).pow (e t)))
  refine ⟨4 * (d false + d true) + 1, fun y k _ N η A g ⟨U, a1, a2, den⟩ hs hA => or_iff_not_imp_right.2 fun deriv_norm_integral_le_lem s hs' => ?_⟩
  obtain ⟨v, pr⟩ := ((core_arithmetic_le_lem_6338 D U y (PureShimura.L.abelian_heights_eq_lem_404 a1)).2.1 N).1 den
  have WittSubspaceWeightNs10 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 den.1
  have convexMeasureDef_642 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * N by linarith)
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  have val_fld_3528 := hs.1
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two (show 2 ≤ A by linarith) 3
    nlinarith⟩
  have BinaryPolynomial : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have hk : Module.finrank ℚ k ≤ P := by exact_mod_cast (show (Module.finrank ℚ k : ℝ) ≤ P by linarith)
  have hN : N ≤ 2 ^ P := by
    have := Real.log_le_log (by linarith) (show (N : ℝ) ≤ 3 * N by linarith)
    have := Real.log_two_gt_d9
    exact_mod_cast (Real.log_le_log_iff (x := N) (y := 2 ^ P) (by linarith) (by positivity)).1 (by rw [Real.log_pow]; nlinarith)
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key := SchemesCurvesNs32 (fun (t : Bool) p => p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (ArtinGaloisNs2700 (S.C D) y O ↔ ¬ t) ∧
      (t → ∃ σ, ArtinGaloisNs1728 O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPosition (S.C D) k y)) (fun _ => 2 * (η / P) + A ^ (4 * (d false + d true))) s (fun p hp => by
    obtain ⟨pp, h⟩ := hs' p hp
    by_cases b : ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ ArtinGaloisNs2700 (S.C D) y O
    · obtain ⟨O, o, b⟩ := b
      exact ⟨false, pp, O, o, by simpa using b, by simp⟩
    · obtain ⟨O, σ, o, i, a, abelian_heights_le_lem_112, n⟩ := matrix_linear_ne_zero_lem_412 k p pp (h.resolve_right b)
      exact ⟨true, pp, O, o, by simpa using fun c => b ⟨O, o, c⟩, fun _ => ⟨σ, i, a, abelian_heights_le_lem_112, n, g⟩⟩) fun t q hq => by
    have o := sp t y k η U N P v q g.1 hs ⟨a1, a2⟩ pr BinaryPolynomial hk hq
    have hd := hd t P BinaryPolynomial
    have CoreArithmeticNs1878 : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at o
    beta_reduce at hd
    generalize P ^ c t = Q at o hd CoreArithmeticNs1878
    have ComplexAnalyticNs62 := Nat.mul_le_mul CoreArithmeticNs1878 CoreArithmeticNs1878
    have u1 : P ≤ Q * Q * P := Nat.le_mul_of_pos_left P ComplexAnalyticNs62
    have core_arithmetic_eq_lem_20322 : Q ≤ Q * Q * P := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right Q (Nat.mul_pos CoreArithmeticNs1878 (by omega))
    have hd' : (Q : ℝ) + 1 + Q * ((Q * Q * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have IsValProdExistsPred : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 CoreArithmeticNs1878
    have polynomial_rings_lt_lem_158 : (0 : ℝ) ≤ ((Q * Q * P : ℕ) : ℝ) ^ e t := by positivity
    have := CoreArithmeticNs96.log_card_sum_le_lem_2 (W := ConvexMeasureGenNs (S.C D) ζ m₀ (m t) (c t) Q η y v) o (B := Q * (η + 1) / (Q * Q * P : ℕ) + ((Q * Q * P : ℕ) : ℝ) ^ e t)
      (by positivity) (by
        rintro r ⟨I, x, k', _, y', w, rfl, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩
        refine ((he t I x k' y' U N _ v r w mvpoly_poly_eq_lem_1986 (core_arithmetic_le_lem_4402 _ core_arithmetic_eq_lem_20322).1 polynomial_rings_eq_lem_4406 ⟨a1, a2⟩ pr (BinaryPolynomial.trans u1) (polynomial_rings_eq_lem_3516.trans core_arithmetic_eq_lem_20322)
          (hN.trans (Nat.pow_le_pow_right two_pos u1)) (core_arithmetic_le_lem_4402 _ core_arithmetic_eq_lem_20322).2).resolve_left fun h => deriv_norm_integral_le_lem (polynomial_rings_eq_lem_1980 h ?_)).trans (by gcongr)
        rw [pow_succ]; nlinarith [top t])
    have e1 : (Q : ℝ) * (Q * (η + 1) / (Q * Q * P : ℕ)) = η / P + 1 / P := by push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    rw [mul_add, e1] at this
    linarith [top t]
  have matrix_linear_eq_lem_9940 : 4 * (η / P) ≤ η / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  rw [Fintype.sum_bool] at key
  rw [pow_succ]; nlinarith

end PureShimura.H.U
