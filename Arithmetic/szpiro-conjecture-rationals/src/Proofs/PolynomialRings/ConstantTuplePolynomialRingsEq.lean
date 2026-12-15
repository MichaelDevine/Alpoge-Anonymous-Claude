import Proofs.MatrixLinear.ConstantTuplePolynomialRingsLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

namespace PolynomialRingsNs218

theorem polynomial_rings_eq_lem_950 {α : Type} (a b : ArtinGaloisJoinNs α) : absDef_456 (a ⊓ b) = absDef_456 a + absDef_456 b := rfl
theorem polynomial_rings_iff_lem_280 {α : Type} (a : α) : absDef_456 (ArtinGaloisJoinNs.atom a) = 1 := rfl
theorem abs_iff_lem_14 {α : Type} (q : α → Prop) (a b : ArtinGaloisJoinNs α) : (a ⊓ b).CoreArithmeticNs186 q ↔ a.CoreArithmeticNs186 q ∧ b.CoreArithmeticNs186 q := Iff.rfl

theorem polynomial_rings_eq_of_abs_lem_10 {α : Type} (x₀ : ArtinGaloisJoinNs α) : ∀ l : List (ArtinGaloisJoinNs α), absDef_456 (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) = absDef_456 x₀ + (l.map absDef_456).sum
  | [] => by simp [ArtinGaloisJoinNs.coreArithmeticDef_30]
  | a :: l => by
    have ih := polynomial_rings_eq_of_abs_lem_10 x₀ l
    simp only [ArtinGaloisJoinNs.coreArithmeticDef_30] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, absDef_456, ih]
    omega

theorem polynomial_rings_eq_of_abs_lem {α : Type} {q : α → Prop} (x₀ : ArtinGaloisJoinNs α) (h₀ : x₀.CoreArithmeticNs186 q) :
    ∀ l : List (ArtinGaloisJoinNs α), (∀ w ∈ l, w.CoreArithmeticNs186 q) → (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l).CoreArithmeticNs186 q
  | [], _ => by simpa [ArtinGaloisJoinNs.coreArithmeticDef_30] using h₀
  | a :: l, h => by
    have ih := polynomial_rings_eq_of_abs_lem x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [ArtinGaloisJoinNs.coreArithmeticDef_30] at ih ⊢
    simp only [List.foldr_cons, ArtinGaloisJoinNs.CoreArithmeticNs186]
    exact ⟨h a (by simp), ih⟩

theorem polynomial_rings_le_lem_44 {ι V : Type} (o : V) (r : WittSubspaceNs74 ι V) (c : ℕ) (h : ∀ f ∈ r.pl, absDef_456 f.P ≤ c) :
    absDef_456 (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (ArtinGaloisNs2550 ι V), (∀ f ∈ L, absDef_456 f.P ≤ c) →
      ((L.map fun f => f.P ⊓ ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t o {f.ϖ} (f.g + r.θ))).map absDef_456).sum ≤ L.length * (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, polynomial_rings_eq_lem_950, polynomial_rings_iff_lem_280]
      nlinarith
  unfold WittSubspaceNs74.K
  rw [polynomial_rings_eq_of_abs_lem_10, polynomial_rings_iff_lem_280]
  exact Nat.add_le_add_left (key r.pl h) 1

theorem polynomial_rings_prop_lem_1380 {ι V : Type} (o : V) (r : WittSubspaceNs74 ι V) (q : CoreArithmeticNs2806 ι V → Prop) (hc : q (CoreArithmeticNs2806.c r.ω r.γ))
    (matrix_linear_eq_lem_8968 : ∀ f ∈ r.pl, f.P.CoreArithmeticNs186 q ∧ q (CoreArithmeticNs2806.t o {f.ϖ} (f.g + r.θ))) : (r.K o).CoreArithmeticNs186 q := by
  unfold WittSubspaceNs74.K
  refine polynomial_rings_eq_of_abs_lem (q := q) (ArtinGaloisJoinNs.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (abs_iff_lem_14 q _ _).2 ⟨(matrix_linear_eq_lem_8968 f hf).1, (matrix_linear_eq_lem_8968 f hf).2⟩

section IsValIffPred12
variable {k s : ℕ}

private theorem polynomial_rings_le_lem_1282 (hk : 1 ≤ k) : 0 < polynomialRingsDef_244 k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold polynomialRingsDef_244; positivity

theorem polynomial_rings_le_lem_944 (hk : 1 ≤ k) : polynomialRingsDef_244 k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold polynomialRingsDef_244
  rw [div_le_one (by positivity)]
  nlinarith

private theorem polynomial_rings_le_lem_560 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ mvpoly_poly_coeff_le_lem_92 k s j := by
  have he := polynomial_rings_le_lem_1282 hk
  unfold mvpoly_poly_coeff_le_lem_92 mvpoly_poly_tot_deg_eq_lem_16
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)

theorem polynomial_rings_le_lem_1774 (hk : 1 ≤ k) (j : ℕ) : mvpoly_poly_coeff_le_lem_92 k s j ≤ 1 := by
  have he0 := polynomial_rings_le_lem_1282 hk
  have he1 := polynomial_rings_le_lem_944 hk
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold mvpoly_poly_coeff_le_lem_92 mvpoly_poly_tot_deg_eq_lem_16
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ polynomialRingsDef_244 k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : polynomialRingsDef_244 k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (polynomialRingsDef_244 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1

theorem polynomial_rings_le_lem_590 (hk : 1 ≤ k) : 0 ≤ artinGaloisDef_1422 k s := by
  unfold artinGaloisDef_1422
  exact div_nonneg (mul_nonneg (polynomial_rings_le_lem_560 hk 1) (polynomial_rings_le_lem_1282 hk).le) (by positivity)

theorem polynomial_rings_le_lem_152 (hk : 1 ≤ k) : artinGaloisDef_1422 k s ≤ 1 := by
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold artinGaloisDef_1422
  rw [div_le_one (by positivity)]
  have := mul_le_mul (polynomial_rings_le_lem_1774 (s := s) hk 1) (polynomial_rings_le_lem_944 hk) (polynomial_rings_le_lem_1282 hk).le zero_le_one
  nlinarith

theorem polynomial_rings_le_lem_786 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ polynomialRingsDef_974 k s j :=
  mul_nonneg (by positivity) (polynomial_rings_le_lem_590 hk)

theorem polynomial_rings_le_lem_942 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : polynomialRingsDef_974 k s j ≤ 1 + 2 * k := by
  unfold polynomialRingsDef_974
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := polynomial_rings_le_lem_590 (s := s) hk
  have h3 := polynomial_rings_le_lem_152 (s := s) hk
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - artinGaloisDef_1422 k s)]

theorem polynomial_rings_le_lem_854 (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : polynomialRingsDef_214 k s j G ≤ k := by
  unfold polynomialRingsDef_214 polynomialRingsDef_228
  have hc := polynomial_rings_le_lem_1774 (s := s) hk j
  have hc' := polynomial_rings_le_lem_560 (s := s) hk (j - 1)
  have hθ := polynomial_rings_le_lem_590 (s := s) hk
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have h_le_hyp_10348 : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith [mul_nonneg h_ne_zero_hyp_1506 (by linarith : (0 : ℝ) ≤ 2 * mvpoly_poly_coeff_le_lem_92 k s (j - 1) + 4 * artinGaloisDef_1422 k s),
    mul_le_mul_of_nonneg_left hc h_ne_zero_hyp_1506]

theorem polynomial_rings_le_lem_946 (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ polynomialRingsDef_222 k s j γ' := by
  unfold polynomialRingsDef_222
  have := mul_nonneg (polynomial_rings_le_lem_560 (s := s) hk j) hγ
  have := polynomial_rings_le_lem_786 (s := s) hk j
  have := polynomial_rings_le_lem_590 (s := s) hk
  linarith

theorem polynomial_rings_le_lem_450 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤ (k : ℝ) ^ 2) :
    polynomialRingsDef_222 k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold polynomialRingsDef_222
  have := mul_le_mul (polynomial_rings_le_lem_1774 (s := s) hk j) hγ' hγ zero_le_one
  have := polynomial_rings_le_lem_942 hk hs j
  have := polynomial_rings_le_lem_152 (s := s) hk
  linarith

theorem polynomial_rings_le_lem_1794 (h_step_hyp_13094 : IsLogLePred80) (hk : 1 ≤ k) (hs : s ≤ k) : k ^ 2 + 2 * k + 2 ≤ constantSizeC k := by
  have := (h_step_hyp_13094 k s hk hs).2.2.2.2.2.1
  nlinarith

theorem polynomial_rings_iff_lem_452 (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) * (W + G + 3) := by
  nlinarith

end IsValIffPred12


section IsCardAbsSumLePred2
variable {ι V : Type}
theorem polynomial_rings_iff_lem_368 (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (CoreArithmeticNs2806.t z T θ : CoreArithmeticNs2806 ι V).ConvexMeasureSitesNs2 R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
theorem polynomial_rings_iff_lem_94 (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (CoreArithmeticNs2806.c ω γ : CoreArithmeticNs2806 ι V).ConvexMeasureSitesNs2 R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R := Iff.rfl
theorem polynomial_rings_iff_lem_180 (A : Set V) (z : V) (T : Finset ι) (θ : ℝ) : (CoreArithmeticNs2806.t z T θ : CoreArithmeticNs2806 ι V).ArtinGaloisNs846 A ↔ z ∈ A := Iff.rfl
theorem polynomial_rings_eq_lem_4820 (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (CoreArithmeticNs2806.c ω γ : CoreArithmeticNs2806 ι V).ArtinGaloisNs846 A := trivial
end IsCardAbsSumLePred2

section polynomialRingsDef_1060
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def IsAbsNePred6 (ι : Type) (s B : ℕ) : Set (CoreArithmeticNs4006 ι s B) := {v | ∀ i, v ≠ .inr (.inl i)}

def ArtinGaloisNs636 (ι κ φ : Type) (s B k : ℕ) (a : CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s B)) : Prop :=
  a.ConvexMeasureSitesNs2 (constantSizeC k) ∧ a.ArtinGaloisNs846 (IsAbsNePred6 ι s B)

theorem polynomial_rings_mem_lem_594 (B : ℕ) : (Sum.inl () : CoreArithmeticNs4006 ι s B) ∈ IsAbsNePred6 ι s B := by simp [IsAbsNePred6]
theorem polynomial_rings_mem_lem_16 (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : CoreArithmeticNs4006 ι s B) ∈ IsAbsNePred6 ι s B := by simp [IsAbsNePred6]

theorem polynomial_rings_mem_lem_46 (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : CombinatoricsGraphNs618 ι κ φ s) ∈ IsAbsLePred118 κ i := by
  simp [IsAbsLePred118]
theorem polynomial_rings_le_lem_118 : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : CombinatoricsGraphNs618 ι κ φ s) ∈ absDef_418 κ := by
  simp [absDef_418]

theorem polynomial_rings_le_lem_312 (hR : 3 ≤ constantSizeC k) (x : CoreArithmeticNs30 ι φ s k) (l : ι) :
    2 / (constantSizeC k : ℝ) ≤ (absDef_454 x l : ℝ) ∧ (absDef_454 x l : ℝ) ≤ 1 - 1 / (constantSizeC k : ℝ) := by
  have core_arithmetic_eq_lem_15176 : (x.1 l : ℕ) < constantSizeC k := (x.1 l).isLt
  have matrix_linear_eq_zero_lem_508 : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ constantSizeC k := by
    have : max 2 (x.1 l : ℕ) ≤ constantSizeC k - 1 := max_le (by omega) (by omega)
    omega
  have e : (absDef_454 x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (constantSizeC k : ℝ) := by
    rw [absDef_454, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have h_step_hyp_14068 : (0 : ℝ) < constantSizeC k := by exact_mod_cast (show 0 < constantSizeC k by omega)
  have h_le_hyp_14716 : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast matrix_linear_eq_zero_lem_508
  have h_le_hyp_10594 : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ constantSizeC k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right h_le_hyp_14716 h_step_hyp_14068.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one h_step_hyp_14068]
  exact h_le_hyp_10594

theorem abs_exists_lem_86 (x : CoreArithmeticNs30 ι φ s k) (l : CombinatoricsGraphNs618 ι κ φ s) : (∃ l', absDef_50 x l = absDef_454 x l') ∨ absDef_50 x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]

theorem polynomial_rings_le_lem_628 (hR : 3 ≤ constantSizeC k) (x : CoreArithmeticNs30 ι φ s k) (l : CombinatoricsGraphNs618 ι κ φ s) :
    2 / (constantSizeC k : ℝ) ≤ (absDef_50 x l : ℝ) ∧ (absDef_50 x l : ℝ) ≤ 1 := by
  have h_step_hyp_14068 : (0 : ℝ) < constantSizeC k := by exact_mod_cast (show 0 < constantSizeC k by omega)
  have h_le_hyp_13582 : (3 : ℝ) ≤ constantSizeC k := by exact_mod_cast hR
  rcases abs_exists_lem_86 x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := polynomial_rings_le_lem_312 hR x l'
    have hp : 0 ≤ 1 / (constantSizeC k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one h_step_hyp_14068]; linarith, le_rfl⟩

private theorem polynomial_rings_le_lem_774 (hR : 3 ≤ constantSizeC k) (x : CoreArithmeticNs30 ι φ s k) (l : CombinatoricsGraphNs618 ι κ φ s) : absDef_50 x l ≤ 1 := by
  have := (polynomial_rings_le_lem_628 hR x l).2
  exact_mod_cast this

theorem polynomial_rings_le_lem_1004 (hk : 1 ≤ k) (x : CoreArithmeticNs30 ι φ s k) (i : Fin s) : 0 ≤ polynomialRingsDef_682 x i ∧ polynomialRingsDef_682 x i ≤ (k : ℝ) ^ 2 := by
  have h_step_hyp_14068 : (0 : ℝ) < constantSizeC k := by exact_mod_cast (show 0 < constantSizeC k from Nat.one_le_two_pow)
  have core_arithmetic_eq_lem_15176 : (x.2.1 i : ℕ) ≤ k * k * constantSizeC k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have h_step_hyp_868 : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * constantSizeC k := by
    rw [sq]; exact_mod_cast core_arithmetic_eq_lem_15176
  unfold polynomialRingsDef_682
  exact ⟨by positivity, by rw [div_le_iff₀ h_step_hyp_14068]; exact h_step_hyp_868⟩


theorem card_eq_lem_218 (i : Fin s) :
    absDef_456 (polynomialRingsDef_1168 κ n i : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)))) = 1 + (matrixLinearDef_164 ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)))),
      (∀ b, absDef_456 (f b) = 1) → ((L.map f).map absDef_456).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold polynomialRingsDef_1168
  rw [polynomial_rings_eq_of_abs_lem_10, polynomial_rings_iff_lem_280, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem polynomial_rings_exists_lem_466 (x : CoreArithmeticNs30 ι φ s k) (i : Fin s) (P : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k))))
    {f : ArtinGaloisNs2550 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k))} (hf : f ∈ (polynomialRingsDef_996 κ n x i P).pl) :
    f.P = P ⊓ polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = polynomialRingsDef_214 k s j (x.2.2.1 i f') := by
  simp only [polynomialRingsDef_996, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩

theorem polynomial_rings_le_of_card_lem_2 (hφ : Fintype.card φ ≤ k) (x : CoreArithmeticNs30 ι φ s k) (i : Fin s)
    (P : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)))) : (polynomialRingsDef_996 κ n x i P).pl.length ≤ k := by
  simp only [polynomialRingsDef_996, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)

theorem card_le_lem_774 (hφ : Fintype.card φ ≤ k) (x : CoreArithmeticNs30 ι φ s k) (i : Fin s)
    (P : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)))) :
    absDef_456 ((polynomialRingsDef_996 κ n x i P).K (.inl ())) ≤ 1 + k * (absDef_456 P + (1 + (matrixLinearDef_164 ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := polynomial_rings_le_lem_44 (Sum.inl ()) (polynomialRingsDef_996 κ n x i P) (absDef_456 P + (1 + (matrixLinearDef_164 ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(polynomial_rings_exists_lem_466 x i P hf).1, polynomial_rings_eq_lem_950, polynomial_rings_eq_lem_950, card_eq_lem_218]; exact le_rfl)
  have hl := polynomial_rings_le_of_card_lem_2 (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1

theorem polynomial_rings_lt_lem_144 (x : CoreArithmeticNs30 ι φ s k) (j : ℕ) : absDef_298 κ n x (j + 1) =
    if h : j < s then absDef_298 κ n x j ⊓ polynomialRingsDef_194 κ n x ⟨j, h⟩ else absDef_298 κ n x j := rfl

theorem card_abs_le_lem_116 (hφ : Fintype.card φ ≤ k) (x : CoreArithmeticNs30 ι φ s k) : ∀ j : ℕ,
    absDef_456 (absDef_298 κ n x j) + (1 + (matrixLinearDef_164 ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (matrixLinearDef_164 ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := card_abs_le_lem_116 hφ x j
    rw [polynomial_rings_lt_lem_144]
    split_ifs with h
    · rw [polynomial_rings_eq_lem_950]
      have hK : absDef_456 (polynomialRingsDef_194 κ n x ⟨j, h⟩) ≤
          1 + k * (absDef_456 (absDef_298 κ n x j) + (1 + (matrixLinearDef_164 ι n s k + 1) ^ Fintype.card ι) + 2) :=
        card_le_lem_774 hφ x ⟨j, h⟩ (absDef_298 κ n x j)
      calc absDef_456 (absDef_298 κ n x j) + absDef_456 (polynomialRingsDef_194 κ n x ⟨j, h⟩) + (1 + (matrixLinearDef_164 ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (absDef_456 (absDef_298 κ n x j) + (1 + (matrixLinearDef_164 ι n s k + 1) ^ Fintype.card ι) + 3) := polynomial_rings_iff_lem_452 _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (matrixLinearDef_164 ι n s k + 1) ^ Fintype.card ι) + 4)) := Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (matrixLinearDef_164 ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem polynomial_rings_eq_of_card_abs_lem (x : CoreArithmeticNs30 ι φ s k) : ∀ j : ℕ, absDef_456 (absDef_298 κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then absDef_456 (polynomialRingsDef_194 κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, polynomial_rings_lt_lem_144]
    split_ifs with h
    · rw [polynomial_rings_eq_lem_950, polynomial_rings_eq_of_card_abs_lem x j]; omega
    · rw [polynomial_rings_eq_of_card_abs_lem x j]; omega

theorem matrix_linear_le_lem_2 (h_step_hyp_13094 : IsLogLePred80) (hk : 1 ≤ k) (hs : s ≤ k) (hι : Fintype.card ι ≤ k) (hφ : Fintype.card φ ≤ k)
    (hnk : n ≤ k) (x : CoreArithmeticNs30 ι φ s k) : ((List.finRange s).map fun i => absDef_456 (polynomialRingsDef_194 κ n x i)).sum ≤ constantSizeC k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, absDef_456 (polynomialRingsDef_194 κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then absDef_456 (polynomialRingsDef_194 κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then absDef_456 (polynomialRingsDef_194 κ n x ⟨i, h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := polynomial_rings_eq_of_card_abs_lem (κ := κ) (n := n) x s
  have h3 := card_abs_le_lem_116 (κ := κ) (n := n) hφ x s
  have hB := ((h_step_hyp_13094 k s hk hs).2.2.2.2.1 (Fintype.card ι) n hι hnk).2.2
  have h4 : (k + 2) ^ s ≤ (k + 2) ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : (matrixLinearDef_164 ι n s k + 1) ^ Fintype.card ι ≤ (matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s + 2) ^ k :=
    (Nat.pow_le_pow_left (by unfold matrixLinearDef_164; omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have core_arithmetic_eq_lem_23628 : (k + 2) ^ s * ((1 + (matrixLinearDef_164 ι n s k + 1) ^ Fintype.card ι) + 4) ≤
      (k + 2) ^ (2 * k + 2) * ((matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s + 2) ^ k + 8) :=
    Nat.mul_le_mul h4 (by omega)
  omega

section tac_step_4
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ constantSizeC k) (h_le_hyp_13582 : 3 ≤ constantSizeC k)
include hk hR

theorem polynomial_rings_eq_lem_4158 : (absDef_304 κ n : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)))).CoreArithmeticNs186 (ArtinGaloisNs636 ι κ φ s (matrixLinearDef_164 ι n s k) k) :=
  ⟨(polynomial_rings_iff_lem_368 _ _ _ _).2 ⟨⟨_, polynomial_rings_le_lem_118⟩, polynomial_rings_le_lem_590 hk, by nlinarith [polynomial_rings_le_lem_152 (s := s) hk]⟩, polynomial_rings_mem_lem_594 _⟩

theorem polynomial_rings_prop_lem_478 (i : Fin s) :
    (polynomialRingsDef_1168 κ n i : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)))).CoreArithmeticNs186 (ArtinGaloisNs636 ι κ φ s (matrixLinearDef_164 ι n s k) k) := by
  have h0 := polynomial_rings_le_lem_590 (s := s) hk
  have h1 := polynomial_rings_le_lem_152 (s := s) hk
  unfold polynomialRingsDef_1168
  refine polynomial_rings_eq_of_abs_lem (q := ArtinGaloisNs636 ι κ φ s (matrixLinearDef_164 ι n s k) k) _ ?_ _ ?_
  · exact ⟨(polynomial_rings_iff_lem_368 _ _ _ _).2 ⟨⟨_, polynomial_rings_mem_lem_46 i⟩, by linarith, by nlinarith⟩, polynomial_rings_mem_lem_16 _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(polynomial_rings_iff_lem_368 _ _ _ _).2 ⟨⟨_, polynomial_rings_mem_lem_46 i⟩, by linarith, by nlinarith⟩, polynomial_rings_mem_lem_16 _ i _⟩

include hs h_le_hyp_13582 in
theorem polynomial_rings_prop_lem_1010 (x : CoreArithmeticNs30 ι φ s k) (i : Fin s) (P : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k))))
    (hP : P.CoreArithmeticNs186 (ArtinGaloisNs636 ι κ φ s (matrixLinearDef_164 ι n s k) k)) :
    ((polynomialRingsDef_996 κ n x i P).K (.inl ())).CoreArithmeticNs186 (ArtinGaloisNs636 ι κ φ s (matrixLinearDef_164 ι n s k) k) := by
  have h0 := polynomial_rings_le_lem_590 (s := s) hk
  have h1 := polynomial_rings_le_lem_152 (s := s) hk
  have hg := polynomial_rings_le_lem_1004 hk x i
  apply polynomial_rings_prop_lem_1380
  · refine ⟨(polynomial_rings_iff_lem_94 _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩, polynomial_rings_eq_lem_4820 _ _ _⟩
    · show polynomialRingsDef_1220 κ x i l ≤ 1
      unfold polynomialRingsDef_1220
      split_ifs
      exacts [polynomial_rings_le_lem_774 h_le_hyp_13582 x l, zero_le_one]
    · show 1 / 2 ≤ polynomialRingsDef_1220 κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold polynomialRingsDef_1220
      rw [if_pos (polynomial_rings_mem_lem_46 i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact polynomial_rings_le_lem_946 hk _ hg.1
    · exact (polynomial_rings_le_lem_450 hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := polynomial_rings_exists_lem_466 x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, polynomial_rings_prop_lem_478 hk hR i⟩, polynomial_rings_eq_lem_4158 hk hR⟩
    · have hG := polynomial_rings_le_lem_854 (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(polynomial_rings_iff_lem_368 _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, polynomial_rings_mem_lem_594 _⟩
      · show 0 ≤ f.g + artinGaloisDef_1422 k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + artinGaloisDef_1422 k s ≤ _
        rw [hgf]
        nlinarith

include hs h_le_hyp_13582 in
theorem polynomial_rings_prop_of_abs_lem_8 (x : CoreArithmeticNs30 ι φ s k) : ∀ j : ℕ, (absDef_298 κ n x j).CoreArithmeticNs186 (ArtinGaloisNs636 ι κ φ s (matrixLinearDef_164 ι n s k) k)
  | 0 => polynomial_rings_eq_lem_4158 hk hR
  | j + 1 => by
    rw [polynomial_rings_lt_lem_144]
    split_ifs with h
    · exact (abs_iff_lem_14 _ _ _).2 ⟨polynomial_rings_prop_of_abs_lem_8 x j, polynomial_rings_prop_lem_1010 hk hs hR h_le_hyp_13582 x ⟨j, h⟩ _ (polynomial_rings_prop_of_abs_lem_8 x j)⟩
    · exact polynomial_rings_prop_of_abs_lem_8 x j
end tac_step_4

end polynomialRingsDef_1060

end PolynomialRingsNs218

theorem polynomial_rings_le_lem_130 (h_step_hyp_13094 : IsLogLePred80) : CardStruct128 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs
  have hk : 1 ≤ k := by omega
  have hE := (h_step_hyp_13094 k s hk hs).2.2.2.2.2.1
  have hR : k ^ 2 + 2 * k + 2 ≤ constantSizeC k := by nlinarith
  have h_le_hyp_13582 : 3 ≤ constantSizeC k := by nlinarith
  have h_step_hyp_38272 : (k : ℝ) ^ 2 + 2 * k + 2 ≤ constantSizeC k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ constantSizeC k by omega), (show 0 < constantSizeC k by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (CombinatoricsGraphNs618 ι κ φ s) ≤ constantSizeC k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < absDef_140 ι κ φ n s l ∧ absDef_140 ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((constantSizeC k : ℕ) : ℝ) ≤ (absDef_50 x l : ℝ) ∧ (absDef_50 x l : ℝ) ≤ 2 - 1 / ((constantSizeC k : ℕ) : ℝ)
    have h := PolynomialRingsNs218.polynomial_rings_le_lem_628 h_le_hyp_13582 x l
    have h_step_hyp_14068 : (1 : ℝ) ≤ constantSizeC k := by exact_mod_cast (show 1 ≤ constantSizeC k by omega)
    have : 1 / ((constantSizeC k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h_step_hyp_14068
    exact ⟨h.1, by linarith [h.2]⟩
  · exact PolynomialRingsNs218.polynomial_rings_mem_lem_594 _
  · show (((List.finRange s).map fun i => polynomialRingsDef_996 κ n x i (absDef_298 κ n x i)).map
      fun r => absDef_456 (r.K (Sum.inl ()))).sum ≤ constantSizeC k
    rw [List.map_map]
    exact PolynomialRingsNs218.matrix_linear_le_lem_2 h_step_hyp_13094 hk hs hι hφ hnk x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, PolynomialRingsNs218.polynomial_rings_prop_lem_1010 hk hs h_step_hyp_38272 h_le_hyp_13582 x i _ (PolynomialRingsNs218.polynomial_rings_prop_of_abs_lem_8 hk hs h_step_hyp_38272 h_le_hyp_13582 x i), ?_⟩
    · show CoreArithmeticNs2806.ConvexMeasureSitesNs2 (constantSizeC k) (CoreArithmeticNs2806.t (Sum.inr (Sum.inl i) : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)) (IsAbsLePred118 κ i) (artinGaloisDef_1422 k s))
      exact (PolynomialRingsNs218.polynomial_rings_iff_lem_368 _ _ _ _).2 ⟨⟨_, PolynomialRingsNs218.polynomial_rings_mem_lem_46 i⟩, PolynomialRingsNs218.polynomial_rings_le_lem_590 hk,
        by nlinarith [PolynomialRingsNs218.polynomial_rings_le_lem_152 (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := PolynomialRingsNs218.polynomial_rings_exists_lem_466 x i _ hf
      refine ⟨?_, ?_⟩
      · show absDef_140 ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _

end Arithmetic2.ConstantTuple
