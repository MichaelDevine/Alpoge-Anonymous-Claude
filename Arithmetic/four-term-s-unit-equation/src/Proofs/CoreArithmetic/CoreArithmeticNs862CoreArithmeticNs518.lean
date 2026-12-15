import Proofs.CoreArithmetic.CoreArithmeticNs862SumStruct104

noncomputable section

namespace Arithmetic2.CoreArithmeticNs862

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven
open Equiv

namespace CoreArithmeticNs2132

def CoreArithmeticNs518 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
    (a : PadicAlgCl p) (A B C : F → F) : Prop :=
  (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
  (∀ ρ, ConvexMeasureNs1540 c a ρ → CoreArithmeticNs2976 (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
  (ArtinGaloisNs846 c a → CoreArithmeticNs2976 (z - algebraMap _ F a) A B C (H.u a)) ∧
  ∀ b g, ArtinGaloisNs846 c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1

def matrix_linear_exists_lem_22 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (s : A.I × PadicAlgCl p) : (F → F) × (F → F) × (F → F) :=
  if h : ∃ T : (F → F) × (F → F) × (F → F), CoreArithmeticNs518 (A.H s.1).toCoreArithmeticNs228 s.2 T.1 T.2.1 T.2.2 then h.choose
  else (id, id, id)

def primeDef_270 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (s : A.I × PadicAlgCl p) : F → F :=
  lift (A.z s.1 - algebraMap _ F s.2) (matrix_linear_exists_lem_22 A s).1 (matrix_linear_exists_lem_22 A s).2.1 (matrix_linear_exists_lem_22 A s).2.2 ((A.H s.1).δ s.2)

theorem core_arithmetic_prop_of_prime_lem_22 (hS : PolynomialRingsNs1300) {p : ℕ} [Fact p.Prime] (hp : p = 2) {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    (A : MatrixLinearNs52 l D) (hA : A.ConvexMeasureNs1206) (s : A.I × PadicAlgCl p) (hs : ArtinGaloisNs846 (A.c s.1) s.2 ∨ s.2 = 0) :
    CoreArithmeticNs518 (A.H s.1).toCoreArithmeticNs228 s.2 (matrix_linear_exists_lem_22 A s).1 (matrix_linear_exists_lem_22 A s).2.1 (matrix_linear_exists_lem_22 A s).2.2 := by
  have hex : ∃ T : (F → F) × (F → F) × (F → F), CoreArithmeticNs518 (A.H s.1).toCoreArithmeticNs228 s.2 T.1 T.2.1 T.2.2 := by
    obtain ⟨η, Φ, he, h_eq_hyp_5914, hpr⟩ := hA s.1
    obtain ⟨A', B', C', h⟩ := hS p F D hp (A.z s.1) (A.c s.1) η Φ (A.H s.1).toCoreArithmeticNs228 he h_eq_hyp_5914 hpr s.2 hs
    exact ⟨(A', B', C'), h⟩
  unfold matrix_linear_exists_lem_22
  rw [dif_pos hex]
  exact hex.choose_spec

theorem core_arithmetic_eq_lem_12506 (r : ℝ) (s : ℤ) :
    matrixLinearDef_900 (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = r := by
  unfold matrixLinearDef_900
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem core_arithmetic_eq_lem_16458 (r : ℝ) (s : ℤ) :
    IsPolynomialRingsIffPred48 (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = -s := by
  unfold IsPolynomialRingsIffPred48
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem core_arithmetic_exists_lem_430 (γ : Γ) (hγ : γ ≠ 0) :
    ∃ (r : ℝ) (s : ℤ), γ = (((Multiplicative.ofAdd (toLex (r, s)) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  exact ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩

theorem core_arithmetic_eq_lem_9388 :
    (1 : Γ) = (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  rfl

theorem core_arithmetic_iff_lem_518 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    matrixLinearDef_900 (γ * δ) = matrixLinearDef_900 γ + matrixLinearDef_900 δ ∧ IsPolynomialRingsIffPred48 (γ * δ) = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 δ ∧ matrixLinearDef_900 γ⁻¹ = -matrixLinearDef_900 γ ∧ IsPolynomialRingsIffPred48 γ⁻¹ = -IsPolynomialRingsIffPred48 γ ∧
    (γ ≤ δ ↔ matrixLinearDef_900 γ < matrixLinearDef_900 δ ∨ (matrixLinearDef_900 γ = matrixLinearDef_900 δ ∧ IsPolynomialRingsIffPred48 δ ≤ IsPolynomialRingsIffPred48 γ)) ∧
    (matrixLinearDef_900 γ = matrixLinearDef_900 δ → IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 δ → γ = δ) ∧ matrixLinearDef_900 1 = 0 ∧ IsPolynomialRingsIffPred48 1 = 0 := by
  obtain ⟨a, m, rfl⟩ := core_arithmetic_exists_lem_430 γ hγ
  obtain ⟨b, n, rfl⟩ := core_arithmetic_exists_lem_430 δ hδ
  have hmul : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) *
      (((Multiplicative.ofAdd (toLex (b, n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ)) =
      (((Multiplicative.ofAdd (toLex (a + b, m + n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_mul, ← ofAdd_add]
    rfl
  have hinv : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ))⁻¹ =
      (((Multiplicative.ofAdd (toLex (-a, -m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_inv, ← ofAdd_neg]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul, core_arithmetic_eq_lem_12506, core_arithmetic_eq_lem_12506, core_arithmetic_eq_lem_12506]
  · rw [hmul, core_arithmetic_eq_lem_16458, core_arithmetic_eq_lem_16458, core_arithmetic_eq_lem_16458]
    ring
  · rw [hinv, core_arithmetic_eq_lem_12506, core_arithmetic_eq_lem_12506]
  · rw [hinv, core_arithmetic_eq_lem_16458, core_arithmetic_eq_lem_16458]
  · rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff, core_arithmetic_eq_lem_12506,
      core_arithmetic_eq_lem_12506, core_arithmetic_eq_lem_16458, core_arithmetic_eq_lem_16458]
    simp only [ofLex_toLex, neg_le_neg_iff]
  · rw [core_arithmetic_eq_lem_12506, core_arithmetic_eq_lem_12506, core_arithmetic_eq_lem_16458, core_arithmetic_eq_lem_16458]
    intro h1 h2
    rw [h1, neg_inj.mp h2]
  · rw [core_arithmetic_eq_lem_9388, core_arithmetic_eq_lem_12506]
  · rw [core_arithmetic_eq_lem_9388, core_arithmetic_eq_lem_16458]
    simp

theorem core_arithmetic_le_lem_2858 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 p K F D) (d : S.Dir) :
    (∀ x y, S.w d x ≤ S.w d y → S.polynomial_rings_lt_lem_158 x ≤ S.polynomial_rings_lt_lem_158 y) ∧ S.w d (p : F) < 1 := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, map_zero]
      exact zero_le
    by_cases hy : y = 0
    · rw [hy, map_zero] at hxy
      exact absurd ((S.w d).zero_iff.1 (le_antisymm hxy zero_le)) hx
    have hx0 : S.polynomial_rings_lt_lem_158 x ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.2 hx
    have hy0 : S.polynomial_rings_lt_lem_158 y ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.2 hy
    have hxd : S.w d x ≠ 0 := (S.w d).ne_zero_iff.2 hx
    have h_step_hyp_37684 : S.w d y ≠ 0 := (S.w d).ne_zero_iff.2 hy
    obtain ⟨-, -, -, -, hle, -, -, -⟩ := core_arithmetic_iff_lem_518 _ _ hxd h_step_hyp_37684
    obtain ⟨-, -, -, -, h_le_hyp_10054, h_step_hyp_62208, -, -⟩ := core_arithmetic_iff_lem_518 _ _ hx0 hy0
    rw [hle, S.size, S.size] at hxy
    rcases hxy with h | ⟨h, -⟩
    · exact h_le_hyp_10054.2 (Or.inl h)
    · exact (h_step_hyp_62208 h ((S.prop_fld_810 x).trans (S.prop_fld_810 y).symm)).le
  · by_cases hp : (p : F) = 0
    · rw [hp, map_zero]
      exact zero_lt_one
    have h0 : S.polynomial_rings_lt_lem_158 (p : F) ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.2 hp
    have hd : S.w d (p : F) ≠ 0 := (S.w d).ne_zero_iff.2 hp
    obtain ⟨-, -, -, -, hle, -, h1, matrix_linear_le_lem_2040⟩ := core_arithmetic_iff_lem_518 1 (S.polynomial_rings_lt_lem_158 (p : F)) one_ne_zero h0
    have hlg : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (p : F)) < 0 := by
      by_contra hc
      rw [not_lt] at hc
      refine absurd S.small (not_lt.2 ?_)
      rw [hle, h1, matrix_linear_le_lem_2040, S.prop_fld_810]
      rcases hc.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, le_rfl⟩
    obtain ⟨-, -, -, -, hle', -, h_eq_hyp_8490, -⟩ := core_arithmetic_iff_lem_518 1 (S.w d (p : F)) one_ne_zero hd
    refine lt_of_not_ge ?_
    rw [hle', h_eq_hyp_8490, S.size]
    rintro (h | ⟨h, -⟩) <;> linarith

theorem core_arithmetic_nonempty_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    {base : Set F} {T : A.I × PadicAlgCl p → Set F} (N : CoreArithmeticCatNs A base T)
    (h : ∃ x, Nonempty (N.S x).Dir) (x : N.V) : Nonempty (N.S x).Dir := by
  exact ⟨N.up x⟩

theorem core_arithmetic_prop_of_prime_lem_28 {p : ℕ} [Fact p.Prime] (hp : p = 2) (hF : ConvexMeasureNs22) {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} (S : CoreArithmeticNs212 2 (PadicAlgCl p) F D)
    (d : S.Dir) {z : F} {c a : PadicAlgCl p} (H : CoreArithmeticNs228 D z c) (A B C : F → F) (hd : CoreArithmeticNs518 H a A B C)
    (hodd : Odd (IsPolynomialRingsIffPred48 (S.w d (z - algebraMap _ F a))))
    (h_mem_hyp_3566 : ∀ g h, (∀ ρ, ConvexMeasureNs1540 c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    CombinatoricsGraphStruct30 (S.w d) (S.δ d) (lift (z - algebraMap _ F a) A B C (S.δ d)) := by
  have h2 : S.w d (2 : F) < 1 := by
    have hB := (core_arithmetic_le_lem_2858 S d).2
    simpa using hB
  refine hF (PadicAlgCl p) F (S.w d) (S.δ d) (z - algebraMap _ F a) A B C h2 (S.ap d) hodd hd.1 ?_
  intro g
  exact ⟨h_mem_hyp_3566 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).1, h_mem_hyp_3566 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.1,
    h_mem_hyp_3566 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.2⟩

theorem core_arithmetic_iff_lem_182 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem core_arithmetic_eq_zero_lem_20 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  constructor <;> simp [matrixLinearDef_900, IsPolynomialRingsIffPred48] <;> rfl

theorem core_arithmetic_ne_zero_lem_318 {a : Γ} (h0 : matrixLinearDef_900 a = 0) (h1 : 0 ≤ IsPolynomialRingsIffPred48 a) : a ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (core_arithmetic_iff_lem_182 ha one_ne_zero).2
      (.inr ⟨by rw [h0, core_arithmetic_eq_zero_lem_20.1], by rw [core_arithmetic_eq_zero_lem_20.2]; exact h1⟩)

theorem core_arithmetic_ne_zero_lem_716 {a : Γ} (ha : a ≠ 0) (h0 : matrixLinearDef_900 a = 0) (h1 : IsPolynomialRingsIffPred48 a = 0) : a = 1 :=
  le_antisymm (core_arithmetic_ne_zero_lem_318 h0 h1.ge)
    ((core_arithmetic_iff_lem_182 one_ne_zero ha).2 (.inr ⟨by rw [h0, core_arithmetic_eq_zero_lem_20.1],
      by rw [core_arithmetic_eq_zero_lem_20.2, h1]⟩))

theorem core_arithmetic_eq_lem_19772 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  core_arithmetic_ne_zero_lem_716 ((Valuation.ne_zero_iff u).2 ((map_ne_zero (algebraMap K F)).2 hc))
    (hu.1 _) (hu.2 c)

theorem core_arithmetic_le_lem_3316 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (core_arithmetic_eq_lem_19772 hu hc).le


theorem core_arithmetic_prop_of_prime_lem_64 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (hfl : IsDerivNormExistsPred D) (S : CoreArithmeticNs212 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : CoreArithmeticNs518 (A.H s.1).toCoreArithmeticNs228 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (base : Set F) (h_supp_mem_hyp_54 : A.IsFinrankNatDegLePred base s (S.w d)) :
    IsCoreArithmeticExistsPred272 S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) base d := by
  obtain ⟨P, hP, hw⟩ := h_supp_mem_hyp_54
  have matrix_linear_eq_lem_8968 : ∀ b ∈ P, Place (PadicAlgCl p) ((A.H s.1).u b) :=
    fun b hb => ((A.H s.1).place b (hP b hb).1).1
  let R : Subalgebra (PadicAlgCl p) F :=
    { carrier := {g | ∀ b ∈ P, (A.H s.1).u b g ≤ 1}
      mul_mem' := fun {x y} hx hy b hb => by
        rw [map_mul]; exact mul_le_one' (hx b hb) (hy b hb)
      one_mem' := fun b _ => by simp
      add_mem' := fun {x y} hx hy b hb =>
        le_trans (Valuation.map_add _ _ _) (max_le (hx b hb) (hy b hb))
      zero_mem' := fun b _ => by simp
      algebraMap_mem' := fun c b hb => core_arithmetic_le_lem_3316 (matrix_linear_eq_lem_8968 b hb) c }
  have hR : ∀ g, g ∈ R ↔ ∀ b ∈ P, (A.H s.1).u b g ≤ 1 := fun g => Iff.rfl
  have h_le_hyp_14022 : ∀ x ∈ R, S.δ d x ∈ R := fun x hx b hb => by
    rw [hδ]; exact (A.H s.1).matrix_linear_mem_lem_64 s.2 b x (hP b hb).1 (hx b hb)
  have h2 : (2 : F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
  have h_le_hyp_2010 : (2 : F) ∈ R := by rw [h2]; exact R.algebraMap_mem 2
  have h_mem_hyp_2028 : (2 : F)⁻¹ ∈ R := fun b hb => by
    rw [map_inv₀, h2, core_arithmetic_eq_lem_19772 (matrix_linear_eq_lem_8968 b hb) two_ne_zero, inv_one]
  have h_norm_le_hyp_128 : A.z s.1 - algebraMap _ F s.2 ∈ R := fun b hb => by
    have he : A.z s.1 - algebraMap _ F s.2 =
        (A.z s.1 - algebraMap _ F b) + algebraMap _ F (b - s.2) := by rw [map_sub]; ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (core_arithmetic_le_lem_3316 (matrix_linear_eq_lem_8968 b hb) _))
    have hpb := (A.H s.1).place b (hP b hb).1
    exact core_arithmetic_ne_zero_lem_318 (hpb.1.1 _) (by rw [hpb.2]; exact zero_le_one)
  refine ⟨R, fun g hg => ⟨fun b hb => ?_, fun b hb => ?_⟩, fun g hg => ?_⟩
  · by_cases h0 : g = 0
    · simp [h0]
    · rw [core_arithmetic_ne_zero_lem_716 ((Valuation.ne_zero_iff _).2 h0) ((matrix_linear_eq_lem_8968 b hb).1 g) ((hP b hb).2 g hg)]
  · by_cases h0 : g = 0
    · simp [h0]
    · rw [map_inv₀,
        core_arithmetic_ne_zero_lem_716 ((Valuation.ne_zero_iff _).2 h0) ((matrix_linear_eq_lem_8968 b hb).1 g) ((hP b hb).2 g hg),
        inv_one]
  have hA : A' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).1
  have hB : B' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.1
  have hC : C' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.2
  refine ⟨fun b hb => hfl.reg _ (matrix_linear_eq_lem_8968 b hb) g (hg b hb), h_le_hyp_14022 g hg, ?_, hw g hg⟩
  unfold lift
  rw [div_eq_mul_inv]
  refine add_mem (mul_mem (mul_mem (pow_mem hA 2) h_norm_le_hyp_128) (pow_mem hB 2))
    (pow_mem (sub_mem (sub_mem (mul_mem ?_ h_mem_hyp_2028) hC) (h_le_hyp_14022 _ hC)) 2)
  refine sub_mem (sub_mem (sub_mem (h_le_hyp_14022 _ hg) ?_) ?_) ?_
  · exact mul_mem (mul_mem h_le_hyp_2010 hA) (h_le_hyp_14022 _ hA)
  · exact mul_mem (mul_mem (mul_mem h_le_hyp_2010 h_norm_le_hyp_128) hB) (h_le_hyp_14022 _ hB)
  · exact mul_mem (pow_mem hB 2) (h_le_hyp_14022 _ h_norm_le_hyp_128)

theorem core_arithmetic_iff_lem_452 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, matrixLinearDef_900 (u g) = 0)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : u g ≤ u h ↔ IsPolynomialRingsIffPred48 (u h) ≤ IsPolynomialRingsIffPred48 (u g) := by
  have hg' : u g ≠ 0 := (Valuation.ne_zero_iff u).2 hg
  have hh' : u h ≠ 0 := (Valuation.ne_zero_iff u).2 hh
  rw [(core_arithmetic_iff_lem_518 (u g) (u h) hg' hh').2.2.2.2.1, hu, hu]
  simp

theorem core_arithmetic_iff_lem_64 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, matrixLinearDef_900 (u g) = 0)
    {g : F} (hg : g ≠ 0) : u g ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 (u g) := by
  have h1 := core_arithmetic_iff_lem_452 u hu hg one_ne_zero
  rwa [map_one, (core_arithmetic_iff_lem_518 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2] at h1

theorem abs_ne_zero_lem_182 {γ : Γ} (hγ : γ ≠ 0) (k : ℕ) : IsPolynomialRingsIffPred48 (γ ^ k) = k * IsPolynomialRingsIffPred48 γ := by
  induction k with
  | zero => simpa using (core_arithmetic_iff_lem_518 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2
  | succ k ih =>
    rw [pow_succ, (core_arithmetic_iff_lem_518 _ _ (pow_ne_zero _ hγ) hγ).2.1, ih]
    push_cast
    ring

theorem prime_abs_eq_lem_6 {γ : Γ} (hγ : γ ≠ 0) (n : ℤ) : IsPolynomialRingsIffPred48 (γ ^ n) = n * IsPolynomialRingsIffPred48 γ := by
  cases n with
  | ofNat k => simpa using abs_ne_zero_lem_182 hγ k
  | negSucc k =>
    rw [zpow_negSucc, (core_arithmetic_iff_lem_518 _ _ (pow_ne_zero _ hγ) hγ).2.2.2.1, abs_ne_zero_lem_182 hγ]
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem core_arithmetic_prop_of_prime_lem_30 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (hfl : IsDerivNormExistsPred D) (S : CoreArithmeticNs212 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : CoreArithmeticNs518 (A.H s.1).toCoreArithmeticNs228 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (IsAbsLePred118 : Set F) (IsTensorLiouvillePropPred10 : A.IsCoreArithmeticExistsPred140 IsAbsLePred118 s (S.w d)) :
    IsCoreArithmeticExistsPred140 S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) IsAbsLePred118 d
      ((A.H s.1).u s.2) := by
  have core_arithmetic_prop_lem_2620 : ArtinGaloisNs846 (A.c s.1) s.2 := IsTensorLiouvillePropPred10.1
  obtain ⟨matrix_linear_eq_lem_8968, hπ⟩ := (A.H s.1).place s.2 core_arithmetic_prop_lem_2620
  have hlg : ∀ g, matrixLinearDef_900 ((A.H s.1).u s.2 g) = 0 := matrix_linear_eq_lem_8968.1
  have nat_deg_lt_fld_2 : A.z s.1 - algebraMap (PadicAlgCl p) F s.2 ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    simp [IsPolynomialRingsIffPred48] at hπ
  have coeff_ne_zero_of_val_lem : ∀ x : F, x ≠ 0 → (A.H s.1).u s.2 x ≠ 0 :=
    fun x hx => ((Valuation.ne_zero_iff _).2 hx)
  have h_step_hyp_15080 : (A.H s.1).u s.2 (A.z s.1 - algebraMap (PadicAlgCl p) F s.2) ≤ 1 :=
    (core_arithmetic_iff_lem_64 _ hlg nat_deg_lt_fld_2).2 (by rw [hπ]; norm_num)
  have h2 : (A.H s.1).u s.2 2 = 1 := by
    have h2K : (2 : PadicAlgCl p) ≠ 0 := two_ne_zero
    have h_ne_zero_hyp_556 : (2 : F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
    have h_le_hyp_11598 : (2 : F) ≠ 0 := by
      rw [h_ne_zero_hyp_556]
      exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 h2K
    have hA1 := core_arithmetic_iff_lem_518 1 1 one_ne_zero one_ne_zero
    refine (core_arithmetic_iff_lem_518 _ _ (coeff_ne_zero_of_val_lem _ h_le_hyp_11598) one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [hlg, hA1.2.2.2.2.2.2.1]
    · rw [hA1.2.2.2.2.2.2.2, h_ne_zero_hyp_556]
      exact matrix_linear_eq_lem_8968.2 2
  unfold IsCoreArithmeticExistsPred140
  refine ⟨matrix_linear_eq_lem_8968, ⟨_, hπ⟩, ?_, ?_, ?_⟩
  · intro g h_eq_hyp_986
    have hg : g ≠ 0 := by
      rintro rfl
      exact h_eq_hyp_986 (map_zero D)
    have hreg : ∀ x, (A.H s.1).u s.2 x ≤ 1 → (A.H s.1).u s.2 (D x) ≤ 1 :=
      fun x hx => hfl.reg _ matrix_linear_eq_lem_8968 x hx
    refine ⟨fun h0 => ?_, ?_⟩
    · exact (core_arithmetic_iff_lem_64 _ hlg h_eq_hyp_986).1 (hreg g ((core_arithmetic_iff_lem_64 _ hlg hg).2 h0))
    · set u := (A.H s.1).u s.2 with hu
      set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with h_step_hyp_21618
      set n := IsPolynomialRingsIffPred48 (u g) with hn
      set e := g * π ^ (-n) with he
      have he0 : e ≠ 0 := mul_ne_zero hg (zpow_ne_zero _ nat_deg_lt_fld_2)
      have prop_fld_54 : u π ≠ 0 := coeff_ne_zero_of_val_lem _ nat_deg_lt_fld_2
      have h_eventually_hyp_212 : IsPolynomialRingsIffPred48 (u e) = 0 := by
        rw [he, map_mul, (core_arithmetic_iff_lem_518 _ _ (coeff_ne_zero_of_val_lem _ hg) (coeff_ne_zero_of_val_lem _ (zpow_ne_zero _ nat_deg_lt_fld_2))).2.1, map_zpow₀,
          prime_abs_eq_lem_6 prop_fld_54, hπ, ← hn]
        ring
      have he1 : u e ≤ 1 := (core_arithmetic_iff_lem_64 _ hlg he0).2 h_eventually_hyp_212.ge
      have IsSumExistsPred28 : g = e * π ^ n := by
        rw [he, mul_assoc, ← zpow_add₀ nat_deg_lt_fld_2, neg_add_cancel, zpow_zero, mul_one]
      have h_step_hyp_43292 : D g = D e * π ^ n + e * ((n : F) * (π ^ (n - 1) * D π)) := by
        conv_lhs => rw [IsSumExistsPred28]
        rw [Derivation.leibniz, Derivation.leibniz_zpow]
        simp only [smul_eq_mul, zsmul_eq_mul]
        ring
      have hn1 : u (n : F) ≤ 1 := by
        by_cases core_arithmetic_le_lem_1142 : (n : F) = 0
        · rw [core_arithmetic_le_lem_1142, map_zero]
          exact zero_le
        · refine (core_arithmetic_iff_lem_64 _ hlg core_arithmetic_le_lem_1142).2 ?_
          rw [← map_intCast (algebraMap (PadicAlgCl p) F) n]
          exact (matrix_linear_eq_lem_8968.2 _).ge
      have h_eq_hyp_3704 : u (D π) ≤ 1 := hreg π h_step_hyp_15080
      have hpn : π ^ n = π ^ (n - 1) * π := by
        rw [← zpow_add_one₀ nat_deg_lt_fld_2, sub_add_cancel]
      have hb : u (D g) ≤ u (π ^ (n - 1)) := by
        rw [h_step_hyp_43292]
        apply Valuation.map_add_le
        · rw [Valuation.map_mul u (D e), hpn, Valuation.map_mul u (π ^ (n - 1))]
          calc u (D e) * (u (π ^ (n - 1)) * u π) ≤ u (π ^ (n - 1)) * u π :=
                mul_le_of_le_one_left' (hreg e he1)
            _ ≤ u (π ^ (n - 1)) := mul_le_of_le_one_right' h_step_hyp_15080
        · rw [Valuation.map_mul u e, Valuation.map_mul u (n : F), Valuation.map_mul u (π ^ (n - 1))]
          calc u e * (u (n : F) * (u (π ^ (n - 1)) * u (D π)))
              ≤ u (n : F) * (u (π ^ (n - 1)) * u (D π)) := mul_le_of_le_one_left' he1
            _ ≤ u (π ^ (n - 1)) * u (D π) := mul_le_of_le_one_left' hn1
            _ ≤ u (π ^ (n - 1)) := mul_le_of_le_one_right' h_eq_hyp_3704
      have matrix_linear_eq_lem_1488 := (core_arithmetic_iff_lem_452 _ hlg h_eq_hyp_986 (zpow_ne_zero _ nat_deg_lt_fld_2)).1 hb
      rw [map_zpow₀, prime_abs_eq_lem_6 prop_fld_54, hπ] at matrix_linear_eq_lem_1488
      linarith
  · intro g
    rw [hδ]
    have hc : ∀ x, (A.H s.1).u s.2 ((A.H s.1).δ s.2 x) ≤ (A.H s.1).u s.2 x :=
      fun x => ((A.H s.1).centre s.2 x core_arithmetic_prop_lem_2620).1
    refine ⟨hc g, ?_⟩
    have hP := hd.2.2.1 core_arithmetic_prop_lem_2620
    set u := (A.H s.1).u s.2 with hu
    set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with h_step_hyp_21618
    set δ := (A.H s.1).δ s.2 with h_step_hyp_59250
    have ha : u (A' g) ^ 2 ≤ u g := by simpa [map_pow] using (hP g).1
    have hb : u π * u (B' g) ^ 2 ≤ u g := by simpa [map_mul, map_pow] using (hP g).2.1
    have hcc : u (C' g) ≤ u g := (hP g).2.2
    have t1 : u (2 * A' g * δ (A' g)) ≤ u g := by
      rw [map_mul, map_mul, h2, one_mul]
      calc u (A' g) * u (δ (A' g)) ≤ u (A' g) * u (A' g) := mul_le_mul_right (hc _) _
        _ = u (A' g) ^ 2 := (sq _).symm
        _ ≤ u g := ha
    have t2 : u (2 * π * B' g * δ (B' g)) ≤ u g := by
      rw [map_mul, map_mul, map_mul, h2, one_mul]
      calc u π * u (B' g) * u (δ (B' g)) ≤ u π * u (B' g) * u (B' g) :=
            mul_le_mul_right (hc _) _
        _ = u π * u (B' g) ^ 2 := by rw [sq, mul_assoc]
        _ ≤ u g := hb
    have matrix_linear_le_lem_2088 : u (B' g ^ 2 * δ π) ≤ u g := by
      rw [map_mul, map_pow]
      calc u (B' g) ^ 2 * u (δ π) ≤ u (B' g) ^ 2 * u π := mul_le_mul_right (hc _) _
        _ = u π * u (B' g) ^ 2 := mul_comm _ _
        _ ≤ u g := hb
    have hX : u ((δ g - 2 * A' g * δ (A' g) - 2 * π * B' g * δ (B' g) - B' g ^ 2 * δ π) / 2
        - C' g - δ (C' g)) ≤ u g := by
      refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ hcc) ((hc _).trans hcc)
      rw [map_div₀, h2, div_one]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ (hc g) t1) t2) matrix_linear_le_lem_2088
    unfold lift
    apply Valuation.map_add_le
    · rw [mul_assoc, map_mul, map_pow, sq (u g)]
      exact mul_le_mul' (by simpa [map_pow] using ha) (by simpa [map_mul, map_pow] using hb)
    · rw [map_pow]
      exact pow_le_pow_left' hX 2
  · intro g hg
    exact ⟨(IsTensorLiouvillePropPred10.2 g hg).1, (IsTensorLiouvillePropPred10.2 g hg).2.1⟩

theorem core_arithmetic_prop_of_prime_lem_74 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (hfl : IsDerivNormExistsPred D) (S : CoreArithmeticNs212 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : CoreArithmeticNs518 (A.H s.1).toCoreArithmeticNs228 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (IsAbsLePred118 : Set F) (IsTensorLiouvillePropPred10 : A.IsCoreArithmeticExistsPred140 IsAbsLePred118 s (S.w d)) :
    IsCoreArithmeticExistsPred486 S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) IsAbsLePred118 d :=
  ⟨_, core_arithmetic_prop_of_prime_lem_30 A hfl S d s A' B' C' hd hδ IsAbsLePred118 IsTensorLiouvillePropPred10⟩

theorem core_arithmetic_eq_lem_16342 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) (x y : F)
    (h : S.w d x = S.w d y) : S.polynomial_rings_lt_lem_158 x = S.polynomial_rings_lt_lem_158 y :=
  le_antisymm ((core_arithmetic_le_lem_2858 S d).1 x y h.le) ((core_arithmetic_le_lem_2858 S d).1 y x h.ge)

theorem core_arithmetic_prop_of_prime_lem_94 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : CoreArithmeticNs212 2 (PadicAlgCl p) F D) (d : S.Dir) {z : F}
    {c a : PadicAlgCl p} (H : CoreArithmeticNs228 D z c) (A B C : F → F) (hd : CoreArithmeticNs518 H a A B C)
    (hodd : Odd (IsPolynomialRingsIffPred48 (S.w d (z - algebraMap _ F a))))
    (h_mem_hyp_3566 : ∀ g h, (∀ ρ, ConvexMeasureNs1540 c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    IsCombinatoricsGraphExistsPred26 S.polynomial_rings_lt_lem_158 (z - algebraMap _ F a) := by
  set t := z - algebraMap _ F a with ht
  have hB := (core_arithmetic_le_lem_2858 S d).1
  have complex_analytic_mem_lem_58 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by simp [IsPolynomialRingsIffPred48]
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, complex_analytic_mem_lem_58] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hwt : S.w d t ≠ 0 := (Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318
  refine ⟨matrix_linear_exists_lem_1318, ?_, ?_⟩
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hwx : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have hwy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    have coeff_ne_zero_of_val_lem : S.w d (x ^ 2) ≠ S.w d (t * y ^ 2) := by
      intro heq
      have h1 := congrArg IsPolynomialRingsIffPred48 heq
      rw [Valuation.map_pow, Valuation.map_mul, Valuation.map_pow, pow_two, pow_two,
        (core_arithmetic_iff_lem_518 _ _ hwx hwx).2.1, (core_arithmetic_iff_lem_518 _ _ hwt (mul_ne_zero hwy hwy)).2.1,
        (core_arithmetic_iff_lem_518 _ _ hwy hwy).2.1] at h1
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsum := Valuation.map_add_of_distinct_val (S.w d) coeff_ne_zero_of_val_lem
    rw [← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_mul]
    rcases le_total (S.w d (x ^ 2)) (S.w d (t * y ^ 2)) with h | h
    · rw [max_eq_right h] at hsum
      rw [max_eq_right (hB _ _ h)]
      exact core_arithmetic_eq_lem_16342 S d _ _ hsum
    · rw [max_eq_left h] at hsum
      rw [max_eq_left (hB _ _ h)]
      exact core_arithmetic_eq_lem_16342 S d _ _ hsum
  · intro g
    refine ⟨A g, B g, ?_⟩
    have h1 : g - A g ^ 2 - t * B g ^ 2 = 2 * C g := by
      have := hd.1 g
      linear_combination this
    rw [h1, ← Valuation.map_mul]
    apply hB
    rw [Valuation.map_mul, Valuation.map_mul]
    gcongr
    exact h_mem_hyp_3566 _ _ fun ρ hρ => ((hd.2.1 ρ hρ) g).2.2

theorem core_arithmetic_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c a : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
    (w : Valuation F Γ) (h_mem_hyp_3566 : ∀ g h, (∀ ρ, ConvexMeasureNs1540 c a ρ → H.v a ρ g ≤ H.v a ρ h) → w g ≤ w h)
    (g : F) : w (D g * (z - algebraMap _ F a)) ≤ w (g * D (z - algebraMap _ F a)) := by
  have hD : D (z - algebraMap _ F a) = D z := by simp
  rw [hD]
  apply h_mem_hyp_3566
  intro ρ hρ
  have h_lt_hyp_894 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact hρ.2.1
  have hg := H.matrix_linear_dvd_of_ideal_prime_lem a ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_div₀] at hg
  have core_arithmetic_eq_lem_15176 : H.v a ρ (z - algebraMap _ F a) = H.v a ρ (algebraMap _ F ρ) := by
    have coeff_ne_zero_of_val_lem : H.v a ρ (algebraMap _ F ρ) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact h_lt_hyp_894
    rw [div_eq_one_iff_eq coeff_ne_zero_of_val_lem] at hg
    exact hg
  have hl := H.IsSumZmodLePred8 a ρ hρ g
  rw [map_mul, map_mul, core_arithmetic_eq_lem_15176]
  rw [map_mul] at hl
  exact hl

theorem core_arithmetic_eq_lem_15490 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (t : F) (hB : ArtinGaloisNs758 S t) (τ : S.Dir → F)
    (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d))) (d : S.Dir) :
    S.polynomial_rings_lt_lem_158 (D (τ d)) * S.polynomial_rings_lt_lem_158 t = S.polynomial_rings_lt_lem_158 (τ d) * S.polynomial_rings_lt_lem_158 (D t) := by
  have h1 := hB.2 (τ d)
  have h2 := (core_arithmetic_le_lem_2858 S d).1 _ _ (hlip d t)
  rw [map_mul] at h1
  rw [map_mul, map_mul] at h2
  apply le_antisymm h1
  rw [mul_comm (S.polynomial_rings_lt_lem_158 (τ d)), mul_comm (S.polynomial_rings_lt_lem_158 (D (τ d)))]
  exact h2

theorem core_arithmetic_ne_zero_lem_556 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (t : F) (hB : ArtinGaloisNs758 S t) (h_step_hyp_24056 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (g : F) (hg : g ≠ 0) (heq : S.polynomial_rings_lt_lem_158 (D g * t) = S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (D t)) (d : S.Dir) :
    D g ≠ 0 ∧
      IsPolynomialRingsIffPred48 (S.w d g) + IsPolynomialRingsIffPred48 (S.w d (D (τ d))) ≤ IsPolynomialRingsIffPred48 (S.w d (D g)) + IsPolynomialRingsIffPred48 (S.w d (τ d)) := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact h_step_hyp_24056 (map_zero D)
  have h_eq_hyp_986 : D g ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at heq
    exact (mul_ne_zero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 h_step_hyp_24056))
      heq.symm
  refine ⟨h_eq_hyp_986, ?_⟩
  obtain ⟨h_le_hyp_8702, h_step_hyp_7012⟩ := hτ d
  have hrel := core_arithmetic_eq_lem_15490 S t hB τ hlip d
  have hw0 : S.polynomial_rings_lt_lem_158 (D g * τ d) = S.polynomial_rings_lt_lem_158 (g * D (τ d)) := by
    rw [map_mul, map_mul]
    have hc : S.polynomial_rings_lt_lem_158 t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
    apply mul_right_cancel₀ hc
    rw [map_mul] at heq
    calc S.polynomial_rings_lt_lem_158 (D g) * S.polynomial_rings_lt_lem_158 (τ d) * S.polynomial_rings_lt_lem_158 t = (S.polynomial_rings_lt_lem_158 (D g) * S.polynomial_rings_lt_lem_158 t) * S.polynomial_rings_lt_lem_158 (τ d) := by ac_rfl
      _ = S.polynomial_rings_lt_lem_158 g * (S.polynomial_rings_lt_lem_158 (τ d) * S.polynomial_rings_lt_lem_158 (D t)) := by rw [heq]; ac_rfl
      _ = S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (D (τ d)) * S.polynomial_rings_lt_lem_158 t := by rw [← hrel]; ac_rfl
  have hlg : matrixLinearDef_900 (S.w d (D g * τ d)) = matrixLinearDef_900 (S.w d (g * D (τ d))) := by
    rw [S.size, S.size, hw0]
  have n1 : S.w d (D g * τ d) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero h_eq_hyp_986 h_le_hyp_8702)
  have polynomial_rings_not_lem_24 : S.w d (g * D (τ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hg h_step_hyp_7012)
  rcases ((core_arithmetic_iff_lem_518 _ _ n1 polynomial_rings_not_lem_24).2.2.2.2.1).1 (hlip d g) with h | ⟨-, h⟩
  · exact absurd hlg (ne_of_lt h)
  · rw [map_mul, map_mul,
      (core_arithmetic_iff_lem_518 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 h_step_hyp_7012)).2.1,
      (core_arithmetic_iff_lem_518 _ _ ((Valuation.ne_zero_iff _).2 h_eq_hyp_986) ((Valuation.ne_zero_iff _).2 h_le_hyp_8702)).2.1]
      at h
    linarith

theorem core_arithmetic_le_lem_6032 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (t : F) (hB : ArtinGaloisNs758 S t) (h_step_hyp_24056 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (h1 : ∀ d, IsPolynomialRingsIffPred48 (S.w d (τ d)) - IsPolynomialRingsIffPred48 (S.w d (D (τ d))) ≤ 1)
    (g : F) (hg : g ≠ 0) (heq : S.polynomial_rings_lt_lem_158 (D g * t) = S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (D t)) (d : S.Dir)
    (hz : IsPolynomialRingsIffPred48 (S.w d g) = 0) : 0 ≤ IsPolynomialRingsIffPred48 (S.w d (D g)) := by
  have h_eq_hyp_986 := (core_arithmetic_ne_zero_lem_556 S t hB h_step_hyp_24056 τ hτ hlip g hg heq d).1
  have h_ne_zero_hyp_722 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨c, hc⟩ := S.scale g
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact h_ne_zero_hyp_722 hc
  have hci : algebraMap K F c⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero hc0)
  have hA1 := core_arithmetic_iff_lem_518 (1 : Γ) 1 one_ne_zero one_ne_zero
  have h_step_hyp_13736 : matrixLinearDef_900 (1 : Γ) = 0 := hA1.2.2.2.2.2.2.1
  have h_step_hyp_4370 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := hA1.2.2.2.2.2.2.2
  have h_step_hyp_43292 : D (algebraMap K F c⁻¹ * g) = algebraMap K F c⁻¹ * D g := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h_step_hyp_61834 : S.polynomial_rings_lt_lem_158 (algebraMap K F c⁻¹ * g) = 1 := by
    rw [map_mul, hc, ← map_mul, ← RingHom.map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
  have h_step_hyp_16824 : IsPolynomialRingsIffPred48 (S.w d (algebraMap K F c⁻¹)) = 0 := S.const d _
  have h_step_hyp_44806 : S.w d (algebraMap K F c⁻¹) ≠ 0 := (Valuation.ne_zero_iff _).2 hci
  have h_step_hyp_41892 : S.w d (algebraMap K F c⁻¹ * g) = 1 := by
    have coeff_ne_zero_of_val_lem : S.w d (algebraMap K F c⁻¹ * g) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hci hg)
    refine (core_arithmetic_iff_lem_518 _ _ coeff_ne_zero_of_val_lem one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [S.size, h_step_hyp_61834, h_step_hyp_13736]
    · rw [map_mul, (core_arithmetic_iff_lem_518 _ _ h_step_hyp_44806 ((Valuation.ne_zero_iff _).2 hg)).2.1, h_step_hyp_16824, hz,
        h_step_hyp_4370, add_zero]
  obtain ⟨c', hc'⟩ := S.value d _ (le_of_eq h_step_hyp_41892)
  set h := algebraMap K F c⁻¹ * g - algebraMap K F c' with hh
  have h_eq_hyp_6942 : D h = algebraMap K F c⁻¹ * D g := by
    rw [hh, map_sub, Derivation.map_algebraMap, sub_zero, h_step_hyp_43292]
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
    intro h0
    have := h_eq_hyp_6942
    rw [h0, map_zero] at this
    exact mul_ne_zero hci h_eq_hyp_986 this.symm
  have h_ne_zero_hyp_846 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 infPlaceFinPlaceDiscrDef
  have h_step_hyp_6580 : matrixLinearDef_900 (S.w d h) ≤ 0 := by
    rcases ((core_arithmetic_iff_lem_518 _ _ h_ne_zero_hyp_846 one_ne_zero).2.2.2.2.1).1 (le_of_lt hc') with h' | ⟨h', -⟩
    · linarith
    · linarith
  have h_le_hyp_1430 : S.polynomial_rings_lt_lem_158 h ≤ 1 := by
    refine ((core_arithmetic_iff_lem_518 _ _ ((Valuation.ne_zero_iff _).2 infPlaceFinPlaceDiscrDef) one_ne_zero).2.2.2.2.1).2 ?_
    rw [h_step_hyp_13736, h_step_hyp_4370, S.prop_fld_810, ← S.size d]
    rcases lt_or_eq_of_le h_step_hyp_6580 with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_refl _⟩
  have h_step_hyp_30500 : S.polynomial_rings_lt_lem_158 (D t) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_hyp_24056
  have h_step_hyp_35538 : S.polynomial_rings_lt_lem_158 (D h * t) = S.polynomial_rings_lt_lem_158 (D t) := by
    rw [h_eq_hyp_6942, mul_assoc, map_mul, heq, ← mul_assoc, ← map_mul, h_step_hyp_61834, one_mul]
  have supp_coeff_le_of_mvpoly_poly_lem_80 : S.polynomial_rings_lt_lem_158 (D h * t) ≤ S.polynomial_rings_lt_lem_158 h * S.polynomial_rings_lt_lem_158 (D t) := hB.2 h
  have h_step_hyp_20280 : S.polynomial_rings_lt_lem_158 h * S.polynomial_rings_lt_lem_158 (D t) ≤ S.polynomial_rings_lt_lem_158 (D t) := mul_le_of_le_one_left' h_le_hyp_1430
  have h_step_hyp_10474 : S.polynomial_rings_lt_lem_158 (D h * t) = S.polynomial_rings_lt_lem_158 h * S.polynomial_rings_lt_lem_158 (D t) :=
    le_antisymm supp_coeff_le_of_mvpoly_poly_lem_80 (by rw [h_step_hyp_35538]; exact h_step_hyp_20280)
  have h_step_hyp_810 : S.polynomial_rings_lt_lem_158 h = 1 := by
    apply mul_right_cancel₀ h_step_hyp_30500
    rw [one_mul, ← h_step_hyp_10474, h_step_hyp_35538]
  have h_le_hyp_15464 : 1 ≤ IsPolynomialRingsIffPred48 (S.w d h) := by
    by_contra hcon
    refine absurd hc'
      (not_lt.2 (((core_arithmetic_iff_lem_518 _ _ one_ne_zero h_ne_zero_hyp_846).2.2.2.2.1).2 (Or.inr ⟨?_, ?_⟩)))
    · rw [h_step_hyp_13736, S.size, h_step_hyp_810, h_step_hyp_13736]
    · rw [h_step_hyp_4370]; omega
  obtain ⟨-, hk⟩ := core_arithmetic_ne_zero_lem_556 S t hB h_step_hyp_24056 τ hτ hlip h infPlaceFinPlaceDiscrDef h_step_hyp_10474 d
  have h_step_hyp_21614 : IsPolynomialRingsIffPred48 (S.w d (D h)) = IsPolynomialRingsIffPred48 (S.w d (D g)) := by
    rw [h_eq_hyp_6942, map_mul, (core_arithmetic_iff_lem_518 _ _ h_step_hyp_44806 ((Valuation.ne_zero_iff _).2 h_eq_hyp_986)).2.1, h_step_hyp_16824,
      zero_add]
  have := h1 d
  linarith

theorem core_arithmetic_prop_lem_932 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (t : F) (hB : ArtinGaloisNs758 S t) (h_step_hyp_24056 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (X : Set S.Dir) (h1 : ∀ d, IsPolynomialRingsIffPred48 (S.w d (τ d)) - IsPolynomialRingsIffPred48 (S.w d (D (τ d))) ≤ 1)
    (h0 : ∀ d ∈ X, IsPolynomialRingsIffPred48 (S.w d (τ d)) - IsPolynomialRingsIffPred48 (S.w d (D (τ d))) ≤ 0) : IsCoreArithmeticExistsPred284 S X := by
  refine ⟨t, hB, h_step_hyp_24056, fun g hg heq d => ?_⟩
  obtain ⟨-, hk⟩ := core_arithmetic_ne_zero_lem_556 S t hB h_step_hyp_24056 τ hτ hlip g hg heq d
  have ha : IsPolynomialRingsIffPred48 (S.w d g) - 1 ≤ IsPolynomialRingsIffPred48 (S.w d (D g)) := by
    have := h1 d
    linarith
  refine ⟨ha, fun h_ne_zero_hyp_1114 => ?_, fun hX => ?_⟩
  · rcases lt_or_eq_of_le h_ne_zero_hyp_1114 with hpos | witt_subspace_eq_zero_lem_174
    · linarith
    · exact core_arithmetic_le_lem_6032 S t hB h_step_hyp_24056 τ hτ hlip h1 g hg heq d witt_subspace_eq_zero_lem_174.symm
  · have := h0 d hX
    linarith

theorem core_arithmetic_iff_lem_120 (γ : Γ) (hγ : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) : IsPolynomialRingsIffPred48 γ = 0 ↔ γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  have hl' : (ofLex (Multiplicative.toAdd x)).1 = 0 := by simpa [matrixLinearDef_900] using hl
  have ho : IsPolynomialRingsIffPred48 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [IsPolynomialRingsIffPred48]
  rw [ho, neg_eq_zero, ← WithZero.coe_one, WithZero.coe_inj]
  constructor
  · intro h2
    have hy : ofLex (Multiplicative.toAdd x) = 0 := Prod.ext hl' h2
    have : Multiplicative.toAdd x = 0 := by simpa using congrArg toLex hy
    simpa using congrArg Multiplicative.ofAdd this
  · rintro rfl
    rfl

theorem core_arithmetic_iff_lem_742 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (core_arithmetic_eq_lem_15176 : Place K v) (g : F) (hg : g ≠ 0) : IsPolynomialRingsIffPred48 (v g) = 0 ↔ (v g ≤ 1 ∧ v g⁻¹ ≤ 1) := by
  have coeff_ne_zero_of_val_lem : v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [core_arithmetic_iff_lem_120 (v g) coeff_ne_zero_of_val_lem (core_arithmetic_eq_lem_15176.1 g), map_inv₀, inv_le_one₀ (zero_lt_iff.mpr coeff_ne_zero_of_val_lem)]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

theorem core_arithmetic_iff_lem_978 {F : Type} [Field F] (v : Valuation F Γ) (g : F) (hg : g ≠ 0) :
    v g < 1 ↔ ¬ v g⁻¹ ≤ 1 := by
  have coeff_ne_zero_of_val_lem : v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr coeff_ne_zero_of_val_lem), not_le]

theorem core_arithmetic_iff_lem_368 {K F : Type} [Field K] [Field F] [Algebra K F] (v v' : Valuation F Γ)
    (core_arithmetic_eq_lem_15176 : Place K v) (hv' : Place K v') (h : ∀ g, v g ≤ 1 ↔ v' g ≤ 1) (g : F) :
    (IsPolynomialRingsIffPred48 (v g) ≠ 0 ↔ IsPolynomialRingsIffPred48 (v' g) ≠ 0) ∧ (v g < 1 ↔ v' g < 1) := by
  by_cases hg : g = 0
  · subst hg
    simp
  refine ⟨?_, ?_⟩
  · rw [not_iff_not, core_arithmetic_iff_lem_742 v core_arithmetic_eq_lem_15176 g hg, core_arithmetic_iff_lem_742 v' hv' g hg, h g, h g⁻¹]
  · rw [core_arithmetic_iff_lem_978 v g hg, core_arithmetic_iff_lem_978 v' g hg, h g⁻¹]

theorem norm_le_of_prime_lem_28 (p : ℕ) [hp : Fact p.Prime] :
    ‖((p : ℕ) : PadicAlgCl p)‖ ≤ ‖((2 : ℕ) : PadicAlgCl p)‖ := by
  have h : ∀ n : ℕ, ‖((n : ℕ) : PadicAlgCl p)‖ = ‖((n : ℕ) : ℚ_[p])‖ := fun n => by
    rw [← PadicAlgCl.norm_extends p (n : ℚ_[p]), map_natCast]
  rw [h, h]
  by_cases h2 : p = 2
  · subst h2
    exact le_rfl
  · rw [(Padic.norm_natCast_eq_one_iff).2 ((Nat.coprime_primes hp.out Nat.prime_two).2 h2)]
    exact Padic.norm_p_lt_one.le

theorem core_arithmetic_le_of_prime_norm_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D) (s : A.I × PadicAlgCl p)
    {w : Valuation F Γ} (h_mem_hyp_3566 : A.ConvexMeasureNs108 s w) (x c : PadicAlgCl p) (hc : c ≠ 0)
    (hx : ‖x‖ ≤ ‖((2 : ℕ) : PadicAlgCl p)‖ * ‖c‖) :
    w (algebraMap _ F x) ≤ w ((2 : ℕ) : F) * w (algebraMap _ F c) := by
  have h2 : ((2 : ℕ) : F) = algebraMap _ F ((2 : ℕ) : PadicAlgCl p) := (map_natCast _ _).symm
  rw [h2, ← map_mul, ← map_mul]
  apply h_mem_hyp_3566.2.2
  intro ρ _
  set V := (A.H s.1).v s.2 ρ
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero]
    exact zero_le'
  have coeff_ne_zero_of_val_lem : ((2 : ℕ) : PadicAlgCl p) * c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (by norm_num)) hc
  have h1 : V (algebraMap _ F x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 hx0
  have h3 : V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 coeff_ne_zero_of_val_lem
  have hlg : matrixLinearDef_900 (V (algebraMap _ F x)) ≤
      matrixLinearDef_900 (V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c))) := by
    rw [(A.H s.1).norm, (A.H s.1).norm, norm_mul]
    exact Real.log_le_log (norm_pos_iff.2 hx0) hx
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c))) ≤
      IsPolynomialRingsIffPred48 (V (algebraMap _ F x)) := by
    rw [(A.H s.1).real, (A.H s.1).real]
  rw [(core_arithmetic_iff_lem_518 _ _ h1 h3).2.2.2.2.1]
  rcases hlg.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, matrix_linear_eq_lem_1488⟩

theorem core_arithmetic_prop_of_prime_lem_34 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (S : CoreArithmeticNs212 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (hδ : S.δ d = (A.H s.1).δ s.2) (h_mem_hyp_3566 : A.ConvexMeasureNs108 s (S.w d)) (IsAbsLePred118 : Set F)
    (IsTensorLiouvillePropPred10 : A.IsCoreArithmeticExistsPred140 IsAbsLePred118 s (S.w d)) (v : Valuation F Γ) (core_arithmetic_eq_lem_15176 : Place (PadicAlgCl p) v)
    (h_step_hyp_50286 : ∀ g, v g ≤ 1 ↔ (A.H s.1).u s.2 g ≤ 1) :
    CoreArithmeticNs2162 2 (PadicAlgCl p) IsAbsLePred118 (S.w d) (S.δ d) v := by
  set u := (A.H s.1).u s.2 with h_step_hyp_27284
  have hu : Place (PadicAlgCl p) u := ((A.H s.1).place s.2 IsTensorLiouvillePropPred10.1).1
  have matrix_eq_zero_lem_168 := core_arithmetic_iff_lem_368 v u core_arithmetic_eq_lem_15176 hu h_step_hyp_50286
  refine ⟨fun g hg => ⟨fun h => (h_step_hyp_50286 g).2 ((IsTensorLiouvillePropPred10.2 g hg).2.1 h), fun c hc h =>
    (IsTensorLiouvillePropPred10.2 g hg).2.2 c hc ((matrix_eq_zero_lem_168 (g - algebraMap _ F c)).2.1 h)⟩, ?_⟩
  intro g c hc h
  obtain ⟨t', core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩ := ((A.H s.1).centre s.2 g IsTensorLiouvillePropPred10.1).2 c hc ((matrix_eq_zero_lem_168 _).2.1 h)
  refine ⟨t', ?_, ?_⟩
  · rw [hδ]
    exact (matrix_eq_zero_lem_168 _).2.2 core_arithmetic_eq_lem_1284
  · rw [hδ, (A.H s.1).IsAbelianHeightsLePred24, ← map_sub]
    exact core_arithmetic_le_of_prime_norm_lem A s h_mem_hyp_3566 (t' - c * l c) c hc
      (polynomial_rings_eq_lem_2624.trans (mul_le_mul_of_nonneg_right (norm_le_of_prime_lem_28 p) (norm_nonneg _)))

theorem core_arithmetic_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (hA : A.ConvexMeasureNs1206) (hfl : IsDerivNormExistsPred D) (i : A.I) : D (A.z i) ≠ 0 := by
  obtain ⟨η, Φ, he, -, -⟩ := hA i
  intro h
  obtain ⟨c, hc⟩ := hfl.ker _ h
  exact he.free (hc ▸ isAlgebraic_algebraMap c)

end CoreArithmeticNs2132

theorem CoreArithmeticNs2132 : IsMatrixLinearEqPred1012 := by
  intro hN hS hF p _ F _ _ D hp l A h_step_hyp_23306 hfl base T hbase hT
  subst hp
  obtain ⟨t0, -⟩ := A.two A.root
  have h_step_hyp_21172 : D (A.z (A.core_arithmetic_eq_lem_4396 ⟨A.root, t0 true⟩).1) ≠ 0 := CoreArithmeticNs2132.core_arithmetic_ne_zero_of_prime_lem A h_step_hyp_23306 hfl _
  let base' : Set F := insert (A.z (A.core_arithmetic_eq_lem_4396 ⟨A.root, t0 true⟩).1) (insert 1 base)
  have hsub : ∀ g ∈ base, g ∈ base' := fun g hg =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg)
  let T' : A.I × PadicAlgCl 2 → Set F := fun s => T ((A.H s.1).δ s.2) (CoreArithmeticNs2132.primeDef_270 A s)
  obtain ⟨N⟩ := hN 2 F D l A hfl base' T' (Set.Finite.insert _ (Set.Finite.insert _ hbase))
    (fun s => hT _ _)
  have hdir : ∀ x, Nonempty (N.S x).Dir := by
    apply CoreArithmeticNs2132.core_arithmetic_nonempty_of_prime_lem_2 A N
    obtain ⟨x, d, -⟩ := N.full _ (Set.mem_insert _ _) 1
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by simpa using h_step_hyp_21172)
    exact ⟨x, ⟨d⟩⟩
  have h_mem_hyp_3566 : ∀ x (d : (N.S x).Dir), A.ConvexMeasureNs108 (N.src ⟨x, d⟩) ((N.S x).w d) :=
    fun x d => (N.convex_measure_eq_lem_4730 ⟨x, d⟩).1
  have hδ : ∀ x (d : (N.S x).Dir), (N.S x).δ d = (A.H (N.src ⟨x, d⟩).1).δ (N.src ⟨x, d⟩).2 :=
    fun x d => (N.convex_measure_eq_lem_4730 ⟨x, d⟩).2.1
  have h_exists_hyp_268 : ∀ x (d : (N.S x).Dir),
      CoreArithmeticNs2132.CoreArithmeticNs518 (A.H (N.src ⟨x, d⟩).1).toCoreArithmeticNs228 (N.src ⟨x, d⟩).2
      (CoreArithmeticNs2132.matrix_linear_exists_lem_22 A (N.src ⟨x, d⟩)).1 (CoreArithmeticNs2132.matrix_linear_exists_lem_22 A (N.src ⟨x, d⟩)).2.1
      (CoreArithmeticNs2132.matrix_linear_exists_lem_22 A (N.src ⟨x, d⟩)).2.2 :=
    fun x d => CoreArithmeticNs2132.core_arithmetic_prop_of_prime_lem_22 hS rfl A h_step_hyp_23306 _ (h_mem_hyp_3566 x d).1
  have hq : ∀ x (d : (N.S x).Dir), CoreArithmeticNs2132.primeDef_270 A (N.src ⟨x, d⟩) =
      lift (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2)
        (CoreArithmeticNs2132.matrix_linear_exists_lem_22 A (N.src ⟨x, d⟩)).1 (CoreArithmeticNs2132.matrix_linear_exists_lem_22 A (N.src ⟨x, d⟩)).2.1
        (CoreArithmeticNs2132.matrix_linear_exists_lem_22 A (N.src ⟨x, d⟩)).2.2 ((N.S x).δ d) := by
    intro x d
    rw [hδ x d]
    rfl
  have key : ∀ x (d : (N.S x).Dir),
      T ((N.S x).δ d) (CoreArithmeticNs2132.primeDef_270 A (N.src ⟨x, d⟩)) = T' (N.src ⟨x, d⟩) := by
    intro x d
    rw [hδ x d]
  have hDz : ∀ x (d : (N.S x).Dir),
      D (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) = D (A.z (N.src ⟨x, d⟩).1) := by
    intro x d
    simp
  have coeff_ne_zero_of_val_lem : ∀ x (d : (N.S x).Dir), A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2 ≠ 0 := by
    intro x d h
    have := (h_mem_hyp_3566 x d).2.1
    rw [h, map_zero] at this
    simp [IsPolynomialRingsIffPred48] at this
  refine ⟨{
    V := N.V
    finite := N.finite
    root := N.root
    S := N.S
    q := fun x d => CoreArithmeticNs2132.primeDef_270 A (N.src ⟨x, d⟩)
    frob := ?_
    Edge := N.Edge
    symm := N.symm
    kinds := ?_
    edge := ?_
    conn := N.conn
    IsSumPrimeExistsPred2 := fun x => if N.core x then {d | A.drop (N.src ⟨x, d⟩) ((N.S x).w d) ≤ 0} else {N.up x}
    height := N.height
    prop_fld_2232 := ?_
    side := ?_
    full := ?_
    marks := ?_ }, ?_, ?_⟩
  · intro x d
    try dsimp only
    rw [hq x d]
    exact CoreArithmeticNs2132.core_arithmetic_prop_of_prime_lem_28 rfl hF (N.S x) d (A.H _).toCoreArithmeticNs228 _ _ _ (h_exists_hyp_268 x d)
      (h_mem_hyp_3566 x d).2.1 (h_mem_hyp_3566 x d).2.2
  · intro x d
    try dsimp only
    rw [key x d, hq x d]
    rcases N.kinds ⟨x, d⟩ with h | h | h
    · exact Or.inl h
    · obtain ⟨R, h1, h2⟩ := CoreArithmeticNs2132.core_arithmetic_prop_of_prime_lem_64 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (h_exists_hyp_268 x d) (hδ x d) base' h
      exact Or.inr (Or.inl ⟨R, fun g hg => h1 g (hsub g hg), h2⟩)
    · exact Or.inr (Or.inr (CoreArithmeticNs2132.core_arithmetic_prop_of_prime_lem_74 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (h_exists_hyp_268 x d) (hδ x d) _ h))
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    obtain ⟨hs, len, hlen, hl⟩ := N.edge _ _ h
    refine ⟨?_, ?_, len, hlen, ?_⟩
    · try dsimp only
      rw [hδ x d, hδ x' d', hs]
    · try dsimp only
      rw [hs]
    · intro g hg
      try dsimp only at hg
      rw [key x d] at hg
      exact hl g hg
  · intro x
    obtain ⟨d0⟩ := hdir x
    refine CoreArithmeticNs2132.core_arithmetic_prop_lem_932 (N.S x)
      (A.z (N.src ⟨x, d0⟩).1 - algebraMap _ F (N.src ⟨x, d0⟩).2) ⟨?_, ?_⟩ ?_
      (fun d => A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) ?_ ?_ _ ?_ ?_
    · exact CoreArithmeticNs2132.core_arithmetic_prop_of_prime_lem_94 (N.S x) d0 (A.H _).toCoreArithmeticNs228 _ _ _ (h_exists_hyp_268 x d0) (h_mem_hyp_3566 x d0).2.1
        (h_mem_hyp_3566 x d0).2.2
    · intro g
      rw [← map_mul]
      exact (CoreArithmeticNs2132.core_arithmetic_le_lem_2858 (N.S x) d0).1 _ _
        (CoreArithmeticNs2132.core_arithmetic_le_of_prime_lem_2 (A.H _).toCoreArithmeticNs228 _ (h_mem_hyp_3566 x d0).2.2 g)
    · rw [hDz]
      exact CoreArithmeticNs2132.core_arithmetic_ne_zero_of_prime_lem A h_step_hyp_23306 hfl _
    · intro d
      refine ⟨coeff_ne_zero_of_val_lem x d, ?_⟩
      rw [hDz]
      exact CoreArithmeticNs2132.core_arithmetic_ne_zero_of_prime_lem A h_step_hyp_23306 hfl _
    · intro d g
      exact CoreArithmeticNs2132.core_arithmetic_le_of_prime_lem_2 (A.H _).toCoreArithmeticNs228 _ (h_mem_hyp_3566 x d).2.2 g
    · intro d
      rw [hDz]
      exact (N.convex_measure_eq_lem_4730 ⟨x, d⟩).2.2
    · intro d hd
      rw [hDz]
      by_cases hc : N.core x
      · simp only [hc, if_true, Set.mem_setOf_eq] at hd
        exact hd
      · simp only [hc, if_false, Set.mem_singleton_iff] at hd
        subst hd
        exact N.IsCardSumLePred6 x hc
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    rcases N.side _ _ h with ⟨hc, hu, hh⟩ | ⟨hc, hu⟩ | ⟨hc, -, -, hdr, -⟩
    · right
      refine ⟨?_, hh⟩
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
    · left
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
      rfl
    · left
      try dsimp only at hc hdr ⊢
      rw [if_pos hc]
      exact hdr
  · intro g hg h hh hD
    exact N.full g (hsub g hg) h (hsub h hh) hD
  · rintro v core_arithmetic_eq_lem_15176 ⟨g, hg, matrix_linear_eq_lem_1488⟩
    obtain ⟨i, a, core_arithmetic_prop_lem_2620, h_step_hyp_50286⟩ := A.all v core_arithmetic_eq_lem_15176 ⟨g, matrix_linear_eq_lem_1488⟩
    have h_step_hyp_17744 : IsPolynomialRingsIffPred48 ((A.H i).u a g) ≠ 0 :=
      (CoreArithmeticNs2132.core_arithmetic_iff_lem_368 v _ core_arithmetic_eq_lem_15176 ((A.H i).place a core_arithmetic_prop_lem_2620).1 h_step_hyp_50286 g).1.1 matrix_linear_eq_lem_1488
    obtain ⟨⟨x, d⟩, artin_galois_eq_lem_7136, IsTensorLiouvillePropPred10⟩ := N.marks i a core_arithmetic_prop_lem_2620 ⟨g, hsub g hg, h_step_hyp_17744⟩
    refine ⟨x, d, ?_⟩
    try dsimp only
    rw [key x d]
    rw [← artin_galois_eq_lem_7136] at IsTensorLiouvillePropPred10
    have h_iff_hyp_34 : ∀ g, v g ≤ 1 ↔ (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 g ≤ 1 := by
      rw [artin_galois_eq_lem_7136]
      exact h_step_hyp_50286
    exact CoreArithmeticNs2132.core_arithmetic_prop_of_prime_lem_34 A (N.S x) d (N.src ⟨x, d⟩) (hδ x d) (h_mem_hyp_3566 x d) _ IsTensorLiouvillePropPred10 v core_arithmetic_eq_lem_15176
      h_iff_hyp_34
  · refine ⟨fun c => c * l c, fun x d c => ?_⟩
    try dsimp only
    rw [hδ x d, (A.H _).IsAbelianHeightsLePred24]
  · rintro v core_arithmetic_eq_lem_15176 ⟨g, hg, matrix_linear_eq_lem_1488⟩
    obtain ⟨i, a, core_arithmetic_prop_lem_2620, h_step_hyp_50286⟩ := A.all v core_arithmetic_eq_lem_15176 ⟨g, matrix_linear_eq_lem_1488⟩
    have h_step_hyp_17744 : IsPolynomialRingsIffPred48 ((A.H i).u a g) ≠ 0 :=
      (CoreArithmeticNs2132.core_arithmetic_iff_lem_368 v _ core_arithmetic_eq_lem_15176 ((A.H i).place a core_arithmetic_prop_lem_2620).1 h_step_hyp_50286 g).1.1 matrix_linear_eq_lem_1488
    obtain ⟨⟨x, d⟩, artin_galois_eq_lem_7136, IsTensorLiouvillePropPred10⟩ := N.marks i a core_arithmetic_prop_lem_2620 ⟨g, hsub g hg, h_step_hyp_17744⟩
    refine ⟨x, d, (A.H i).u a, h_step_hyp_50286, ?_⟩
    try dsimp only
    rw [key x d, hq x d]
    rw [← artin_galois_eq_lem_7136] at IsTensorLiouvillePropPred10
    have hu : (A.H i).u a = (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 := by
      rw [artin_galois_eq_lem_7136]
    rw [hu]
    exact CoreArithmeticNs2132.core_arithmetic_prop_of_prime_lem_30 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _ (h_exists_hyp_268 x d)
      (hδ x d) _ IsTensorLiouvillePropPred10

end Arithmetic2.CoreArithmeticNs862
