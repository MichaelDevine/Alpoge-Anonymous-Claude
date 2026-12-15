module
public import Proofs.CoreArithmetic.CoreArithmeticNs3454DefsCoreArithmetic1592

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Corollaries.Curves Finset PowerSeries

namespace ArtinGaloisLeibnizNs

section Leibniz
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R)

theorem sum_mem_lem_852 {α : Type} (s : Finset α) (g : α → R) (n : ℕ) :
    (⇑D)^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, (⇑D)^[n] (g a) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem sum_mem_lem_10 (n : ℕ) (a b : R) :
    (⇑D)^[n] (a * b) = ∑ mvpolyPolyAbsDef_78 ∈ antidiagonal n, n.choose mvpolyPolyAbsDef_78.1 • ((⇑D)^[mvpolyPolyAbsDef_78.1] a * (⇑D)^[mvpolyPolyAbsDef_78.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => (⇑D)^[i] a * (⇑D)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_eq_mul,
      smul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

end Leibniz

section Taylor
variable {k R : Type} [CommRing k] [Field R] [CharZero R] [Algebra k R] (D : Derivation k R R)

def deriv_sum_eq_of_mvpoly_poly_lem_4 (f : R) : PowerSeries R := PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • (⇑D)^[n] f

theorem coeff_eq_zero_lem_90 (f : R) (n : ℕ) : coeff n (deriv_sum_eq_of_mvpoly_poly_lem_4 D f) = ((n.factorial : ℚ)⁻¹) • (⇑D)^[n] f :=
  coeff_mk _ _

theorem abs_eq_lem_862 {c : R} (hc : D c = 0) : deriv_sum_eq_of_mvpoly_poly_lem_4 D c = C c := by
  ext (_ | n)
  · simp [coeff_eq_zero_lem_90]
  · simp [coeff_eq_zero_lem_90, Function.iterate_succ_apply, hc]

theorem artin_galois_eq_lem_7250 (f g : R) : deriv_sum_eq_of_mvpoly_poly_lem_4 D (f + g) = deriv_sum_eq_of_mvpoly_poly_lem_4 D f + deriv_sum_eq_of_mvpoly_poly_lem_4 D g := by
  ext n
  simp [coeff_eq_zero_lem_90, iterate_map_add, smul_add]

theorem coeff_eq_lem_16 (f g : R) : deriv_sum_eq_of_mvpoly_poly_lem_4 D (f * g) = deriv_sum_eq_of_mvpoly_poly_lem_4 D f * deriv_sum_eq_of_mvpoly_poly_lem_4 D g := by
  ext n
  rw [coeff_mul, coeff_eq_zero_lem_90, sum_mem_lem_10, smul_sum]
  refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
  obtain rfl : i + j = n := mem_antidiagonal.1 hij
  have h : ((i + j).choose j : R) * i.factorial * j.factorial = (i + j).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hi : (i.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose j : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  simp only [coeff_eq_zero_lem_90, Rat.smul_def, nsmul_eq_mul, Rat.cast_inv, Rat.cast_natCast]
  rw [Nat.choose_symm_add, ← h]
  field_simp

def coreArithmeticDef_2206 : R →+* PowerSeries R where
  toFun := deriv_sum_eq_of_mvpoly_poly_lem_4 D
  map_one' := abs_eq_lem_862 D D.map_one_eq_zero
  map_mul' := coeff_eq_lem_16 D
  map_zero' := (abs_eq_lem_862 D (map_zero D)).trans (map_zero C)
  map_add' := artin_galois_eq_lem_7250 D

end Taylor

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)}

theorem artin_galois_eq_lem_2402 (p : 𝓑.WittSubspaceNs16 ⊕ ι) (f : K) (n : ℕ) :
    (⇑(P.pd p))^[n] (P.x p f) = P.x p ((⇑𝓑.D)^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, P.prop_fld_2364, ↓reduceIte]

theorem artin_galois_eq_zero_lem_406 {p q : 𝓑.WittSubspaceNs16 ⊕ ι} (h : p ≠ q) (f : K) : P.pd p (P.x q f) = 0 := by
  simp [P.prop_fld_2364, h]

theorem coeff_eq_lem_196 (p : 𝓑.WittSubspaceNs16 ⊕ ι) (f : K) : deriv_sum_eq_of_mvpoly_poly_lem_4 (P.pd p) (P.x p f) = PowerSeries.mk (coreArithmeticDef_1592 P p f) := by
  ext n
  rw [coeff_eq_zero_lem_90, coeff_mk, coreArithmeticDef_1592, artin_galois_eq_lem_2402]

theorem coeff_abs_sum_eq_lem (p : 𝓑.WittSubspaceNs16 ⊕ ι) : PowerSeries.mk (coreArithmeticDef_1592 P p 𝓑.t) = X + C (P.x p 𝓑.t) := by
  ext (_ | _ | n)
  · simp [coreArithmeticDef_1592]
  · simp [coreArithmeticDef_1592, 𝓑.prop_fld_716]
  · simp [coreArithmeticDef_1592, Function.iterate_succ_apply, 𝓑.prop_fld_716, coeff_X]

theorem sum_eq_lem_1482 [CharZero k] (𝓑 : CombinatoricsGraphNs10 k K) : ∑ l, 𝓑.dual l * 𝓑.ω l = 1 := by
  classical
  open IntermediateField in
  have : CharZero k⟮𝓑.t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮𝓑.t⟯).injective
  have : FiniteDimensional k⟮𝓑.t⟯ K := 𝓑.ω.finiteDimensional_of_finite
  have h_step_hyp_27416 : ∀ (v : K) l, 𝓑.ω.repr v l = Algebra.trace k⟮𝓑.t⟯ K (v * 𝓑.dual l) := by
    intro v l
    conv_rhs => rw [← 𝓑.ω.sum_repr v]
    simp only [sum_mul, map_sum, smul_mul_assoc, LinearMap.map_smul, 𝓑.artin_galois_eq_lem_924, smul_eq_mul, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have matrix_linear_mem_lem_1702 : ∀ y : K, Algebra.trace k⟮𝓑.t⟯ K (y * ∑ l, 𝓑.dual l * 𝓑.ω l) = Algebra.trace k⟮𝓑.t⟯ K y := by
    intro y
    rw [Algebra.trace_eq_matrix_trace 𝓑.ω y, Matrix.trace]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, h_step_hyp_27416, mul_sum, map_sum]
    exact sum_congr rfl fun l _ => by ring_nf
  by_contra coeff_ne_zero_of_val_lem
  have h0 := matrix_linear_mem_lem_1702 (∑ l, 𝓑.dual l * 𝓑.ω l - 1)⁻¹
  rw [← sub_eq_zero, ← map_sub, ← mul_sub_one, inv_mul_cancel₀ (sub_ne_zero.2 coeff_ne_zero_of_val_lem), ← map_one (algebraMap k⟮𝓑.t⟯ K),
    Algebra.trace_algebraMap, Module.finrank_eq_card_basis 𝓑.ω, nsmul_eq_mul, mul_one] at h0
  exact (Nat.cast_ne_zero.2 (Fintype.card_ne_zero)) h0

end Points

section Series
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} {Y : ArtinGaloisDefsNs P}

def ArtinGaloisLeibnizNs4 (𝒪 : WittSubspaceNs360 Y) (p : 𝓑.WittSubspaceNs16 ⊕ ι) (f : Y.E) (F : PowerSeries P.L) : Prop :=
  ∃ h : f ∈ 𝒪.O (𝒪.pt p), 𝒪.sumDef_340 p ⟨f, h⟩ = F

variable {𝒪 : WittSubspaceNs360 Y} {p : 𝓑.WittSubspaceNs16 ⊕ ι} {f g : Y.E} {F G : PowerSeries P.L}

theorem ArtinGaloisLeibnizNs4.coeff_eq_of_mvpoly_poly_lem_10 (h : ArtinGaloisLeibnizNs4 𝒪 p f F) (n : ℕ) : 𝒪.coeff p n f = coeff n F := by
  obtain ⟨hf, rfl⟩ := h
  simp [WittSubspaceNs360.coeff, hf]

theorem ArtinGaloisLeibnizNs4.convex_measure_mem_lem_14 (hF : ArtinGaloisLeibnizNs4 𝒪 p f F) (hG : ArtinGaloisLeibnizNs4 𝒪 p f G) : F = G := by
  obtain ⟨_, rfl⟩ := hF
  obtain ⟨_, rfl⟩ := hG
  rfl

theorem ArtinGaloisLeibnizNs4.add (hf : ArtinGaloisLeibnizNs4 𝒪 p f F) (hg : ArtinGaloisLeibnizNs4 𝒪 p g G) : ArtinGaloisLeibnizNs4 𝒪 p (f + g) (F + G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨add_mem hf hg, map_add (𝒪.sumDef_340 p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem ArtinGaloisLeibnizNs4.core_arithmetic_prop_lem_12 (hf : ArtinGaloisLeibnizNs4 𝒪 p f F) (hg : ArtinGaloisLeibnizNs4 𝒪 p g G) : ArtinGaloisLeibnizNs4 𝒪 p (f - g) (F - G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨sub_mem hf hg, map_sub (𝒪.sumDef_340 p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem ArtinGaloisLeibnizNs4.mul (hf : ArtinGaloisLeibnizNs4 𝒪 p f F) (hg : ArtinGaloisLeibnizNs4 𝒪 p g G) : ArtinGaloisLeibnizNs4 𝒪 p (f * g) (F * G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨mul_mem hf hg, map_mul (𝒪.sumDef_340 p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem ArtinGaloisLeibnizNs4.smul (c : P.L) (hf : ArtinGaloisLeibnizNs4 𝒪 p f F) : ArtinGaloisLeibnizNs4 𝒪 p (c • f) (c • F) := by
  obtain ⟨hf, rfl⟩ := hf
  exact ⟨Subalgebra.smul_mem _ hf c, map_smul (𝒪.sumDef_340 p) c ⟨f, hf⟩⟩

theorem artin_galois_eq_lem_8380 : ArtinGaloisLeibnizNs4 𝒪 p 1 1 := ⟨one_mem _, map_one _⟩

theorem artin_galois_eq_lem_1278 (c : P.L) : ArtinGaloisLeibnizNs4 𝒪 p (algebraMap P.L Y.E c) (C c) :=
  ⟨Subalgebra.algebraMap_mem _ c, ((𝒪.sumDef_340 p).commutes c).trans (by simp)⟩

theorem ArtinGaloisLeibnizNs4.pow (hf : ArtinGaloisLeibnizNs4 𝒪 p f F) (N : ℕ) : ArtinGaloisLeibnizNs4 𝒪 p (f ^ N) (F ^ N) := by
  induction N with
  | zero => simpa using (artin_galois_eq_lem_8380 : ArtinGaloisLeibnizNs4 𝒪 p 1 1)
  | succ N ih => simpa [pow_succ] using ih.mul hf

theorem ArtinGaloisLeibnizNs4.core_arithmetic_prop_lem_8 {α : Type} (s : Finset α) {f : α → Y.E} {F : α → PowerSeries P.L}
    (h : ∀ a ∈ s, ArtinGaloisLeibnizNs4 𝒪 p (f a) (F a)) : ArtinGaloisLeibnizNs4 𝒪 p (∑ a ∈ s, f a) (∑ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨zero_mem _, map_zero _⟩
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

variable (𝒪 p)

theorem artin_galois_eq_lem_4932 : ArtinGaloisLeibnizNs4 𝒪 p (Y.polynomial_rings_exists_lem_18 p) X := ⟨𝒪.combinatorics_graph_mem_of_prime_lem_14 p, 𝒪.prop_fld_228 p⟩

theorem artin_galois_prop_lem_670 (l : Fin (𝓑.m + 1)) :
    ArtinGaloisLeibnizNs4 𝒪 p (Y.y (𝓑.ω l)) (PowerSeries.mk (coreArithmeticDef_1592 P p (𝓑.ω l))) :=
  ⟨𝒪.coeff_mem_lem_122 p l, by ext n; rw [𝒪.coeff_eq_fld, coeff_mk, coreArithmeticDef_1592]⟩

theorem artin_galois_prop_lem_1814 (q : 𝓑.WittSubspaceNs16 ⊕ ι) :
    ArtinGaloisLeibnizNs4 𝒪 p (Y.polynomial_rings_exists_lem_18 q) (X + C (P.x p 𝓑.t - P.x q 𝓑.t)) := by
  have : Y.polynomial_rings_exists_lem_18 q = Y.polynomial_rings_exists_lem_18 p + algebraMap P.L Y.E (P.x p 𝓑.t - P.x q 𝓑.t) := by
    simp only [ArtinGaloisDefsNs.polynomial_rings_exists_lem_18, map_sub]
    ring
  rw [this]
  exact (artin_galois_eq_lem_4932 𝒪 p).add (artin_galois_eq_lem_1278 _)

theorem artin_galois_exists_lem_634 {q : 𝓑.WittSubspaceNs16 ⊕ ι} (h : p ≠ q) :
    ∃ G, ArtinGaloisLeibnizNs4 𝒪 p (Y.polynomial_rings_exists_lem_18 q)⁻¹ G ∧ G * (X + C (P.x p 𝓑.t - P.x q 𝓑.t)) = 1 := by
  have hG : ArtinGaloisLeibnizNs4 𝒪 p (Y.polynomial_rings_exists_lem_18 q)⁻¹ _ := ⟨𝒪.inv_mem p q h, rfl⟩
  refine ⟨_, hG, ?_⟩
  have h1 := hG.mul (artin_galois_prop_lem_1814 𝒪 p q)
  rw [inv_mul_cancel₀ (𝒪.prop_fld_988 q)] at h1
  exact h1.convex_measure_mem_lem_14 artin_galois_eq_lem_8380

variable {𝒪 p}

theorem ArtinGaloisLeibnizNs4.artin_galois_mem_lem_846 (h : ArtinGaloisLeibnizNs4 𝒪 p f (X * G)) : ArtinGaloisLeibnizNs4 𝒪 p (f / Y.polynomial_rings_exists_lem_18 p) G := by
  obtain ⟨hf, hfG⟩ := h
  have hmem := 𝒪.div_mem p ⟨f, hf⟩ (by rw [hfG]; simp)
  have h0 : ArtinGaloisLeibnizNs4 𝒪 p (f / Y.polynomial_rings_exists_lem_18 p) (𝒪.sumDef_340 p ⟨_, hmem⟩) := ⟨hmem, rfl⟩
  have h1 := h0.mul (artin_galois_eq_lem_4932 𝒪 p)
  rw [div_mul_cancel₀ _ (𝒪.prop_fld_988 p)] at h1
  refine ⟨hmem, mul_right_cancel₀ (X_ne_zero (R := P.L)) ?_⟩
  rw [(h1.convex_measure_mem_lem_14 ⟨hf, hfG⟩), mul_comm]

theorem ArtinGaloisLeibnizNs4.abs_eq_lem_982 : ∀ (N : ℕ) {G : PowerSeries P.L}, ArtinGaloisLeibnizNs4 𝒪 p f (X ^ N * G) →
    ArtinGaloisLeibnizNs4 𝒪 p (f / Y.polynomial_rings_exists_lem_18 p ^ N) G
  | 0, _, h => by simpa using h
  | N + 1, G, h => by
    have := (ArtinGaloisLeibnizNs4.abs_eq_lem_982 N (G := X * G) (by rwa [← mul_assoc, ← pow_succ])).artin_galois_mem_lem_846
    rwa [div_div, ← pow_succ] at this

end Series

section PolynomialRingsCharZeroNs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} {Y : ArtinGaloisDefsNs P}

theorem core_arithmetic_eq_lem_7956 (j : 𝓑.WittSubspaceNs16 ⊕ ι) (c : P.L) {g : Y.E} (hg : Y.pd j g = 0) : Y.pd j (c • g) = P.pd j c • g := by
  rw [Algebra.smul_def, Derivation.leibniz, hg, smul_zero, zero_add, Y.prop_fld_2092, smul_eq_mul, Algebra.smul_def,
    mul_comm]

theorem artin_galois_eq_lem_8548 (j : 𝓑.WittSubspaceNs16 ⊕ ι) (c : P.L) {g : Y.E} (hg : Y.pd j g = 0) (n : ℕ) :
    (⇑(Y.pd j))^[n] (c • g) = ((⇑(P.pd j))^[n] c) • g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, core_arithmetic_eq_lem_7956 j _ hg, Function.iterate_succ_apply']

theorem artin_galois_eq_lem_3254 (j p : 𝓑.WittSubspaceNs16 ⊕ ι) : Y.pd j (Y.polynomial_rings_exists_lem_18 p) = -algebraMap P.L Y.E (P.pd j (P.x p 𝓑.t)) := by
  rw [ArtinGaloisDefsNs.polynomial_rings_exists_lem_18, map_sub, Y.prop_fld_666, Y.prop_fld_2092, zero_sub]

theorem artin_galois_eq_lem_4362 {j p : 𝓑.WittSubspaceNs16 ⊕ ι} (h : Y.pd j (Y.polynomial_rings_exists_lem_18 p) = -1) (s : ℕ) :
    (⇑(Y.pd j))^[s] (Y.polynomial_rings_exists_lem_18 p)⁻¹ = s.factorial • (Y.polynomial_rings_exists_lem_18 p)⁻¹ ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz_inv, h]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    push_cast
    ring

theorem artin_galois_eq_zero_lem_146 (l : ι) (q : 𝓑.WittSubspaceNs16) : Y.pd (.inr l) (Y.kernel (.inl q)) = 0 := by
  have coeff_ne_zero_of_val_lem : (Sum.inr l : 𝓑.WittSubspaceNs16 ⊕ ι) ≠ .inl q := Sum.inr_ne_inl
  rw [ArtinGaloisDefsNs.kernel, Derivation.leibniz_div, map_sum, artin_galois_eq_lem_3254, artin_galois_eq_zero_lem_406 coeff_ne_zero_of_val_lem]
  simp [core_arithmetic_eq_lem_7956 _ _ (Y.prop_fld_666 _ _), artin_galois_eq_zero_lem_406 coeff_ne_zero_of_val_lem]

theorem matrix_linear_eq_lem_7640 (l : ι) (n : ℕ) : Y.artin_galois_exists_lem_16 l n = ∑ l', ∑ r ∈ range (n + 1), coreArithmeticDef_1592 P (.inr l) (𝓑.dual l') r •
    (Y.y (𝓑.ω l') * (Y.polynomial_rings_exists_lem_18 (.inr l))⁻¹ ^ (n - r + 1)) - ∑ j, coreArithmeticDef_334 P l n j • Y.kernel (.inl j) := by
  have hD : Y.pd (.inr l) (Y.polynomial_rings_exists_lem_18 (.inr l)) = -1 := by
    rw [artin_galois_eq_lem_3254, P.prop_fld_2364]
    simp [𝓑.prop_fld_716]
  have hA : ∀ r, (⇑(Y.pd (.inr l)))^[r] (∑ l', P.x (.inr l) (𝓑.dual l') • Y.y (𝓑.ω l')) =
      ∑ l', P.x (.inr l) ((⇑𝓑.D)^[r] (𝓑.dual l')) • Y.y (𝓑.ω l') := fun r => by
    rw [sum_mem_lem_852]
    exact sum_congr rfl fun l' _ => by rw [artin_galois_eq_lem_8548 _ _ (Y.prop_fld_666 _ _), artin_galois_eq_lem_2402]
  rw [ArtinGaloisDefsNs.artin_galois_exists_lem_16, iterate_map_sub, sum_mem_lem_852, ArtinGaloisDefsNs.kernel, div_eq_mul_inv, sum_mem_lem_10,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sub]
  simp only [hA, artin_galois_eq_lem_4362 hD, artin_galois_eq_lem_8548 _ _ (artin_galois_eq_zero_lem_146 l _)]
  congr 1
  · simp only [sum_mul, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
    have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have h : (n.choose r : Y.E) * r.factorial * (n - r).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
    have h1 : (r.factorial : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2 : ((n - r).factorial : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h3 : (n.choose r : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hr).ne'
    simp only [coreArithmeticDef_1592, Algebra.smul_def, map_mul, map_inv₀, map_natCast, eq_natCast]
    rw [← h]
    field_simp
  · rw [smul_sum]
    exact sum_congr rfl fun j _ => by rw [coreArithmeticDef_334, smul_assoc]

end PolynomialRingsCharZeroNs

section Expansion
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} {Y : ArtinGaloisDefsNs P}

theorem artin_galois_eq_lem_9294 {δ : P.L} {G : PowerSeries P.L} (hG : G * (X + C δ) = 1) (N : ℕ) :
    G ^ (N + 1) = PowerSeries.mk (coreArithmeticDef_2790 P δ (N + 1)) := by
  have hδ : δ ≠ 0 := by
    rintro rfl
    have := congrArg constantCoeff hG
    simp at this
  have h0 := congrArg (rescale (-δ⁻¹)) (mk_add_choose_mul_one_sub_pow_eq_one (S := P.L) (d := N))
  rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h0
  have hH : PowerSeries.mk (coreArithmeticDef_2790 P δ (N + 1)) =
      C (δ⁻¹ ^ (N + 1)) * rescale (-δ⁻¹) (PowerSeries.mk fun b => ((N + b).choose N : P.L)) := by
    ext b
    rw [coeff_mk, coeff_C_mul, coeff_rescale, coeff_mk, coreArithmeticDef_2790, Nat.choose_symm_add,
      show N + 1 + b - 1 = N + b by omega]
    ring
  have hX : (X + C δ) ^ (N + 1) = C (δ ^ (N + 1)) * (1 - C (-δ⁻¹) * X) ^ (N + 1) := by
    rw [map_pow, ← mul_pow, mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hδ, map_neg,
      map_one]
    ring
  have h_cont_hyp_184 : PowerSeries.mk (coreArithmeticDef_2790 P δ (N + 1)) * (X + C δ) ^ (N + 1) = 1 := by
    rw [hH, hX, mul_mul_mul_comm, ← map_mul, ← mul_pow, inv_mul_cancel₀ hδ, one_pow, map_one, one_mul, h0]
  calc G ^ (N + 1) = G ^ (N + 1) * (PowerSeries.mk (coreArithmeticDef_2790 P δ (N + 1)) * (X + C δ) ^ (N + 1)) := by
        rw [h_cont_hyp_184, mul_one]
    _ = PowerSeries.mk (coreArithmeticDef_2790 P δ (N + 1)) * (G * (X + C δ)) ^ (N + 1) := by rw [mul_pow]; ring
    _ = PowerSeries.mk (coreArithmeticDef_2790 P δ (N + 1)) := by rw [hG, one_pow, mul_one]

theorem artin_galois_prop_lem_2010 (𝒪 : WittSubspaceNs360 Y) (i : ι) (q : 𝓑.WittSubspaceNs16) :
    ArtinGaloisLeibnizNs4 𝒪 (.inr i) (Y.kernel (.inl q)) (deriv_sum_eq_of_mvpoly_poly_lem_4 (P.pd (.inr i)) (sumDef_636 P i q)) := by
  have coeff_ne_zero_of_val_lem : (Sum.inr i : 𝓑.WittSubspaceNs16 ⊕ ι) ≠ .inl q := Sum.inr_ne_inl
  obtain ⟨G, hG, hGX⟩ := artin_galois_exists_lem_634 𝒪 (.inr i) coeff_ne_zero_of_val_lem
  have hδ : P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t ≠ 0 := by
    intro h
    have := congrArg constantCoeff hGX
    simp [h] at this
  have hk := (ArtinGaloisLeibnizNs4.core_arithmetic_prop_lem_8 univ fun l _ =>
    (artin_galois_prop_lem_670 𝒪 (.inr i) l).smul (P.x (.inl q) (𝓑.dual l))).mul hG
  rw [← div_eq_mul_inv, ← ArtinGaloisDefsNs.kernel] at hk
  convert hk using 1
  have hc : ∀ f, deriv_sum_eq_of_mvpoly_poly_lem_4 (P.pd (.inr i)) (P.x (.inl q) f) = C (P.x (.inl q) f) :=
    fun f => abs_eq_lem_862 _ (artin_galois_eq_zero_lem_406 coeff_ne_zero_of_val_lem f)
  have mvpoly_poly_tot_deg_le_lem_206 : deriv_sum_eq_of_mvpoly_poly_lem_4 (P.pd (.inr i)) (sumDef_636 P i q) * (X + C (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)) =
      ∑ l, P.x (.inl q) (𝓑.dual l) • PowerSeries.mk (coreArithmeticDef_1592 P (.inr i) (𝓑.ω l)) := by
    have e1 := map_mul (coreArithmeticDef_2206 (P.pd (.inr i))) (sumDef_636 P i q) (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)
    rw [sumDef_636, div_mul_cancel₀ _ hδ, map_sum, map_sub] at e1
    simp only [map_mul] at e1
    change _ = deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ * (deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ - deriv_sum_eq_of_mvpoly_poly_lem_4 _ _) at e1
    rw [hc, coeff_eq_lem_196, coeff_abs_sum_eq_lem] at e1
    rw [← sumDef_636] at e1
    rw [map_sub, ← add_sub_assoc, ← e1]
    refine sum_congr rfl fun l _ => ?_
    change deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ * deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ = _
    rw [hc, coeff_eq_lem_196, smul_eq_C_mul]
  calc deriv_sum_eq_of_mvpoly_poly_lem_4 (P.pd (.inr i)) (sumDef_636 P i q)
      = deriv_sum_eq_of_mvpoly_poly_lem_4 (P.pd (.inr i)) (sumDef_636 P i q) * ((X + C (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)) * G) := by
        rw [mul_comm _ G, hGX, mul_one]
    _ = _ := by rw [← mul_assoc, mvpoly_poly_tot_deg_le_lem_206]

end Expansion

section IsDiffOnDiffMatrixEventuallyPred
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type}
  [DecidableEq ι] {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} {Y : ArtinGaloisDefsNs P}

theorem coeff_eq_lem_126 (𝒪 : WittSubspaceNs360 Y) {l i : ι} (hli : l ≠ i) (n j : ℕ) :
    𝒪.coeff (.inr i) j (Y.artinGaloisDef_366 l n i) = sumDef_64 P l n i j := by
  have coeff_ne_zero_of_val_lem : (Sum.inr i : 𝓑.WittSubspaceNs16 ⊕ ι) ≠ .inr l := fun h => hli (Sum.inr_injective h).symm
  obtain ⟨G, hG, hGX⟩ := artin_galois_exists_lem_634 𝒪 (.inr i) coeff_ne_zero_of_val_lem
  have hs := (ArtinGaloisLeibnizNs4.core_arithmetic_prop_lem_8 univ fun l' _ => ArtinGaloisLeibnizNs4.core_arithmetic_prop_lem_8 (range (n + 1)) fun r _ =>
      ((artin_galois_prop_lem_670 𝒪 (.inr i) l').mul (hG.pow (n - r + 1))).smul
        (coreArithmeticDef_1592 P (.inr l) (𝓑.dual l') r)).core_arithmetic_prop_lem_12
    (ArtinGaloisLeibnizNs4.core_arithmetic_prop_lem_8 univ fun q _ => (artin_galois_prop_lem_2010 𝒪 i q).smul (coreArithmeticDef_334 P l n q))
  rw [← matrix_linear_eq_lem_7640] at hs
  simp only [ArtinGaloisDefsNs.artinGaloisDef_366, hli, ↓reduceIte, sub_zero, hs.coeff_eq_of_mvpoly_poly_lem_10, sumDef_64]
  simp only [map_sub, map_sum, coeff_smul, smul_eq_mul, coeff_eq_zero_lem_90, artin_galois_eq_lem_9294 hGX, coeff_mul,
    coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem coeff_eq_lem_932 [CharZero k] (𝒪 : WittSubspaceNs360 Y) (i : ι) (n j : ℕ) :
    𝒪.coeff (.inr i) j (Y.artinGaloisDef_366 i n i) = sumDef_64 P i n i j := by
  have hπ : Y.polynomial_rings_exists_lem_18 (.inr i) ≠ 0 := 𝒪.prop_fld_988 _
  set T := fun f => PowerSeries.mk (coreArithmeticDef_1592 P (.inr i) f) with hT
  set Q := ∑ q, coreArithmeticDef_334 P i n q • (X ^ (n + 1) * deriv_sum_eq_of_mvpoly_poly_lem_4 (P.pd (.inr i)) (sumDef_636 P i q)) with hQ
  set F := (∑ l', ∑ r ∈ range (n + 1), coreArithmeticDef_1592 P (.inr i) (𝓑.dual l') r • (T (𝓑.ω l') * X ^ r)) - Q - 1
    with hF
  have hs : ArtinGaloisLeibnizNs4 𝒪 (.inr i) (Y.polynomial_rings_exists_lem_18 (.inr i) ^ (n + 1) * Y.artinGaloisDef_366 i n i) F := by
    have h := ((ArtinGaloisLeibnizNs4.core_arithmetic_prop_lem_8 univ fun l' _ => ArtinGaloisLeibnizNs4.core_arithmetic_prop_lem_8 (range (n + 1)) fun r _ =>
      ((artin_galois_prop_lem_670 𝒪 (.inr i) l').mul ((artin_galois_eq_lem_4932 𝒪 (.inr i)).pow r)).smul
        (coreArithmeticDef_1592 P (.inr i) (𝓑.dual l') r)).core_arithmetic_prop_lem_12
      (ArtinGaloisLeibnizNs4.core_arithmetic_prop_lem_8 univ fun q _ => (((artin_galois_eq_lem_4932 𝒪 (.inr i)).pow (n + 1)).mul
        (artin_galois_prop_lem_2010 𝒪 i q)).smul (coreArithmeticDef_334 P i n q))).core_arithmetic_prop_lem_12 artin_galois_eq_lem_8380
    convert h using 1
    simp only [ArtinGaloisDefsNs.artinGaloisDef_366, ↓reduceIte, matrix_linear_eq_lem_7640, mul_sub, mul_sum, mul_smul_comm]
    congr 1
    · congr 1
      refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
      have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
      rw [show n + 1 = r + (n - r + 1) by omega, pow_add, inv_pow]
      field_simp
    · rw [← mul_pow, mul_inv_cancel₀ hπ, one_pow]
  have h_sum_hyp_218 : ∀ l', X ^ (n + 1) ∣ T (𝓑.dual l') -
      ∑ r ∈ range (n + 1), C (coreArithmeticDef_1592 P (.inr i) (𝓑.dual l') r) * X ^ r := by
    intro l'
    rw [X_pow_dvd_iff]
    intro m hm
    simp [hT, mem_range.2 hm]
  have matrix_linear_le_lem_796 : ∑ l', T (𝓑.dual l') * T (𝓑.ω l') = 1 := by
    have e := congrArg (coreArithmeticDef_2206 (P.pd (.inr i)) ∘ P.x (.inr i)) (sum_eq_lem_1482 𝓑)
    simp only [Function.comp_apply, map_sum, map_mul, map_one] at e
    rw [← e]
    exact sum_congr rfl fun l' _ => by simp only [hT]; rw [← coeff_eq_lem_196, ← coeff_eq_lem_196]; rfl
  have hdvd : X ^ (n + 1) ∣ F := by
    have e : F = ∑ l', (∑ r ∈ range (n + 1), C (coreArithmeticDef_1592 P (.inr i) (𝓑.dual l') r) * X ^ r -
        T (𝓑.dual l')) * T (𝓑.ω l') - Q := by
      simp only [hF, sub_mul, sum_sub_distrib, matrix_linear_le_lem_796, sum_mul]
      rw [sub_right_comm]
      congr 2
      exact sum_congr rfl fun l' _ => sum_congr rfl fun r _ => by rw [smul_eq_C_mul]; ring
    rw [e]
    refine dvd_sub (dvd_sum fun l' _ => dvd_mul_of_dvd_left ?_ _) (dvd_sum fun q _ => ?_)
    · rw [← dvd_neg, neg_sub]
      exact h_sum_hyp_218 l'
    · rw [smul_eq_C_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨F', hF'⟩ := hdvd
  have h := (hF' ▸ hs).abs_eq_lem_982 (n + 1)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hπ)] at h
  rw [h.coeff_eq_of_mvpoly_poly_lem_10, ← coeff_X_pow_mul F' (n + 1) j, ← hF', hF, hQ, sumDef_64]
  simp only [↓reduceIte, map_sub, map_sum, coeff_smul, smul_eq_mul, coeff_X_pow_mul, coeff_eq_zero_lem_90, coeff_one,
    hT, coeff_mul_X_pow', coeff_mk]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
  congr 1
  refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
  have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
  have hle : r ≤ j + (n + 1) := by omega
  simp only [hle, ↓reduceIte, show j + (n + 1) - r = j + n + 1 - r by omega]

end IsDiffOnDiffMatrixEventuallyPred

end ArtinGaloisLeibnizNs

open ArtinGaloisLeibnizNs in
theorem artin_galois_eq_lem_4996 : ArtinGaloisLeibnizNs := by
  intro k K _ _ _ _ 𝓑 ι _ P Y 𝒪 l n i j
  by_cases h : l = i
  · subst h
    exact coeff_eq_lem_932 𝒪 l n j
  · exact coeff_eq_lem_126 𝒪 h n j

end Arithmetic2.CoreArithmeticNs3454
