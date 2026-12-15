import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1452Std
import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLinearLe
set_option autoImplicit false
noncomputable section

namespace PureShimura.MatrixLinearNs1452.MatrixLinearXNs
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R] {Λ : ArtinGaloisFramesNs l} {A : Subring R} {Ψ h_step_hyp_19362 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : CoreArithmeticNs1920 n R}

variable (H R) in
structure CoreArithmeticNs654 : Prop extends ArtinGaloisNs636 H R where
  submodule_eq_lem_354 : Std H
  artin_galois_exists_lem_268 : ∀ i j, H.wt i ≠ 0 → H.wt i + H.wt j = 0 → ∃ m ν, MatrixLinearNs510 H i j m ν ∧ IsUnit (m : R)
  sep : ∀ a b k, H.wt a k - H.wt b k ≠ 0 → IsUnit ((H.wt a k - H.wt b k : ℤ) : R)
  str : ∀ i a b, H.L.c i a b ≠ 0 → IsUnit ((H.L.c i a b : ℤ) : R)
theorem MatrixLinearStruct130 (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → CoreArithmeticNs654 H R := by
  choose m ν hc using fun p : {p : Fin n × Fin n // H.wt p.1 ≠ 0 ∧ H.wt p.1 + H.wt p.2 = 0} => σ.artin_galois_exists_lem_268 p.2.1 p.2.2
  obtain ⟨c1, h1⟩ := Finite.exists_le fun p => (m p).natAbs
  obtain ⟨c2, h2⟩ := Finite.exists_le fun p : Fin n × Fin n × Fin l => (H.wt p.1 p.2.2 - H.wt p.2.1 p.2.2).natAbs
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := Finite.exists_le fun p : Fin n × Fin n × Fin n => (H.L.c p.1 p.2.1 p.2.2).natAbs
  exact ⟨(PureShimura.matrix_linear_mem_lem_2370 H.L ℤ).det.natAbs + 3 + c1 + c2 + matrix_linear_eq_lem_12938, fun c hk R _ h => ⟨σ.tac_step_4 (by omega) h, σ,
    fun i j a b => ⟨_, _, hc ⟨(i, j), a, b⟩, val_mem_lem_76 h (hc _).ne ((h1 _).trans (by omega))⟩,
    fun a b k e => val_mem_lem_76 h e ((h2 (a, b, k)).trans (by omega)), fun i a b e => val_mem_lem_76 h e ((h3 (i, a, b)).trans (by omega))⟩⟩
theorem CoreArithmeticNs654.map (γ : CoreArithmeticNs654 H R) {R' : Type} [CommRing R'] (φ : R →+* R') : CoreArithmeticNs654 H R' := by
  have k : ∀ {z : ℤ}, IsUnit (z : R) → IsUnit (z : R') := fun h => by simpa using h.map φ
  refine ⟨⟨map_ofNat φ 2 ▸ γ.two.map φ, map_ofNat φ 3 ▸ γ.three.map φ, ?_, fun i hi => ?_⟩, γ.submodule_eq_lem_354,
    fun i j a b => let ⟨m, ν, c, d⟩ := γ.artin_galois_exists_lem_268 i j a b; ⟨m, ν, c, k d⟩, fun a b s e => k (γ.sep a b s e), fun a b s e => k (γ.str a b s e)⟩
  · rw [det_le_lem_38]; exact k (det_le_lem_38 (H := H) (R := R) ▸ γ.matrix_linear_mem_lem_2370)
  · have := congrArg (Int.castRingHom R').mapMatrix (γ.submodule_eq_lem_354.convexMeasureDef_696 i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from deriv_coeff_nat_deg_eq_lem_10 i] at this
    rw [deriv_coeff_nat_deg_eq_lem_10]; exact this
theorem matrix_linear_eq_lem_3368 (σ : Std H) (i) : ∃ j, H.wt i + H.wt j = 0 := (σ.matrix_linear_eq_lem_3368 i).imp fun _ h => h.1
theorem matrix_linear_eq_zero_lem_1654 (e : H.wt i + H.wt j = 0) (ν) : H.wt j ⬝ᵥ ν = -(H.wt i ⬝ᵥ ν) := by rw [eq_neg_of_add_eq_zero_right e, neg_dotProduct]
theorem artin_galois_mem_lem_760 (e : H.wt i + H.wt j = 0) (h : H.wt i ∈ Λ) : H.wt j ∈ Λ := by rw [eq_neg_of_add_eq_zero_right e]; exact neg_mem h
theorem matrix_linear_ne_zero_lem_768 (e : H.wt i + H.wt j = 0) (h : H.wt i ≠ 0) : H.wt j ≠ 0 := fun a => h (by simpa [a] using e)
theorem matrix_linear_exists_lem_420 (h : H.wt i ⬝ᵥ ν ≠ 0) : H.wt i ≠ 0 := fun a => h (by rw [a, zero_dotProduct])
theorem ideal_prime_eq_zero_lem (c : MatrixLinearNs510 H i j m ν) {a} (h : 0 < H.wt a ⬝ᵥ ν) : ∃ b, H.L.c i a b ≠ 0 := by
  by_contra! e
  have := congrFun (congrFun c.matrix_linear_le_of_matrix_lem_2 a) a
  have z : ∀ b, H.L.c i b a = 0 := fun b => by_contra fun f => by
    have := (c.IsMvpolyPolyCardExistsPred10 b).2; rw [H.matrixLinearDef_1292 _ _ _ f, add_dotProduct, c.two] at this; omega
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply_eq] at this
  simp [e, z, c.ne, h.ne'] at this
theorem mid (c : MatrixLinearNs510 H i j m ν) : ∃ a, H.L.c i a j ≠ 0 := by
  by_contra! e
  have := congrFun (congrFun c.matrix_linear_le_of_matrix_lem_2 i) i
  rw [H.L.jac, Finset.sum_eq_zero fun k _ => by rw [e, zero_smul], Matrix.smul_apply, Matrix.smul_apply, diagonal_apply_eq,
    c.two] at this
  simp [c.ne] at this
theorem matrix_linear_ne_zero_lem_756 (hi : H.wt i = 0) {a b} (h : H.L.c i a b ≠ 0) : a = b ∧ H.wt a ≠ 0 := by
  have k : ∀ {i a b}, H.wt i = 0 → H.L.c i a b ≠ 0 → a = b := fun {i a b} hi h => by_contra fun e => h (by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (H.matrix_linear_eq_lem_7380 i b hi)
    simpa [deriv_coeff_nat_deg_eq_lem_10, e, eq_comm] using congrFun ht a)
  obtain rfl := k hi h
  refine ⟨rfl, fun e => ?_⟩
  obtain rfl := k e (a := a) (b := i) fun f => h (by rw [H.L.alt, f, neg_zero])
  have := H.L.alt a a a
  omega
theorem matrix_linear_eq_zero_lem_36 (i) : ad H.L R (Pi.single i 1) *ᵥ Pi.single i 1 = 0 := funext fun a => by
  have := H.L.alt i i a
  simp [deriv_coeff_nat_deg_eq_lem_10, show H.L.c i a i = 0 by omega]
theorem suppSumDef (h : ∀ a, a ≠ i → g a j = 0) : g *ᵥ Pi.single j 1 = g i j • (Pi.single i 1 : IsPolynomialRingsEqPred490 n R) := funext fun a => by
  by_cases e : a = i
  · simp [e]
  · simp [e, h a e]
theorem matrix_linear_eq_lem_9580 (d : Fin n → R) (i) : diagonal d *ᵥ Pi.single i 1 = d i • (Pi.single i 1 : IsPolynomialRingsEqPred490 n R) := by
  rw [suppSumDef (g := diagonal d) (i := i) fun a h => diagonal_apply_ne _ h, diagonal_apply_eq]

def complex_analytic_eq_lem_4 (u : Fin l → Rˣ) (v : Fin l → ℤ) : Rˣ := ∏ k, u k ^ v k
variable {u : Fin l → Rˣ}
theorem matrix_linear_eq_lem_9764 (u : Fin l → Rˣ) (v w) : complex_analytic_eq_lem_4 u (v + w) = complex_analytic_eq_lem_4 u v * complex_analytic_eq_lem_4 u w := by simp [complex_analytic_eq_lem_4, _root_.zpow_add, Finset.prod_mul_distrib]
theorem matrix_linear_eq_lem_5506 (u : Fin l → Rˣ) : complex_analytic_eq_lem_4 u 0 = 1 := by simp [complex_analytic_eq_lem_4]
theorem matrix_linear_eq_lem_3816 (u u' : Fin l → Rˣ) (v) : complex_analytic_eq_lem_4 (u * u') v = complex_analytic_eq_lem_4 u v * complex_analytic_eq_lem_4 u' v := by simp [complex_analytic_eq_lem_4, mul_zpow, Finset.prod_mul_distrib]
theorem matrix_linear_mem_lem_1168 (u : Fin l → Rˣ) (k) : complex_analytic_eq_lem_4 u (Pi.single k 1) = u k := by
  rw [complex_analytic_eq_lem_4, Finset.prod_eq_single k (fun b _ h => by simp [h]) (by simp)]; simp
theorem matrix_linear_mem_lem_1000 {S : Subgroup Rˣ} (h : ∀ k, u k ∈ S) (v) : complex_analytic_eq_lem_4 u v ∈ S := prod_mem fun k _ => zpow_mem (h k) _
theorem sum_prod_mem_lem_58 (ν v : Fin l → ℤ) (w : Rˣ) : complex_analytic_eq_lem_4 (fun k => w ^ ν k) v = w ^ (v ⬝ᵥ ν) := by
  have : ∀ (s : Finset (Fin l)) (f : Fin l → ℤ), w ^ (∑ k ∈ s, f k) = ∏ k ∈ s, w ^ f k := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, _root_.zpow_add, ih]
  simp only [complex_analytic_eq_lem_4, dotProduct, this, ← _root_.zpow_mul, mul_comm]
variable (H) in
def artin_galois_eq_lem_1714 (u : Fin l → Rˣ) : CoreArithmeticNs1920 n R := diagonal fun a => (complex_analytic_eq_lem_4 u (H.wt a) : R)
theorem matrix_linear_eq_lem_1886 (u u' : Fin l → Rˣ) : artin_galois_eq_lem_1714 H u * artin_galois_eq_lem_1714 H u' = artin_galois_eq_lem_1714 H (u * u') := by simp [artin_galois_eq_lem_1714, matrix_linear_eq_lem_3816]
theorem matrix_linear_eq_lem_3598 : artin_galois_eq_lem_1714 H (1 : Fin l → Rˣ) = 1 := by simp [artin_galois_eq_lem_1714, complex_analytic_eq_lem_4]
theorem matrix_linear_eq_lem_11394 (u : Fin l → Rˣ) : artin_galois_eq_lem_1714 H u * artin_galois_eq_lem_1714 H u⁻¹ = 1 := by rw [matrix_linear_eq_lem_1886, mul_inv_cancel, matrix_linear_eq_lem_3598]
theorem matrix_linear_iff_lem_662 (ν) (w : Rˣ) : H.tensorPower ν w = artin_galois_eq_lem_1714 H fun k => w ^ ν k := by simp only [ArtinGaloisNs1828.tensorPower, artin_galois_eq_lem_1714, sum_prod_mem_lem_58]
theorem coeff_iff_lem_50 : g ∈ T H A ↔ ∃ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) ∧ g = artin_galois_eq_lem_1714 H u := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold T at h
    induction h using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨ν, w, a, b, rfl⟩ := h
      exact ⟨_, fun k => zpow_mem (show w ∈ A.toSubmonoid.units from ⟨a, b⟩) _, matrix_linear_iff_lem_662 ν w⟩
    | one => exact ⟨1, fun _ => one_mem _, matrix_linear_eq_lem_3598.symm⟩
    | mul _ _ _ _ a b =>
      obtain ⟨u, a, rfl⟩ := a
      obtain ⟨v, b, rfl⟩ := b
      exact ⟨u * v, fun k => mul_mem (a k) (b k), matrix_linear_eq_lem_1886 u v⟩
  · rintro ⟨u, h, rfl⟩
    have : ∀ s : Finset (Fin l), (diagonal fun a => ((∏ k ∈ s, u k ^ H.wt a k : Rˣ) : R)) ∈ T H A := fun s => by
      induction s using Finset.cons_induction with
      | empty => simpa using one_mem _
      | cons k s _ ih =>
        have m : H.tensorPower (Pi.single k 1) (u k) ∈ T H A := Submonoid.subset_closure ⟨Pi.single k 1, u k, (h k).1, (h k).2, rfl⟩
        convert mul_mem m ih using 1
        simp only [ArtinGaloisNs1828.tensorPower, diagonal_mul_diagonal, Finset.prod_cons, Units.val_mul, dotProduct_single, mul_one]
    exact this _
theorem matrix_linear_mem_lem_2716 (u : Fin l → Rˣ) : artin_galois_eq_lem_1714 H u ∈ T H (⊤ : Subring R) := coeff_iff_lem_50.2 ⟨u, fun _ => ⟨trivial, trivial⟩, rfl⟩
theorem matrix_eq_zero_lem_176 (u : Fin l → Rˣ) (i) : artin_galois_eq_lem_1714 H u * ad H.L R (Pi.single i 1) = (complex_analytic_eq_lem_4 u (H.wt i) : R) • (ad H.L R (Pi.single i 1) * artin_galois_eq_lem_1714 H u) := by
  rw [deriv_coeff_nat_deg_eq_lem_10]; ext a b
  by_cases e : H.L.c i a b = 0
  · simp [artin_galois_eq_lem_1714, e]
  · simp only [artin_galois_eq_lem_1714, diagonal_mul, mul_diagonal, Matrix.smul_apply, H.matrixLinearDef_1292 _ _ _ e, matrix_linear_eq_lem_9764, Units.val_mul, smul_eq_mul]; ring
theorem matrix_linear_ne_zero_lem_616 (u : Fin l → Rˣ) : MatrixLinearNs2814 H.L (artin_galois_eq_lem_1714 H u) := polynomial_rings_prop_lem_102 fun i => by
  rw [matrix_eq_zero_lem_176, artin_galois_eq_lem_1714, matrix_linear_eq_lem_9580, matrix_linear_eq_zero_lem_1314, smul_mul_assoc]

theorem matrix_linear_ne_zero_lem_592 {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Ψ) (ha : a ∈ A) : x H i a ∈ U H A Ψ := Submonoid.subset_closure ⟨i, h, h', a, ha, rfl⟩
theorem matrix_linear_ne_zero_lem_324 (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ h_step_hyp_19362) : g ∈ U H A h_step_hyp_19362 :=
  (show U H A Ψ ≤ U H A h_step_hyp_19362 from Submonoid.closure_mono fun _ ⟨i, a, b, c⟩ => ⟨i, a, h i a b, c⟩) hg
theorem matrix_linear_mem_lem_1288 (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν) : g ∈ CoreArithmeticNs3786 H Λ A ν := matrix_linear_ne_zero_lem_324 hg h
theorem matrix_linear_ne_zero_lem_222 (h : g ∈ T H A) : g ∈ G H Λ A := (le_sup_left : T H A ≤ T H A ⊔ U H A Λ) h
theorem matrix_linear_le_lem_2054 {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Λ) (ha : a ∈ A) : x H i a ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (matrix_linear_ne_zero_lem_592 h h' ha)
theorem matrix_linear_le_lem_2096 (h : g ∈ CoreArithmeticNs3786 H Λ A ν) : g ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (matrix_linear_ne_zero_lem_324 h fun _ _ a => a.1)
theorem matrix_linear_mem_lem_2126 {a : R} (h' : H.wt i ∈ Λ) (h : 0 < H.wt i ⬝ᵥ ν) (ha : a ∈ A) : x H i a ∈ CoreArithmeticNs3786 H Λ A ν :=
  matrix_linear_ne_zero_lem_592 (Ψ := {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}) (matrix_linear_exists_lem_420 h.ne') ⟨h', h⟩ ha
theorem matrix_linear_prop_lem_938 {P : CoreArithmeticNs1920 n R → Prop} (o : P 1) (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, P (x H i a))
    (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ U H A Ψ) : P g := by
  let S : Submonoid (CoreArithmeticNs1920 n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, o⟩
  have : U H A Ψ ≤ S := Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d)
  exact this h
theorem matrix_linear_prop_lem_2156 {P : CoreArithmeticNs1920 n R → Prop} (t : ∀ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) → P (artin_galois_eq_lem_1714 H u))
    (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, P (x H i a)) (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ G H Λ A) : P g := by
  let S : Submonoid (CoreArithmeticNs1920 n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, by
    show P 1; rw [← matrix_linear_eq_lem_3598 (H := H)]; exact t 1 fun _ => one_mem _⟩
  have : G H Λ A ≤ S := sup_le (fun _ h => by obtain ⟨u, a, rfl⟩ := coeff_iff_lem_50.1 h; exact t u a)
    (Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d))
  exact this h
theorem convex_measure_prop_lem_922 {A' : Subring R} (k : A ≤ A') (h : g ∈ G H Λ A) : g ∈ G H Λ A' :=
  matrix_linear_prop_lem_2156 (P := (· ∈ G H Λ A')) (fun u a => matrix_linear_ne_zero_lem_222 (coeff_iff_lem_50.2 ⟨u, fun s => ⟨k (a s).1, k (a s).2⟩, rfl⟩)) (fun _ a b _ c => matrix_linear_le_lem_2054 a b (k c))
    (fun _ _ => mul_mem) h
theorem matrix_linear_exists_lem_638 (S : Submonoid (CoreArithmeticNs1920 n R)) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, ∃ y ∈ S, g * x H i a = y * g)
    (hu : g' ∈ U H A Ψ) : ∃ y ∈ S, g * g' = y * g :=
  matrix_linear_prop_lem_938 (P := fun u => ∃ y ∈ S, g * u = y * g) ⟨1, one_mem _, by simp⟩ h (fun a b ⟨y, core_arithmetic_le_lem_1694, y2⟩ ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ =>
    ⟨y * z, mul_mem core_arithmetic_le_lem_1694 matrix_linear_mem_lem_1776, by rw [← mul_assoc, y2, mul_assoc, matrix_linear_ne_zero_lem_38, mul_assoc]⟩) hu
theorem matrix_linear_exists_lem_478 (h : g ∈ T H A) : ∃ g' ∈ T H A, g * g' = 1 := by
  obtain ⟨u, a, rfl⟩ := coeff_iff_lem_50.1 h
  exact ⟨_, coeff_iff_lem_50.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩, matrix_linear_eq_lem_11394 u⟩
theorem matrix_linear_eq_lem_7682 (γ : ArtinGaloisNs636 H R) (h : H.wt i ≠ 0) (a : R) : x H i a * x H i (-a) = 1 := by rw [γ.coeff_abs_exists_lem_6 h, add_neg_cancel, matrix_linear_ne_zero_lem_14]
theorem matrix_linear_exists_lem_1462 {a b a' b' : CoreArithmeticNs1920 n R} (h : a * a' = 1) (h' : b * b' = 1) : a * b * (b' * a') = 1 := by
  rw [mul_assoc, ← mul_assoc b, h', one_mul, h]
theorem combinatorics_graph_eq_lem_2150 (γ : ArtinGaloisNs636 H R) (h : g ∈ U H A Ψ) : ∃ g' ∈ U H A Ψ, g * g' = 1 :=
  matrix_linear_prop_lem_938 (P := fun g => ∃ g' ∈ U H A Ψ, g * g' = 1) ⟨1, one_mem _, one_mul _⟩ (fun _ a b c d => ⟨_, matrix_linear_ne_zero_lem_592 a b (neg_mem d), matrix_linear_eq_lem_7682 γ a c⟩)
    (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, matrix_linear_exists_lem_1462 b d⟩) h
theorem matrix_linear_exists_lem_162 (γ : ArtinGaloisNs636 H R) (h : g ∈ G H Λ A) : ∃ g' ∈ G H Λ A, g * g' = 1 :=
  matrix_linear_prop_lem_2156 (P := fun g => ∃ g' ∈ G H Λ A, g * g' = 1) (fun u a => ⟨_, matrix_linear_ne_zero_lem_222 (coeff_iff_lem_50.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩), matrix_linear_eq_lem_11394 u⟩)
    (fun _ a b c d => ⟨_, matrix_linear_le_lem_2054 a b (neg_mem d), matrix_linear_eq_lem_7682 γ a c⟩) (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, matrix_linear_exists_lem_1462 b d⟩) h
theorem matrix_linear_mem_lem_466 (γ : ArtinGaloisNs636 H R) (h : g ∈ G H Λ A) : MatrixLinearNs2814 H.L g :=
  matrix_linear_prop_lem_2156 (fun u _ => matrix_linear_ne_zero_lem_616 u) (fun _ a _ c _ => γ.matrix_linear_eq_lem_4884 a c) (fun _ _ => MatrixLinearNs2814.mul) h
theorem matrix_linear_mem_lem_1052 (h : 0 ∈ Ψ) (d : Fin n → R) : diagonal d ∈ PolynomialRingsNs1658 H R Ψ := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e] using h)
theorem matrix_linear_mem_lem_1222 (h : g ∈ G H Λ A) : g ∈ PolynomialRingsNs1658 H R Λ :=
  matrix_linear_prop_lem_2156 (P := (· ∈ PolynomialRingsNs1658 H R Λ)) (fun _ _ => matrix_linear_mem_lem_1052 (zero_mem Λ) _) (fun i _ b c _ => by
    show x H i c ∈ _
    rw [x, pow_two (ad H.L R (Pi.single i 1))]
    exact add_mem (add_mem (matrix_linear_mem_lem_1052 (zero_mem Λ) _) (Submodule.smul_mem _ _ (matrix_linear_eq_zero_lem_1540 b)))
      (Submodule.smul_mem _ _ (matrix_abs_lt_lem_56 (matrix_linear_eq_zero_lem_1540 b) (matrix_linear_eq_zero_lem_1540 b) fun _ a _ b => add_mem a b)))
    (fun _ _ a b => matrix_abs_lt_lem_56 a b fun _ a _ b => add_mem a b) h
theorem matrix_linear_mem_lem_2114 (h2 : IsUnit (2 : A)) (h : g ∈ G H Λ A) (a b) : g a b ∈ A := by
  obtain ⟨g, -, rfl⟩ := (core_arithmetic_eq_of_inj_lem_56 A h2 Λ).ge h
  exact (g a b).2

theorem CoreArithmeticNs654.tor (γ : CoreArithmeticNs654 H R) (h : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (s : g ∈ PolynomialRingsNs1658 H R {0}) (ha : ∀ i, g i i ∈ A) : g ∈ T H A := by
  have s1 : ∀ a b, H.wt a ≠ H.wt b → g a b = 0 := fun a b f => s a b (sub_ne_zero.2 f)
  have s2 : ∀ a b, H.wt a ≠ 0 → a ≠ b → g a b = 0 := fun a b f k => s1 a b fun z => k (H.one a b z f)
  have witt_subspace_eq_lem_2272 : ∀ a b, H.wt b ≠ 0 → a ≠ b → g a b = 0 := fun a b f k => s1 a b fun z => k (H.one b a z.symm f).symm
  have c0 : ∀ i, H.wt i = 0 → g *ᵥ Pi.single i 1 = Pi.single i 1 := fun i hi => sub_eq_zero.1 (γ.inj (by
    have d : ad H.L R (Pi.single i 1) = diagonal fun a => (H.L.c i a a : R) := by
      rw [deriv_coeff_nat_deg_eq_lem_10]; ext a b
      by_cases f : a = b
      · simp [f]
      · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (matrix_linear_ne_zero_lem_756 hi z).1]
    have z : ∀ a, H.wt a = 0 → H.L.c i a a = 0 := fun a f => by_contra fun z => (matrix_linear_ne_zero_lem_756 hi z).2 f
    rw [matrix_linear_eq_lem_7996, h.matrix_linear_eq_lem_11628 e, show g * ad H.L R (Pi.single i 1) = ad H.L R (Pi.single i 1) * g from ?_, mul_assoc, e, mul_one, sub_self]
    rw [d]; ext a b
    rw [mul_diagonal, diagonal_mul]
    by_cases f : a = b
    · rw [f, mul_comm]
    by_cases f1 : H.wt a = 0
    · by_cases f2 : H.wt b = 0
      · simp [z a f1, z b f2]
      · simp [witt_subspace_eq_lem_2272 a b f2 f]
    · simp [s2 a b f1 f]))
  have d0 : ∀ a b, a ≠ b → g a b = 0 := fun a b f => by
    by_cases f2 : H.wt b = 0
    · simpa [f] using congrFun (c0 b f2) a
    · exact witt_subspace_eq_lem_2272 a b f2 f
  have d1 : ∀ a, H.wt a = 0 → g a a = 1 := fun a f => by simpa using congrFun (c0 a f) a
  obtain ⟨d, rfl⟩ : ∃ d, g = diagonal d := ⟨fun a => g a a, Matrix.ext fun a b => by
    by_cases f : a = b
    · simp [f]
    · simp [f, d0 a b f]⟩
  simp only [diagonal_apply_eq] at d1 ha
  have mu : ∀ {i a b}, H.L.c i a b ≠ 0 → d a = d i * d b := fun {i a b} f => (γ.str _ _ _ f).mul_left_cancel (by
    have := h (Pi.single i 1)
    rw [matrix_linear_eq_lem_9580, matrix_linear_eq_zero_lem_1314, deriv_coeff_nat_deg_eq_lem_10] at this
    have := congrFun (congrFun this a) b
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, map_apply, diagonal_apply_eq, smul_eq_mul] at this
    linear_combination this)
  have op : ∀ {i j}, H.wt i + H.wt j = 0 → d i * d j = 1 := fun {i j} f => by
    by_cases z : H.wt i = 0
    · rw [d1 i z, d1 j (by simpa [z] using f), one_mul]
    obtain ⟨_, _, c, -⟩ := γ.artin_galois_exists_lem_268 i j z f
    obtain ⟨a, k⟩ := mid c
    rw [← mu k, d1 a ((H.matrixLinearDef_1292 _ _ _ k).trans f)]
  choose b hb using γ.submodule_eq_lem_354.base.1
  choose o ho using matrix_linear_eq_lem_3368 γ.submodule_eq_lem_354
  let u : Fin l → Rˣ := fun k => ⟨d (b k), d (o (b k)), op (ho _), (mul_comm _ _).trans (op (ho _))⟩
  have matrix_linear_eq_lem_8260 : ∀ {i j}, H.wt i + H.wt j = 0 → d i = complex_analytic_eq_lem_4 u (H.wt i) → d j = complex_analytic_eq_lem_4 u (H.wt j) := fun {i j} f k =>
    (complex_analytic_eq_lem_4 u (H.wt i)).isUnit.mul_left_cancel (by rw [← Units.val_mul, ← matrix_linear_eq_lem_9764, f, matrix_linear_eq_lem_5506, ← k, op f, Units.val_one])
  have key : ∀ N : ℕ, ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 < N → d i = complex_analytic_eq_lem_4 u (H.wt i) := fun N => by
    induction N with
    | zero => exact fun i a c => (c.not_ge (dotProduct_nonneg_of_nonneg a zero_le_one)).elim
    | succ N ih =>
      intro i a c
      by_cases z : H.wt i = 0
      · rw [d1 i z, z, matrix_linear_eq_lem_5506, Units.val_one]
      obtain ⟨_, ν, cr, -⟩ := γ.artin_galois_exists_lem_268 i _ z (ho i)
      obtain ⟨k, hk⟩ : ∃ k, 0 < H.wt i k * ν k := by
        by_contra! f
        have : H.wt i ⬝ᵥ ν ≤ 0 := Finset.sum_nonpos fun k _ => f k
        rw [cr.two] at this; omega
      have linear_recurrence_eq_lem_486 : 0 < ν k := pos_of_mul_pos_right hk (a k)
      have linear_recurrence_eq_lem_500 : 0 < H.wt i k := pos_of_mul_pos_left hk linear_recurrence_eq_lem_486.le
      obtain ⟨s, hs⟩ := ideal_prime_eq_zero_lem cr (a := b k) (by rw [hb]; simpa using linear_recurrence_eq_lem_486)
      have e1 := H.matrixLinearDef_1292 _ _ _ hs
      have e2 : H.wt (o s) = H.wt i - Pi.single k 1 := by rw [eq_neg_of_add_eq_zero_right (ho s), ← hb, e1]; abel
      have := matrix_linear_eq_lem_8260 ((add_comm _ _).trans (ho s)) (ih (o s) (fun t => by
        have : 0 ≤ H.wt i t := a t
        rw [e2]
        show (0 : ℤ) ≤ H.wt i t - (Pi.single k 1 : Fin l → ℤ) t
        rw [Pi.single_apply]
        split_ifs with f
        · subst f; omega
        · omega) (by rw [e2, sub_dotProduct, single_dotProduct]; simp only [Pi.one_apply]; omega))
      exact (complex_analytic_eq_lem_4 u (H.wt s)).isUnit.mul_right_cancel (by rw [← Units.val_mul, ← matrix_linear_eq_lem_9764, ← e1, hb, matrix_linear_mem_lem_1168, ← this, ← mu hs])
  have linear_recurrence_eq_lem_500 : ∀ i, 0 ≤ H.wt i → d i = complex_analytic_eq_lem_4 u (H.wt i) := fun i a => key ((H.wt i ⬝ᵥ 1).toNat + 1) i a (by omega)
  refine coeff_iff_lem_50.2 ⟨u, fun k => ⟨ha _, ha _⟩, congrArg _ (funext fun i => (γ.submodule_eq_lem_354.base.2 i).elim (linear_recurrence_eq_lem_500 i) fun a => ?_)⟩
  exact matrix_linear_eq_lem_8260 ((add_comm _ _).trans (ho i)) (linear_recurrence_eq_lem_500 _ (by rw [eq_neg_of_add_eq_zero_right (ho i)]; exact neg_nonneg.2 a))

end PureShimura.MatrixLinearNs1452.MatrixLinearXNs

namespace PureShimura.MatrixLinearNs1452
open Matrix
open PolynomialRingsNs1684 (ArtinGaloisNs1828)

variable {n l : ℕ} {O : Type} [CommRing O]

def IsIdealIdealMemPred4 (J : Ideal O) (M : CoreArithmeticNs1920 n O) : Prop := ∀ i j, M i j ∈ J
def IsIdealIdealMemPred (J : Ideal O) (v : IsPolynomialRingsEqPred490 n O) : Prop := ∀ i, v i ∈ J

section h_eq_hyp_122
variable {J J' : Ideal O} {M N : CoreArithmeticNs1920 n O}
theorem matrix_eq_lem_1690 (h : IsIdealIdealMemPred4 J M) (h' : IsIdealIdealMemPred4 J N) : IsIdealIdealMemPred4 J (M + N) := fun i j => by
  rw [Matrix.add_apply]; exact J.add_mem (h i j) (h' i j)
theorem matrix_eq_lem_2434 (h : IsIdealIdealMemPred4 J M) (h' : IsIdealIdealMemPred4 J N) : IsIdealIdealMemPred4 J (M - N) := fun i j => by
  rw [Matrix.sub_apply]; exact J.sub_mem (h i j) (h' i j)
theorem matrix_le_lem_94 : IsIdealIdealMemPred4 J (0 : CoreArithmeticNs1920 n O) := fun i j => by rw [Matrix.zero_apply]; exact J.zero_mem
theorem matrix_linear_eq_lem_13242 (matrix_eq_zero_lem_168 : J ≤ J') (h : IsIdealIdealMemPred4 J M) : IsIdealIdealMemPred4 J' M := fun i j => matrix_eq_zero_lem_168 (h i j)
theorem ideal_matrix_eq_lem_4 (h : IsIdealIdealMemPred4 J M) (h' : IsIdealIdealMemPred4 J' N) : IsIdealIdealMemPred4 (J * J') (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k j)
theorem ideal_matrix_eq_lem (h' : IsIdealIdealMemPred4 J N) : IsIdealIdealMemPred4 J (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (h' k j)
theorem ideal_matrix_mem_lem (h : IsIdealIdealMemPred4 J M) : IsIdealIdealMemPred4 J (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h i k)
theorem matrix_mem_lem_132 {a : O} (ha : a ∈ J) (M : CoreArithmeticNs1920 n O) : IsIdealIdealMemPred4 J (a • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact J.mul_mem_right _ ha
theorem abs_eq_lem_124 {L : List (CoreArithmeticNs1920 n O)} (h : ∀ M ∈ L, IsIdealIdealMemPred4 J M) : IsIdealIdealMemPred4 J L.sum := by
  induction L with
  | nil => exact matrix_le_lem_94
  | cons M L ih =>
    rw [List.sum_cons]
    exact matrix_eq_lem_1690 (h M List.mem_cons_self) (ih fun N hN => h N (List.mem_cons_of_mem _ hN))
theorem ideal_eq_lem_374 (h : IsIdealIdealMemPred4 J M) (v : IsPolynomialRingsEqPred490 n O) : IsIdealIdealMemPred J (M *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h i k)
theorem ideal_eq_lem_146 {v : IsPolynomialRingsEqPred490 n O} (h : IsIdealIdealMemPred4 J M) (h' : IsIdealIdealMemPred J' v) : IsIdealIdealMemPred (J * J') (M *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k)
end h_eq_hyp_122

section X
variable (H : ArtinGaloisNs1828 n l)

def matrixLinearDef_1456 (h2 : O) (i : Fin n) (a : O) : CoreArithmeticNs1920 n O :=
  1 + a • ad H.L O (Pi.single i 1) + (h2 * a ^ 2) • ad H.L O (Pi.single i 1) ^ 2
def idealDef_66 (h2 : O) (L : List (Fin n)) (a : Fin n → O) : CoreArithmeticNs1920 n O := (L.map fun i => matrixLinearDef_1456 H h2 i (a i)).prod

variable {H} {I : Ideal O} {h2 : O}

theorem matrix_linear_mem_lem_302 {a : O} (ha : a ∈ I) (i : Fin n) : IsIdealIdealMemPred4 I (matrixLinearDef_1456 H h2 i a - 1) := by
  rw [matrixLinearDef_1456, add_assoc, add_sub_cancel_left]
  exact matrix_eq_lem_1690 (matrix_mem_lem_132 ha _) (matrix_mem_lem_132 (I.mul_mem_left _ (I.pow_mem_of_mem ha 2 two_pos)) _)

theorem abs_eq_lem_1350 (L : List (Fin n)) {a : Fin n → O} (ha : ∀ i, a i ∈ I) : IsIdealIdealMemPred4 I (idealDef_66 H h2 L a - 1) := by
  induction L with
  | nil => simp only [idealDef_66, List.map_nil, List.prod_nil, sub_self]; exact matrix_le_lem_94
  | cons i L ih =>
    simp only [idealDef_66, List.map_cons, List.prod_cons] at ih ⊢
    rw [show matrixLinearDef_1456 H h2 i (a i) * (L.map fun i => matrixLinearDef_1456 H h2 i (a i)).prod - 1 =
      (matrixLinearDef_1456 H h2 i (a i) - 1) * (L.map fun i => matrixLinearDef_1456 H h2 i (a i)).prod + ((L.map fun i => matrixLinearDef_1456 H h2 i (a i)).prod - 1) by noncomm_ring]
    exact matrix_eq_lem_1690 (ideal_matrix_mem_lem (matrix_linear_mem_lem_302 (ha i) i)) ih

theorem matrix_linear_prop_lem_856 {a b : O} {m : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hab : a - b ∈ I ^ m) (i : Fin n) :
    IsIdealIdealMemPred4 (I ^ (m + 1)) (matrixLinearDef_1456 H h2 i a - matrixLinearDef_1456 H h2 i b - (a - b) • ad H.L O (Pi.single i 1)) := by
  have e : matrixLinearDef_1456 H h2 i a - matrixLinearDef_1456 H h2 i b - (a - b) • ad H.L O (Pi.single i 1) =
      (h2 * (a + b) * (a - b)) • ad H.L O (Pi.single i 1) ^ 2 := by
    simp only [matrixLinearDef_1456]; module
  rw [e]
  refine matrix_mem_lem_132 ?_ _
  rw [pow_succ, mul_comm (h2 * (a + b)) (a - b)]
  exact Ideal.mul_mem_mul hab (I.mul_mem_left _ (I.add_mem ha hb))

theorem matrix_linear_eq_lem_744 (L : List (Fin n)) {a b : Fin n → O} {m : ℕ} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i - b i ∈ I ^ m) : IsIdealIdealMemPred4 (I ^ (m + 1)) (idealDef_66 H h2 L a - idealDef_66 H h2 L b -
      (L.map fun i => (a i - b i) • ad H.L O (Pi.single i 1)).sum) := by
  induction L with
  | nil => simp only [idealDef_66, List.map_nil, List.prod_nil, List.sum_nil, sub_self]; exact matrix_le_lem_94
  | cons i L ih =>
    simp only [idealDef_66, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    set P := (L.map fun i => matrixLinearDef_1456 H h2 i (a i)).prod
    set Q := (L.map fun i => matrixLinearDef_1456 H h2 i (b i)).prod
    set S := (L.map fun i => (a i - b i) • ad H.L O (Pi.single i 1)).sum
    set X := matrixLinearDef_1456 H h2 i (a i)
    set Y := matrixLinearDef_1456 H h2 i (b i)
    set D := (a i - b i) • ad H.L O (Pi.single i 1)
    have hS : IsIdealIdealMemPred4 (I ^ m) S := abs_eq_lem_124 fun M hM => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
      exact matrix_mem_lem_132 (hab j) _
    have hPQ : IsIdealIdealMemPred4 (I ^ m) (P - Q) := by
      rw [show P - Q = (P - Q - S) + S by abel]
      exact matrix_eq_lem_1690 (matrix_linear_eq_lem_13242 (Ideal.pow_le_pow_right m.le_succ) ih) hS
    rw [show X * P - Y * Q - (D + S) = (X - Y - D) * P + D * (P - 1) + (Y - 1) * (P - Q) + (P - Q - S) by noncomm_ring]
    refine matrix_eq_lem_1690 (matrix_eq_lem_1690 (matrix_eq_lem_1690 (ideal_matrix_mem_lem (matrix_linear_prop_lem_856 (ha i) (hb i) (hab i) i)) ?_) ?_) ih
    · rw [smul_mul_assoc, pow_succ]
      intro r s
      rw [Matrix.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_mul (hab i) (ideal_matrix_eq_lem (abs_eq_lem_1350 L ha) r s)
    · rw [pow_succ']
      exact ideal_matrix_eq_lem_4 (matrix_linear_mem_lem_302 (hb i) i) hPQ
end X

section SchemesCurvesNs156
variable {H : ArtinGaloisNs1828 n l}

theorem matrix_linear_eq_zero_lem_1500 {k m i : Fin n} (hk : H.wt k = 0) (hm : m ≠ i) : H.L.c k m i = 0 := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (H.matrix_linear_eq_lem_7380 k i hk)
  have := congrFun hr m
  simp [ad, Pi.single_apply, hm, mulVec, dotProduct] at this
  simpa [eq_comm] using this

theorem matrix_sum_eq_lem_184 (x y : IsPolynomialRingsEqPred490 n O) : ad H.L O x *ᵥ y = -(ad H.L O y *ᵥ x) := by
  ext m
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Pi.neg_apply,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [H.L.alt j k m]; push_cast; ring

theorem matrix_sum_eq_lem_136 (y : IsPolynomialRingsEqPred490 n O) (m i : Fin n) : ad H.L O y m i = ∑ k, y k * (H.L.c k m i : O) := by
  simp [ad, Matrix.sum_apply]

theorem matrix_linear_eq_lem_4516 {y₀ : IsPolynomialRingsEqPred490 n O} (hy : SchemesCurvesNs156 H y₀) (i : Fin n) :
    ad H.L O y₀ *ᵥ Pi.single i 1 = ad H.L O y₀ i i • Pi.single i 1 := by
  ext m
  rw [mulVec_single_one]
  by_cases hm : m = i
  · subst hm; simp
  · simp only [Pi.smul_apply, Pi.single_apply, hm, if_false, smul_eq_mul, mul_zero, transpose_apply]
    show ad H.L O y₀ m i = 0
    rw [matrix_sum_eq_lem_136]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : H.wt k = 0
    · rw [matrix_linear_eq_zero_lem_1500 hk hm]; simp
    · rw [hy k hk, zero_mul]

theorem matrix_linear_eq_lem_5984 {y₀ : IsPolynomialRingsEqPred490 n O} (hy : SchemesCurvesNs156 H y₀) (i : Fin n) :
    ad H.L O (Pi.single i 1) *ᵥ y₀ = -(ad H.L O y₀ i i • Pi.single i 1) := by
  rw [matrix_sum_eq_lem_184, matrix_linear_eq_lem_4516 hy]
end SchemesCurvesNs156

section WittSubspaceNs1056
variable (H : ArtinGaloisNs1828 n l)
def matrixLinearDef_382 : List (Fin n) := (Finset.univ.filter fun i => H.wt i ≠ 0).toList
def matrixLinearDef_1306 (h2 : O) (y : IsPolynomialRingsEqPred490 n O) (a : Fin n → O) : IsPolynomialRingsEqPred490 n O := idealDef_66 H h2 (matrixLinearDef_382 H) a *ᵥ y
def matrixLinearDef_582 (h2 : O) (y₀ y : IsPolynomialRingsEqPred490 n O) (a : Fin n → O) : Fin n → O := fun i =>
  if H.wt i ≠ 0 then a i + Ring.inverse (ad H.L O y₀ i i) * matrixLinearDef_1306 H h2 y a i else 0
variable {H}

theorem matrix_linear_eq_lem_1410 (L : List (Fin n)) (f : Fin n → CoreArithmeticNs1920 n O) (v : IsPolynomialRingsEqPred490 n O) :
    (L.map f).sum *ᵥ v = (L.map fun j => f j *ᵥ v).sum := by
  induction L with
  | nil => simp
  | cons j L ih => simp [add_mulVec, ih]

theorem matrix_linear_ne_zero_lem_850 (d : O) (M : CoreArithmeticNs1920 n O) (v : IsPolynomialRingsEqPred490 n O) : (d • M) *ᵥ v = d • (M *ᵥ v) := by
  ext m; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem matrix_linear_ne_zero_lem_486 {y₀ : IsPolynomialRingsEqPred490 n O} (hy : SchemesCurvesNs156 H y₀) (d : Fin n → O) :
    ((matrixLinearDef_382 H).map fun j => d j • ad H.L O (Pi.single j 1)).sum *ᵥ y₀ = fun i =>
      if H.wt i ≠ 0 then -(d i * ad H.L O y₀ i i) else 0 := by
  rw [matrix_linear_eq_lem_1410]
  simp only [matrix_linear_ne_zero_lem_850, matrix_linear_eq_lem_5984 hy, matrixLinearDef_382, Finset.sum_toList]
  ext m
  simp [Finset.sum_apply, Pi.single_apply]
  split_ifs <;> simp

theorem matrix_linear_exists_of_ideal_lem_6 (I : Ideal O) [IsAdicComplete I O] {h2 : O} (h2s : 2 * h2 = 1) (y₀ y : IsPolynomialRingsEqPred490 n O) (hy0 : SchemesCurvesNs156 H y₀)
    (hu : ∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) (hy : ∀ i, (y - y₀) i ∈ I) :
    ∃ k ∈ H.K (⊤ : Subring O), IsIdealMemPred4 I k 1 ∧ SchemesCurvesNs156 H (k *ᵥ y) := by
  classical
  have h_mem_hyp_2910 : ∀ a : Fin n → O, (∀ i, a i ∈ I) → ∀ i, matrixLinearDef_582 H h2 y₀ y a i ∈ I := by
    intro a ha i
    simp only [matrixLinearDef_582]
    split_ifs with hi
    · refine I.add_mem (ha i) (I.mul_mem_left _ ?_)
      have e : matrixLinearDef_1306 H h2 y a = (idealDef_66 H h2 (matrixLinearDef_382 H) a - 1) *ᵥ y + (y - y₀) + y₀ := by
        simp only [matrixLinearDef_1306, sub_mulVec, one_mulVec]; abel
      rw [e, Pi.add_apply, Pi.add_apply, hy0 i hi, add_zero]
      exact I.add_mem (ideal_eq_lem_374 (abs_eq_lem_1350 _ ha) y i) (hy i)
    · exact I.zero_mem
  have h_cont_hyp_150 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, matrixLinearDef_582 H h2 y₀ y a i - matrixLinearDef_582 H h2 y₀ y b i ∈ I ^ (m + 1) := by
    intro m a b ha hb hab i
    simp only [matrixLinearDef_582]
    split_ifs with hi
    · set S := ((matrixLinearDef_382 H).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum with h_step_hyp_43226
      have hS : IsIdealIdealMemPred4 (I ^ m) S := abs_eq_lem_124 fun M hM => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
        exact matrix_mem_lem_132 (hab j) _
      have e : matrixLinearDef_1306 H h2 y a - matrixLinearDef_1306 H h2 y b = (idealDef_66 H h2 (matrixLinearDef_382 H) a - idealDef_66 H h2 (matrixLinearDef_382 H) b - S) *ᵥ y +
          S *ᵥ (y - y₀) + S *ᵥ y₀ := by
        simp only [matrixLinearDef_1306, sub_mulVec, mulVec_sub]; abel
      have e' := congrFun e i
      simp only [Pi.sub_apply, Pi.add_apply] at e'
      have hR : ((idealDef_66 H h2 (matrixLinearDef_382 H) a - idealDef_66 H h2 (matrixLinearDef_382 H) b - S) *ᵥ y) i + (S *ᵥ (y - y₀)) i ∈ I ^ (m + 1) :=
        Ideal.add_mem _ (ideal_eq_lem_374 (matrix_linear_eq_lem_744 _ ha hb hab) y i) (by rw [pow_succ]; exact ideal_eq_lem_146 hS hy i)
      have h_eq_hyp_2236 : (S *ᵥ y₀) i = -((a i - b i) * ad H.L O y₀ i i) := by
        rw [h_step_hyp_43226, matrix_linear_ne_zero_lem_486 hy0]; simp [hi]
      have hinv : Ring.inverse (ad H.L O y₀ i i) * ad H.L O y₀ i i = 1 := Ring.inverse_mul_cancel _ (hu i hi)
      have : a i + Ring.inverse (ad H.L O y₀ i i) * matrixLinearDef_1306 H h2 y a i - (b i + Ring.inverse (ad H.L O y₀ i i) * matrixLinearDef_1306 H h2 y b i) =
          Ring.inverse (ad H.L O y₀ i i) * (((idealDef_66 H h2 (matrixLinearDef_382 H) a - idealDef_66 H h2 (matrixLinearDef_382 H) b - S) *ᵥ y) i + (S *ᵥ (y - y₀)) i) +
          (a i - b i) * (1 - Ring.inverse (ad H.L O y₀ i i) * ad H.L O y₀ i i) := by
        have e2 : matrixLinearDef_1306 H h2 y a i = matrixLinearDef_1306 H h2 y b i + (((idealDef_66 H h2 (matrixLinearDef_382 H) a - idealDef_66 H h2 (matrixLinearDef_382 H) b - S) *ᵥ y) i +
          (S *ᵥ (y - y₀)) i) + -((a i - b i) * ad H.L O y₀ i i) := by rw [← h_eq_hyp_2236]; linear_combination e'
        rw [e2]; ring
      rw [this, hinv, sub_self, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hR
    · simp
  let sq : ℕ → Fin n → O := fun k => (matrixLinearDef_582 H h2 y₀ y)^[k] 0
  have h_step_hyp_24298 : ∀ k, sq (k + 1) = matrixLinearDef_582 H h2 y₀ y (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have h_step_hyp_59778 : ∀ k i, sq k i ∈ I := by
    intro k
    induction k with
    | zero => intro i; exact I.zero_mem
    | succ k ih => intro i; rw [h_step_hyp_24298]; exact h_mem_hyp_2910 _ ih i
  have hd : ∀ k i, sq (k + 1) i - sq k i ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro i; rw [h_step_hyp_24298, zero_add, pow_one]; exact I.sub_mem (h_mem_hyp_2910 _ (h_step_hyp_59778 0) i) (h_step_hyp_59778 0 i)
    | succ k ih =>
      intro i
      have := h_cont_hyp_150 (k + 1) (sq (k + 1)) (sq k) (h_step_hyp_59778 _) (h_step_hyp_59778 _) ih i
      rwa [← h_step_hyp_24298 (k + 1), ← h_step_hyp_24298 k] at this
  have hc : ∀ m k, m ≤ k → ∀ i, sq k i - sq m i ∈ I ^ m := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro i; rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      intro i
      rw [show sq (k + 1) i - sq m i = (sq (k + 1) i - sq k i) + (sq k i - sq m i) by ring]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd k i)) (ih i)
  have absDef_164 : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hlim : ∀ i, ∃ L : O, ∀ k, sq k i - L ∈ I ^ k := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => sq k i) (fun {m k} artin_galois_eq_lem_782 => by
      rw [absDef_164]; rw [← neg_sub]; exact neg_mem (hc m k artin_galois_eq_lem_782 i))
    exact ⟨L, fun k => (absDef_164 _ _ _).1 (hL k)⟩
  choose L hL using hlim
  have h_step_hyp_15964 : ∀ i, L i ∈ I := fun i => by
    have := hL i 1
    rw [pow_one] at this
    rw [show L i = sq 1 i - (sq 1 i - L i) by ring]
    exact I.sub_mem (h_step_hyp_59778 1 i) this
  have hfix : ∀ i, matrixLinearDef_582 H h2 y₀ y L i = L i := by
    intro i
    rw [← sub_eq_zero]
    refine IsHausdorff.haus' (I := I) _ fun k => (absDef_164 _ _ _).2 ?_
    rw [sub_zero, show matrixLinearDef_582 H h2 y₀ y L i - L i = (matrixLinearDef_582 H h2 y₀ y L i - matrixLinearDef_582 H h2 y₀ y (sq k) i) + (sq (k + 1) i - L i) by
      rw [h_step_hyp_24298]; ring]
    refine add_mem (Ideal.pow_le_pow_right k.le_succ (h_cont_hyp_150 k L (sq k) h_step_hyp_15964 (h_step_hyp_59778 k) (fun j => ?_) i))
      (Ideal.pow_le_pow_right k.le_succ (hL i (k + 1)))
    rw [← neg_sub]; exact neg_mem (hL j k)
  refine ⟨idealDef_66 H h2 (matrixLinearDef_382 H) L, ?_, fun i j => abs_eq_lem_1350 _ h_step_hyp_15964 i j, fun i hi => ?_⟩
  · refine Submonoid.list_prod_mem _ fun g hg => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    have hj' : H.wt j ≠ 0 := by simpa [matrixLinearDef_382] using hj
    exact Submonoid.subset_closure (Or.inr ⟨j, hj', L j, trivial, h2, h2s, rfl⟩)
  · have h := hfix i
    simp only [matrixLinearDef_582, hi, ne_eq, not_false_eq_true, if_true, add_eq_left] at h
    have h' := congrArg (ad H.L O y₀ i i * ·) h
    simp only [mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hu i hi), one_mul] at h'
    exact h'
end WittSubspaceNs1056

section h_step_hyp_43402
open PureShimura.L PureShimura.MatrixLinearNs1452.MatrixLinearXNs
variable {H : ArtinGaloisNs1828 n l}

theorem matrix_linear_mem_of_ideal_lem_32 (I : Ideal O) [IsAdicComplete I O] (Φ : (Fin n → O) → Fin n → O)
    (h_mem_hyp_2910 : ∀ a, (∀ i, a i ∈ I) → ∀ i, Φ a i ∈ I)
    (h_cont_hyp_150 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, Φ a i - Φ b i ∈ I ^ (m + 1)) :
    ∃ L : Fin n → O, (∀ i, L i ∈ I) ∧ Φ L = L := by
  let sq : ℕ → Fin n → O := fun k => Φ^[k] 0
  have h_step_hyp_24298 : ∀ k, sq (k + 1) = Φ (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have h_step_hyp_59778 : ∀ k i, sq k i ∈ I := by
    intro k
    induction k with
    | zero => intro i; exact I.zero_mem
    | succ k ih => intro i; rw [h_step_hyp_24298]; exact h_mem_hyp_2910 _ ih i
  have hd : ∀ k i, sq (k + 1) i - sq k i ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro i; rw [h_step_hyp_24298, zero_add, pow_one]; exact I.sub_mem (h_mem_hyp_2910 _ (h_step_hyp_59778 0) i) (h_step_hyp_59778 0 i)
    | succ k ih =>
      intro i
      have := h_cont_hyp_150 (k + 1) (sq (k + 1)) (sq k) (h_step_hyp_59778 _) (h_step_hyp_59778 _) ih i
      rwa [← h_step_hyp_24298 (k + 1), ← h_step_hyp_24298 k] at this
  have hc : ∀ m k, m ≤ k → ∀ i, sq k i - sq m i ∈ I ^ m := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro i; rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      intro i
      rw [show sq (k + 1) i - sq m i = (sq (k + 1) i - sq k i) + (sq k i - sq m i) by ring]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd k i)) (ih i)
  have absDef_164 : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hlim : ∀ i, ∃ L : O, ∀ k, sq k i - L ∈ I ^ k := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => sq k i) (fun {m k} artin_galois_eq_lem_782 => by
      rw [absDef_164]; rw [← neg_sub]; exact neg_mem (hc m k artin_galois_eq_lem_782 i))
    exact ⟨L, fun k => (absDef_164 _ _ _).1 (hL k)⟩
  choose L hL using hlim
  have h_step_hyp_15964 : ∀ i, L i ∈ I := fun i => by
    have := hL i 1
    rw [pow_one] at this
    rw [show L i = sq 1 i - (sq 1 i - L i) by ring]
    exact I.sub_mem (h_step_hyp_59778 1 i) this
  refine ⟨L, h_step_hyp_15964, funext fun i => ?_⟩
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := I) _ fun k => (absDef_164 _ _ _).2 ?_
  rw [sub_zero, show Φ L i - L i = (Φ L i - Φ (sq k) i) + (sq (k + 1) i - L i) by rw [h_step_hyp_24298]; ring]
  refine add_mem (Ideal.pow_le_pow_right k.le_succ (h_cont_hyp_150 k L (sq k) h_step_hyp_15964 (h_step_hyp_59778 k) (fun j => ?_) i))
    (Ideal.pow_le_pow_right k.le_succ (hL i (k + 1)))
  rw [← neg_sub]; exact neg_mem (hL j k)

theorem matrix_linear_eq_lem_2392 (γ : ArtinGaloisNs636 H O) (L : List (Fin n)) (hL : ∀ i ∈ L, H.wt i ≠ 0) (a : Fin n → O) :
    idealDef_66 H (Ring.inverse 2) L a * idealDef_66 H (Ring.inverse 2) L.reverse (-a) = 1 := by
  induction L with
  | nil => simp [idealDef_66]
  | cons i L ih =>
    have hx : matrixLinearDef_1456 H (Ring.inverse 2) i (a i) * matrixLinearDef_1456 H (Ring.inverse 2) i ((-a) i) = 1 :=
      matrix_linear_eq_lem_7682 γ (hL i List.mem_cons_self) (a i)
    have ih' := ih fun j hj => hL j (List.mem_cons_of_mem _ hj)
    simp only [idealDef_66, List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at ih' ⊢
    rw [mul_assoc, ← mul_assoc (List.prod _), ih', one_mul, hx]

theorem matrix_linear_mem_lem_768 {Λ : ArtinGaloisFramesNs l} (L : List (Fin n)) (hL : ∀ i ∈ L, H.wt i ≠ 0 ∧ H.wt i ∈ Λ) (a : Fin n → O) :
    idealDef_66 H (Ring.inverse 2) L a ∈ G H Λ (⊤ : Subring O) := by
  refine Submonoid.list_prod_mem _ fun g hg => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
  exact matrix_linear_le_lem_2054 (hL j hj).1 (hL j hj).2 (Subring.mem_top _)

theorem matrix_linear_eq_zero_lem_1254 {j k : Fin n} (h : H.wt j + H.wt k ≠ 0) : PureShimura.matrix_linear_mem_lem_2370 H.L O j k = 0 := by
  have : (H.L.c j * H.L.c k).trace = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_contra coeff_ne_zero_of_val_lem
    have h1 := H.matrixLinearDef_1292 j b a (left_ne_zero_of_mul coeff_ne_zero_of_val_lem)
    have h2 := H.matrixLinearDef_1292 k a b (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)
    exact h (funext fun t => by
      have e1 := congrFun h1 t
      have e2 := congrFun h2 t
      simp only [Pi.add_apply, Pi.zero_apply] at e1 e2 ⊢
      omega)
  simp [PureShimura.matrix_linear_mem_lem_2370, this]

theorem matrix_linear_ne_zero_lem_450 (j k : Fin n) : (ad H.L O (Pi.single j 1) * ad H.L O (Pi.single k 1)).trace = PureShimura.matrix_linear_mem_lem_2370 H.L O j k := by
  rw [← matrix_linear_eq_lem_12614, single_one_dotProduct, mulVec_single_one]; rfl

theorem matrix_eq_zero_lem_290 {k : Fin n} (hk : H.wt k ≠ 0) (v : Fin n → O) : (diagonal v * ad H.L O (Pi.single k 1)).trace = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.diag_apply, diagonal_mul, deriv_coeff_nat_deg_eq_lem_10, Matrix.map_apply]
  by_cases h : H.L.c k a a = 0
  · rw [h, Int.cast_zero, mul_zero]
  · exact absurd (by have := congrFun (H.matrixLinearDef_1292 k a a h); funext t; have := congrFun (H.matrixLinearDef_1292 k a a h) t; simp only [Pi.add_apply] at this; simp only [Pi.zero_apply]; omega) hk

theorem ideal_eq_lem_14 {J : Ideal O} {v : IsPolynomialRingsEqPred490 n O} (h : IsIdealIdealMemPred J v) (A : CoreArithmeticNs1920 n O) : IsIdealIdealMemPred J (A *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (h k)

theorem ideal_mem_lem_40 {J : Ideal O} {v : IsPolynomialRingsEqPred490 n O} (h : IsIdealIdealMemPred J v) : IsIdealIdealMemPred4 J (ad H.L O v) := fun i j => by
  rw [matrix_sum_eq_lem_136]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h k)

theorem ideal_exists_lem_94 {J : Ideal O} {M : CoreArithmeticNs1920 n O} (h : IsIdealIdealMemPred4 J M) : M.trace ∈ J :=
  Ideal.sum_mem _ fun a _ => h a a

theorem matrix_linear_prop_of_ideal_lem_40 (γ : ArtinGaloisNs636 H O) {J J' : Ideal O} {Y : CoreArithmeticNs1920 n O} (hY : IsIdealIdealMemPred4 J Y)
    (hd : ∀ j, IsIdealIdealMemPred4 J' (ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y))) :
    ∃ w : IsPolynomialRingsEqPred490 n O, IsIdealIdealMemPred J w ∧ IsIdealIdealMemPred4 J' (Y - ad H.L O w) := by
  have diff_det_eq_of_matrix_lem_6 : IsUnit (PureShimura.matrix_linear_mem_lem_2370 H.L O).det := γ.matrix_linear_mem_lem_2370
  set v : IsPolynomialRingsEqPred490 n O := fun j => (ad H.L O (Pi.single j 1) * Y).trace
  set y := (PureShimura.matrix_linear_mem_lem_2370 H.L O)⁻¹ *ᵥ v
  have hy : PureShimura.matrix_linear_mem_lem_2370 H.L O *ᵥ y = v := by rw [mulVec_mulVec, mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6, one_mulVec]
  have h_step_hyp_5540 : IsIdealIdealMemPred J v := fun j => ideal_exists_lem_94 (ideal_matrix_eq_lem hY)
  refine ⟨y, ideal_eq_lem_14 h_step_hyp_5540 _, ?_⟩
  have h1 : ∀ w, (ad H.L O w * (Y - ad H.L O y)).trace = 0 := fun w => by
    rw [mul_sub, trace_sub, ← matrix_linear_eq_lem_12614, hy, matrix_linear_eq_lem_11628, Finset.sum_mul, trace_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  set D := Y - ad H.L O y
  intro a i
  have hcol : IsIdealIdealMemPred J' (PureShimura.matrix_linear_mem_lem_2370 H.L O *ᵥ (D *ᵥ Pi.single i 1)) := fun j => by
    have key : (ad H.L O (Pi.single j 1) * (D * ad H.L O (Pi.single i 1) - ad H.L O (Pi.single i 1) * D)).trace = 0 := by
      have := h1 (ad H.L O (Pi.single i 1) *ᵥ Pi.single j 1)
      rw [matrix_linear_eq_lem_4996] at this
      have e1 : (ad H.L O (Pi.single j 1) * (D * ad H.L O (Pi.single i 1))).trace =
          (ad H.L O (Pi.single i 1) * ad H.L O (Pi.single j 1) * D).trace := by
        rw [← mul_assoc, trace_mul_comm, ← mul_assoc]
      rw [mul_sub, trace_sub, e1, ← mul_assoc, ← trace_sub, ← sub_mul]
      exact this
    have e2 : ad H.L O (D *ᵥ Pi.single i 1) = (ad H.L O (Y *ᵥ Pi.single i 1) - (Y * ad H.L O (Pi.single i 1) -
        ad H.L O (Pi.single i 1) * Y)) + (D * ad H.L O (Pi.single i 1) - ad H.L O (Pi.single i 1) * D) := by
      simp only [D, sub_mulVec, matrix_linear_eq_lem_7996, matrix_linear_eq_lem_4996]; noncomm_ring
    rw [← single_one_dotProduct j (_ *ᵥ _), matrix_linear_eq_lem_12614, e2, mul_add, trace_add, key, add_zero]
    exact ideal_exists_lem_94 (ideal_matrix_eq_lem (hd i))
  have : D *ᵥ Pi.single i 1 = (PureShimura.matrix_linear_mem_lem_2370 H.L O)⁻¹ *ᵥ (PureShimura.matrix_linear_mem_lem_2370 H.L O *ᵥ (D *ᵥ Pi.single i 1)) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6, one_mulVec]
  have h2 := ideal_eq_lem_14 hcol (PureShimura.matrix_linear_mem_lem_2370 H.L O)⁻¹ a
  rw [← this, mulVec_single_one] at h2
  exact h2
end h_step_hyp_43402

section h_step_hyp_24338
open PureShimura.L PureShimura.MatrixLinearNs1452.MatrixLinearXNs
variable (H : ArtinGaloisNs1828 n l) (Λ : ArtinGaloisFramesNs l)

open Classical in
def IsMatrixLinearIffPred140 : List (Fin n) := (Finset.univ.filter fun i => H.wt i ≠ 0 ∧ H.wt i ∈ Λ).toList

theorem matrix_linear_iff_lem_444 (i : Fin n) : i ∈ IsMatrixLinearIffPred140 H Λ ↔ H.wt i ≠ 0 ∧ H.wt i ∈ Λ := by
  classical
  simp [IsMatrixLinearIffPred140]

variable (u₀ : Fin l → Oˣ) (g : CoreArithmeticNs1920 n O) (op : Fin n → Fin n)
def matrixLinearDef_842 (a : Fin n → O) : CoreArithmeticNs1920 n O :=
  idealDef_66 H (Ring.inverse 2) (IsMatrixLinearIffPred140 H Λ) a * g * idealDef_66 H (Ring.inverse 2) (IsMatrixLinearIffPred140 H Λ).reverse (-a)
def matrixLinearDef_1028 (M : CoreArithmeticNs1920 n O) (i : Fin n) : O :=
  Ring.inverse (PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i)) * ((artin_galois_eq_lem_1714 H u₀⁻¹ * M - 1) * ad H.L O (Pi.single (op i) 1)).trace
open Classical in
def idealDef_274 (a : Fin n → O) : Fin n → O := fun i =>
  if H.wt i ≠ 0 ∧ H.wt i ∈ Λ then
    a i - Ring.inverse (((complex_analytic_eq_lem_4 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * matrixLinearDef_1028 H u₀ op (matrixLinearDef_842 H Λ g a) i else 0

variable {H Λ u₀ g op} {I : Ideal O}

theorem matrix_linear_eq_lem_4776 (L : List (Fin n)) (a b : Fin n → O) :
    (L.map fun j => ((-a) j - (-b) j) • ad H.L O (Pi.single j 1)).sum = -(L.map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.sum_cons, ih, Pi.neg_apply, neg_add]
    congr 1
    rw [← neg_smul]; congr 1; ring

theorem matrix_linear_mem_lem_1960 (u : Fin l → Oˣ) : artin_galois_eq_lem_1714 H u⁻¹ * artin_galois_eq_lem_1714 H u = 1 := by
  rw [matrix_linear_eq_lem_1886, inv_mul_cancel, matrix_linear_eq_lem_3598]

theorem matrix_linear_prop_lem_1584 (hg : IsIdealIdealMemPred4 I (g - artin_galois_eq_lem_1714 H u₀)) {a : Fin n → O} (ha : ∀ i, a i ∈ I) :
    IsIdealIdealMemPred4 I (matrixLinearDef_842 H Λ g a - artin_galois_eq_lem_1714 H u₀) := by
  set k := idealDef_66 H (Ring.inverse 2) (IsMatrixLinearIffPred140 H Λ) a
  set k' := idealDef_66 H (Ring.inverse 2) (IsMatrixLinearIffPred140 H Λ).reverse (-a)
  have h1 : IsIdealIdealMemPred4 I (k - 1) := abs_eq_lem_1350 _ ha
  have h2 : IsIdealIdealMemPred4 I (k' - 1) := abs_eq_lem_1350 _ fun i => neg_mem (ha i)
  rw [matrixLinearDef_842, show k * g * k' - artin_galois_eq_lem_1714 H u₀ = (k - 1) * g * k' + (g - artin_galois_eq_lem_1714 H u₀) * k' + artin_galois_eq_lem_1714 H u₀ * (k' - 1) by noncomm_ring]
  exact matrix_eq_lem_1690 (matrix_eq_lem_1690 (ideal_matrix_mem_lem (ideal_matrix_mem_lem h1)) (ideal_matrix_mem_lem hg)) (ideal_matrix_eq_lem h2)

theorem matrix_linear_eq_lem_9018 (hg : IsIdealIdealMemPred4 I (g - artin_galois_eq_lem_1714 H u₀)) {m : ℕ} {a b : Fin n → O} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i - b i ∈ I ^ m) :
    IsIdealIdealMemPred4 (I ^ (m + 1)) (matrixLinearDef_842 H Λ g a - matrixLinearDef_842 H Λ g b - (((IsMatrixLinearIffPred140 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * artin_galois_eq_lem_1714 H u₀ -
      artin_galois_eq_lem_1714 H u₀ * ((IsMatrixLinearIffPred140 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum)) := by
  set S := ((IsMatrixLinearIffPred140 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum
  set matrixLinearDef_800 := idealDef_66 H (Ring.inverse 2) (IsMatrixLinearIffPred140 H Λ) a
  set coreArithmeticDef_352 := idealDef_66 H (Ring.inverse 2) (IsMatrixLinearIffPred140 H Λ) b
  set ka' := idealDef_66 H (Ring.inverse 2) (IsMatrixLinearIffPred140 H Λ).reverse (-a)
  set kb' := idealDef_66 H (Ring.inverse 2) (IsMatrixLinearIffPred140 H Λ).reverse (-b)
  set t₀ := artin_galois_eq_lem_1714 H u₀
  have hS : IsIdealIdealMemPred4 (I ^ m) S := abs_eq_lem_124 fun M hM => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
    exact matrix_mem_lem_132 (hab j) _
  have d1 : IsIdealIdealMemPred4 (I ^ (m + 1)) (matrixLinearDef_800 - coreArithmeticDef_352 - S) := matrix_linear_eq_lem_744 _ ha hb hab
  have d2 : IsIdealIdealMemPred4 (I ^ (m + 1)) (ka' - kb' - -S) := by
    have := matrix_linear_eq_lem_744 (h2 := Ring.inverse 2) (H := H) (IsMatrixLinearIffPred140 H Λ).reverse (a := -a) (b := -b) (fun i => neg_mem (ha i))
      (fun i => neg_mem (hb i)) (fun i => by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]; rw [← neg_sub]; exact neg_mem (hab i))
    rwa [matrix_linear_eq_lem_4776, List.map_reverse, List.sum_reverse] at this
  have hD : IsIdealIdealMemPred4 (I ^ m) (ka' - kb') := by
    rw [show ka' - kb' = (ka' - kb' - -S) + -S by abel]
    exact matrix_eq_lem_1690 (matrix_linear_eq_lem_13242 (Ideal.pow_le_pow_right m.le_succ) d2) (by
      rw [← zero_sub]; exact matrix_eq_lem_2434 matrix_le_lem_94 hS)
  have h_le_hyp_14476 : IsIdealIdealMemPred4 I (ka' - 1) := abs_eq_lem_1350 _ fun i => neg_mem (ha i)
  have abs_eq_lem_1206 : IsIdealIdealMemPred4 I (coreArithmeticDef_352 - 1) := abs_eq_lem_1350 _ hb
  rw [matrixLinearDef_842, matrixLinearDef_842]
  rw [show matrixLinearDef_800 * g * ka' - coreArithmeticDef_352 * g * kb' - (S * t₀ - t₀ * S) = (matrixLinearDef_800 - coreArithmeticDef_352 - S) * g * ka' + S * (g - t₀) * ka' +
      S * t₀ * (ka' - 1) + (coreArithmeticDef_352 - 1) * g * (ka' - kb') + (g - t₀) * (ka' - kb') + t₀ * (ka' - kb' - -S) by noncomm_ring]
  refine matrix_eq_lem_1690 (matrix_eq_lem_1690 (matrix_eq_lem_1690 (matrix_eq_lem_1690 (matrix_eq_lem_1690 ?_ ?_) ?_) ?_) ?_) (ideal_matrix_eq_lem d2)
  · exact ideal_matrix_mem_lem (ideal_matrix_mem_lem d1)
  · rw [pow_succ]; exact ideal_matrix_mem_lem (ideal_matrix_eq_lem_4 hS hg)
  · rw [pow_succ]; exact ideal_matrix_eq_lem_4 (ideal_matrix_mem_lem hS) h_le_hyp_14476
  · rw [pow_succ']; exact ideal_matrix_eq_lem_4 (ideal_matrix_mem_lem abs_eq_lem_1206) hD
  · rw [pow_succ']; exact ideal_matrix_eq_lem_4 hg hD

theorem matrix_linear_eq_zero_lem_154 {i j : Fin n} (hi : H.wt i ≠ 0) (h : H.wt j + H.wt (op i) = 0) (complex_analytic_eq_lem_858 : H.wt i + H.wt (op i) = 0) : j = i :=
  H.one j i (by rw [eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left complex_analytic_eq_lem_858]) (by
    rw [eq_neg_of_add_eq_zero_left h, ← eq_neg_of_add_eq_zero_left complex_analytic_eq_lem_858]; exact hi)

theorem matrix_linear_eq_lem_766 (complex_analytic_eq_lem_858 : ∀ i, H.wt i + H.wt (op i) = 0) {i : Fin n}
    (d : Fin n → O) (h_le_hyp_14560 : i ∈ IsMatrixLinearIffPred140 H Λ) :
    ((artin_galois_eq_lem_1714 H u₀⁻¹ * (((IsMatrixLinearIffPred140 H Λ).map fun j => d j • ad H.L O (Pi.single j 1)).sum * artin_galois_eq_lem_1714 H u₀ -
      artin_galois_eq_lem_1714 H u₀ * ((IsMatrixLinearIffPred140 H Λ).map fun j => d j • ad H.L O (Pi.single j 1)).sum)) * ad H.L O (Pi.single (op i) 1)).trace =
      d i * ((((complex_analytic_eq_lem_4 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i)) := by
  classical
  have matrix_linear_eq_zero_lem_1390 : H.wt i ≠ 0 := ((matrix_linear_iff_lem_444 H Λ i).1 h_le_hyp_14560).1
  have e1 : ∀ j, artin_galois_eq_lem_1714 H u₀⁻¹ * (ad H.L O (Pi.single j 1) * artin_galois_eq_lem_1714 H u₀) = ((complex_analytic_eq_lem_4 u₀⁻¹ (H.wt j) : Oˣ) : O) • ad H.L O (Pi.single j 1) := by
    intro j
    rw [← mul_assoc, matrix_eq_zero_lem_176, smul_mul_assoc, mul_assoc, matrix_linear_mem_lem_1960, mul_one]
  have e2 : ∀ j, ((artin_galois_eq_lem_1714 H u₀⁻¹ * (ad H.L O (Pi.single j 1) * artin_galois_eq_lem_1714 H u₀ - artin_galois_eq_lem_1714 H u₀ * ad H.L O (Pi.single j 1))) *
      ad H.L O (Pi.single (op i) 1)).trace = (((complex_analytic_eq_lem_4 u₀⁻¹ (H.wt j) : Oˣ) : O) - 1) * PureShimura.matrix_linear_mem_lem_2370 H.L O j (op i) := by
    intro j
    rw [mul_sub, e1, ← mul_assoc, matrix_linear_mem_lem_1960, one_mul, sub_mul, trace_sub, smul_mul_assoc, trace_smul, matrix_linear_ne_zero_lem_450,
      smul_eq_mul]
    ring
  simp only [IsMatrixLinearIffPred140, Finset.sum_map_toList]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, trace_sum]
  rw [Finset.sum_eq_single i]
  · rw [show d i • ad H.L O (Pi.single i 1) * artin_galois_eq_lem_1714 H u₀ - artin_galois_eq_lem_1714 H u₀ * (d i • ad H.L O (Pi.single i 1)) =
      d i • (ad H.L O (Pi.single i 1) * artin_galois_eq_lem_1714 H u₀ - artin_galois_eq_lem_1714 H u₀ * ad H.L O (Pi.single i 1)) by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm], mul_smul_comm, smul_mul_assoc, trace_smul, e2, smul_eq_mul]
  · intro j _ hj
    rw [show d j • ad H.L O (Pi.single j 1) * artin_galois_eq_lem_1714 H u₀ - artin_galois_eq_lem_1714 H u₀ * (d j • ad H.L O (Pi.single j 1)) =
      d j • (ad H.L O (Pi.single j 1) * artin_galois_eq_lem_1714 H u₀ - artin_galois_eq_lem_1714 H u₀ * ad H.L O (Pi.single j 1)) by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm], mul_smul_comm, smul_mul_assoc, trace_smul, e2, smul_eq_mul,
      matrix_linear_eq_zero_lem_1254 (fun h => hj (matrix_linear_eq_zero_lem_154 matrix_linear_eq_zero_lem_1390 h (complex_analytic_eq_lem_858 i))), mul_zero, mul_zero]
  · intro h; exact absurd (by simpa using (matrix_linear_iff_lem_444 H Λ i).1 h_le_hyp_14560) h
end h_step_hyp_24338

section h_step_hyp_23238
open PureShimura.L PureShimura.MatrixLinearNs1452.MatrixLinearXNs
variable {H : ArtinGaloisNs1828 n l} {Λ : ArtinGaloisFramesNs l} {u₀ : Fin l → Oˣ} {g : CoreArithmeticNs1920 n O} {op : Fin n → Fin n} {I : Ideal O}

theorem matrix_linear_eq_zero_lem_814 [IsAdicComplete I O] (complex_analytic_eq_lem_858 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i)))
    (hχ : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (((complex_analytic_eq_lem_4 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1))
    (hg : IsIdealIdealMemPred4 I (g - artin_galois_eq_lem_1714 H u₀)) :
    ∃ L : Fin n → O, (∀ i, L i ∈ I) ∧ ∀ i ∈ IsMatrixLinearIffPred140 H Λ,
      ((artin_galois_eq_lem_1714 H u₀⁻¹ * matrixLinearDef_842 H Λ g L - 1) * ad H.L O (Pi.single (op i) 1)).trace = 0 := by
  classical
  have hz : ∀ M : CoreArithmeticNs1920 n O, artin_galois_eq_lem_1714 H u₀⁻¹ * M - 1 = artin_galois_eq_lem_1714 H u₀⁻¹ * (M - artin_galois_eq_lem_1714 H u₀) := fun M => by rw [mul_sub, matrix_linear_mem_lem_1960]
  have h_mem_hyp_2910 : ∀ a : Fin n → O, (∀ i, a i ∈ I) → ∀ i, idealDef_274 H Λ u₀ g op a i ∈ I := by
    intro a ha i
    simp only [idealDef_274]
    split_ifs with hi
    · refine I.sub_mem (ha i) (I.mul_mem_left _ (I.mul_mem_left _ ?_))
      rw [hz]
      exact ideal_exists_lem_94 (ideal_matrix_mem_lem (ideal_matrix_eq_lem (matrix_linear_prop_lem_1584 hg ha)))
    · exact I.zero_mem
  have h_cont_hyp_150 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, idealDef_274 H Λ u₀ g op a i - idealDef_274 H Λ u₀ g op b i ∈ I ^ (m + 1) := by
    intro m a b ha hb hab i
    simp only [idealDef_274]
    split_ifs with hi
    · have hR := matrix_linear_eq_lem_9018 (Λ := Λ) hg ha hb hab
      have matrixLinearDef_1242 := matrix_linear_eq_lem_766 (Λ := Λ) (u₀ := u₀) complex_analytic_eq_lem_858 (fun j => a j - b j) ((matrix_linear_iff_lem_444 H Λ i).2 hi)
      beta_reduce at matrixLinearDef_1242
      have hr := ideal_exists_lem_94 (ideal_matrix_mem_lem (N := ad H.L O (Pi.single (op i) 1)) (ideal_matrix_eq_lem (M := artin_galois_eq_lem_1714 H u₀⁻¹) hR))
      set χ := ((complex_analytic_eq_lem_4 u₀⁻¹ (H.wt i) : Oˣ) : O)
      set κ := PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i)
      have key : matrixLinearDef_1028 H u₀ op (matrixLinearDef_842 H Λ g a) i - matrixLinearDef_1028 H u₀ op (matrixLinearDef_842 H Λ g b) i = Ring.inverse κ *
          (((artin_galois_eq_lem_1714 H u₀⁻¹ * (matrixLinearDef_842 H Λ g a - matrixLinearDef_842 H Λ g b - (((IsMatrixLinearIffPred140 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * artin_galois_eq_lem_1714 H u₀ -
            artin_galois_eq_lem_1714 H u₀ * ((IsMatrixLinearIffPred140 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum))) * ad H.L O (Pi.single (op i) 1)).trace +
            (a i - b i) * ((χ - 1) * κ)) := by
        rw [← matrixLinearDef_1242]
        simp only [matrixLinearDef_1028, mul_sub, sub_mul, trace_sub]
        ring
      have e : a i - Ring.inverse (χ - 1) * matrixLinearDef_1028 H u₀ op (matrixLinearDef_842 H Λ g a) i -
          (b i - Ring.inverse (χ - 1) * matrixLinearDef_1028 H u₀ op (matrixLinearDef_842 H Λ g b) i) =
          -(Ring.inverse (χ - 1) * Ring.inverse κ) * ((artin_galois_eq_lem_1714 H u₀⁻¹ * (matrixLinearDef_842 H Λ g a - matrixLinearDef_842 H Λ g b -
            (((IsMatrixLinearIffPred140 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * artin_galois_eq_lem_1714 H u₀ -
            artin_galois_eq_lem_1714 H u₀ * ((IsMatrixLinearIffPred140 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum))) * ad H.L O (Pi.single (op i) 1)).trace +
          (a i - b i) * (1 - (Ring.inverse (χ - 1) * (χ - 1)) * (Ring.inverse κ * κ)) := by
        linear_combination (-Ring.inverse (χ - 1)) * key
      rw [e, Ring.inverse_mul_cancel _ (hχ i hi.1 hi.2), Ring.inverse_mul_cancel _ (hκ i hi.1), mul_one, sub_self, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hr
    · simp
  obtain ⟨L, hL, hfix⟩ := matrix_linear_mem_of_ideal_lem_32 I (idealDef_274 H Λ u₀ g op) h_mem_hyp_2910 h_cont_hyp_150
  refine ⟨L, hL, fun i hi => ?_⟩
  have hi' := (matrix_linear_iff_lem_444 H Λ i).1 hi
  have h0 := congrFun hfix i
  simp only [idealDef_274, hi', ne_eq, not_false_eq_true, and_self, if_true, sub_eq_self] at h0
  have h1 : matrixLinearDef_1028 H u₀ op (matrixLinearDef_842 H Λ g L) i = 0 := by
    have := congrArg ((((complex_analytic_eq_lem_4 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * ·) h0
    simpa only [mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hχ i hi'.1 hi'.2), one_mul] using this
  have h2 := congrArg (PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i) * ·) h1
  simpa only [matrixLinearDef_1028, mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hκ i hi'.1), one_mul] using h2
end h_step_hyp_23238

section h_step_hyp_51438
open PureShimura.L PureShimura.MatrixLinearNs1452.MatrixLinearXNs
variable {H : ArtinGaloisNs1828 n l} {Λ : ArtinGaloisFramesNs l} {I : Ideal O}

theorem matrix_linear_eq_zero_lem_1676 (σ : Std H) : ∃ MatrixLinearSizeNs : Fin n → Fin l → ℤ, ∀ j, H.wt j = 0 → ∀ a, H.L.c j a a = H.wt a ⬝ᵥ MatrixLinearSizeNs j := by
  choose b hb using σ.base.1
  refine ⟨fun j k => H.L.c j (b k) (b k), fun j hj a => ?_⟩
  obtain ⟨t, ht⟩ := σ.matrix_linear_prop_of_mvpoly_poly_lem_16 (y := (Pi.single j 1 : IsPolynomialRingsEqPred490 n ℝ)) (fun i hi => by
    rw [Pi.single_apply, if_neg (fun e : i = j => hi (by rw [e]; exact hj))])
  have hd : ∀ a, ((H.L.c j a a : ℤ) : ℝ) = ∑ k, (H.wt a k : ℝ) * t k := fun a => by
    have := congrFun (congrFun ht a) a
    rw [deriv_coeff_nat_deg_eq_lem_10, Matrix.map_apply] at this
    rw [this]; simp [matrix_linear_le_lem_12, dotProduct]
  have abs_exists_of_submodule_lem_2 : ∀ k, t k = ((H.L.c j (b k) (b k) : ℤ) : ℝ) := fun k => by
    rw [hd, hb]; simp [Pi.single_apply]
  apply Int.cast_injective (α := ℝ)
  rw [hd]; simp [dotProduct, abs_exists_of_submodule_lem_2]

theorem matrix_linear_mem_of_ideal_lem_66 {J : Ideal O} {τ : O} (hτ : τ ∈ J) (v : Oˣ) (core_arithmetic_eq_lem_15176 : (v : O) = 1 + τ) (z : ℤ) :
    ((v ^ z : Oˣ) : O) - (1 + (z : O) * τ) ∈ J * J := by
  have hB : ((v⁻¹ : Oˣ) : O) * (1 + τ) = 1 := by rw [← core_arithmetic_eq_lem_15176, Units.inv_mul]
  have val_fld_2436 : ((v⁻¹ : Oˣ) : O) - (1 - τ) = ((v⁻¹ : Oˣ) : O) * (τ * τ) := by linear_combination (1 - τ) * hB
  have h_mem_hyp_2746 : τ * τ ∈ J * J := Ideal.mul_mem_mul hτ hτ
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, Units.val_mul, core_arithmetic_eq_lem_15176]
    convert_to (((v ^ (k : ℤ) : Oˣ) : O) - (1 + ((k : ℤ) : O) * τ)) * (1 + τ) + ((k : ℤ) : O) * (τ * τ) ∈ J * J using 1
    · push_cast; ring
    exact add_mem (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ h_mem_hyp_2746)
  | pred k ih =>
    rw [_root_.zpow_sub_one, Units.val_mul]
    convert_to (((v ^ (-(k : ℤ)) : Oˣ) : O) - (1 + ((-(k : ℤ) : ℤ) : O) * τ)) * ((v⁻¹ : Oˣ) : O) +
      (1 - (k : O) * τ) * (((v⁻¹ : Oˣ) : O) - (1 - τ)) + (k : O) * (τ * τ) ∈ J * J using 1
    · push_cast; ring
    rw [val_fld_2436]
    exact add_mem (add_mem (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ h_mem_hyp_2746)))
      (Ideal.mul_mem_left _ _ h_mem_hyp_2746)

theorem sum_mem_of_ideal_lem_6 {J : Ideal O} {τ : Fin l → O} (hτ : ∀ k, τ k ∈ J) (v : Fin l → Oˣ) (core_arithmetic_eq_lem_15176 : ∀ k, (v k : O) = 1 + τ k)
    (z : Fin l → ℤ) : ((complex_analytic_eq_lem_4 v z : Oˣ) : O) - (1 + ∑ k, (z k : O) * τ k) ∈ J * J := by
  classical
  have : ∀ s : Finset (Fin l), ((∏ k ∈ s, v k ^ z k : Oˣ) : O) - (1 + ∑ k ∈ s, (z k : O) * τ k) ∈ J * J := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, Units.val_mul]
      have hb : ∑ k ∈ s, (z k : O) * τ k ∈ J := Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hτ k)
      convert_to (((v k ^ z k : Oˣ) : O) - (1 + (z k : O) * τ k)) * ((∏ k ∈ s, v k ^ z k : Oˣ) : O) +
        (1 + (z k : O) * τ k) * (((∏ k ∈ s, v k ^ z k : Oˣ) : O) - (1 + ∑ k ∈ s, (z k : O) * τ k)) +
        ((z k : O) * τ k) * (∑ k ∈ s, (z k : O) * τ k) ∈ J * J using 1
      · ring
      exact add_mem (add_mem (Ideal.mul_mem_right _ _ (matrix_linear_mem_of_ideal_lem_66 (hτ k) (v k) (core_arithmetic_eq_lem_15176 k) (z k))) (Ideal.mul_mem_left _ _ ih))
        (Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (hτ k)) hb)
  exact this Finset.univ

theorem matrix_linear_ne_zero_lem_572 (v : Fin l → Oˣ) : artin_galois_eq_lem_1714 H v - 1 = diagonal fun a => ((complex_analytic_eq_lem_4 v (H.wt a) : Oˣ) : O) - 1 := by
  rw [artin_galois_eq_lem_1714, ← diagonal_one, diagonal_sub]

theorem matrix_linear_eq_lem_9918 {op : Fin n → Fin n} (complex_analytic_eq_lem_858 : ∀ i, H.wt i + H.wt (op i) = 0) {i : Fin n} (hi : H.wt i ≠ 0) (w : IsPolynomialRingsEqPred490 n O) :
    (ad H.L O w * ad H.L O (Pi.single (op i) 1)).trace = w i * PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i) := by
  classical
  rw [matrix_linear_eq_lem_11628, Finset.sum_mul, trace_sum, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, trace_smul, matrix_linear_ne_zero_lem_450, smul_eq_mul]
  · intro j _ hj
    rw [smul_mul_assoc, trace_smul, matrix_linear_ne_zero_lem_450, matrix_linear_eq_zero_lem_1254 (fun h => hj (matrix_linear_eq_zero_lem_154 hi h (complex_analytic_eq_lem_858 i))), smul_zero]
  · simp

theorem matrix_linear_prop_lem_220 [IsAdicComplete I O] (γ : CoreArithmeticNs654 H O) {op : Fin n → Fin n} (complex_analytic_eq_lem_858 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i))) {u₀ : Fin l → Oˣ} {M : CoreArithmeticNs1920 n O}
    (hM : M ∈ G H Λ (⊤ : Subring O))
    (matrix_linear_mem_lem_1702 : ∀ i ∈ IsMatrixLinearIffPred140 H Λ, ((artin_galois_eq_lem_1714 H u₀⁻¹ * M - 1) * ad H.L O (Pi.single (op i) 1)).trace = 0)
    {m : ℕ} {u₁ : Fin l → Oˣ} (h1 : IsIdealIdealMemPred4 I (artin_galois_eq_lem_1714 H u₁ - artin_galois_eq_lem_1714 H u₀)) (h2 : IsIdealIdealMemPred4 (I ^ (m + 1)) (M - artin_galois_eq_lem_1714 H u₁)) :
    ∃ tensorLiouvilleDef_56 : Fin l → Oˣ, IsIdealIdealMemPred4 I (artin_galois_eq_lem_1714 H tensorLiouvilleDef_56 - artin_galois_eq_lem_1714 H u₀) ∧ IsIdealIdealMemPred4 (I ^ (m + 1 + 1)) (M - artin_galois_eq_lem_1714 H tensorLiouvilleDef_56) := by
  classical
  set J := I ^ (m + 1) with matrix_eq_zero_lem_168
  have hJI : J ≤ I := Ideal.pow_le_self (Nat.succ_ne_zero m)
  have h_le_hyp_4674 : J * J ≤ I ^ (m + 1 + 1) := by rw [matrix_eq_zero_lem_168, ← pow_add]; exact Ideal.pow_le_pow_right (by omega)
  set N := artin_galois_eq_lem_1714 H u₁⁻¹ * M with hN
  set Y := N - 1 with h_step_hyp_54166
  have hMN : M = artin_galois_eq_lem_1714 H u₁ * N := by rw [hN, ← mul_assoc, matrix_linear_eq_lem_11394, one_mul]
  have h_ideal_eq_hyp_24 : N = 1 + Y := by rw [h_step_hyp_54166]; abel
  have h_dvd_hyp_186 : N ∈ G H Λ (⊤ : Subring O) := mul_mem (matrix_linear_ne_zero_lem_222 (matrix_linear_mem_lem_2716 _)) hM
  have hY : IsIdealIdealMemPred4 J Y := by
    rw [show Y = artin_galois_eq_lem_1714 H u₁⁻¹ * (M - artin_galois_eq_lem_1714 H u₁) by rw [h_step_hyp_54166, hN, mul_sub, matrix_linear_mem_lem_1960]]
    exact ideal_matrix_eq_lem h2
  have h_le_hyp_6318 : MatrixLinearNs2814 H.L N := matrix_linear_mem_lem_466 γ.toArtinGaloisNs636 h_dvd_hyp_186
  have hd : ∀ j, IsIdealIdealMemPred4 (J * J) (ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y)) := by
    intro j
    have hN1 := h_le_hyp_6318 (Pi.single j 1)
    rw [h_ideal_eq_hyp_24, add_mulVec, one_mulVec, matrix_linear_eq_lem_7480] at hN1
    rw [show ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y) =
      -((1 + Y) * ad H.L O (Pi.single j 1) - (ad H.L O (Pi.single j 1) + ad H.L O (Y *ᵥ Pi.single j 1)) * (1 + Y)) -
        ad H.L O (Y *ᵥ Pi.single j 1) * Y by noncomm_ring, hN1, sub_self, neg_zero, zero_sub, ← zero_sub]
    exact matrix_eq_lem_2434 matrix_le_lem_94 (ideal_matrix_eq_lem_4 (ideal_mem_lem_40 (ideal_eq_lem_374 hY _)) hY)
  obtain ⟨w, hw, h_step_hyp_40744⟩ := matrix_linear_prop_of_ideal_lem_40 γ.toArtinGaloisNs636 hY hd
  have h_step_hyp_17450 : IsIdealIdealMemPred4 (I ^ (m + 1 + 1)) (Y - ad H.L O w) := matrix_linear_eq_lem_13242 h_le_hyp_4674 h_step_hyp_40744
  have core_arithmetic_eq_lem_3242 : IsIdealIdealMemPred4 I (artin_galois_eq_lem_1714 H (u₀⁻¹ * u₁) - 1) := by
    rw [show artin_galois_eq_lem_1714 H (u₀⁻¹ * u₁) - 1 = artin_galois_eq_lem_1714 H u₀⁻¹ * (artin_galois_eq_lem_1714 H u₁ - artin_galois_eq_lem_1714 H u₀) by rw [mul_sub, matrix_linear_mem_lem_1960, matrix_linear_eq_lem_1886]]
    exact ideal_matrix_eq_lem h1
  have hwr : ∀ i, H.wt i ≠ 0 → w i ∈ I ^ (m + 1 + 1) := by
    intro i hi
    have h_le_hyp_6662 : H.wt (op i) ≠ 0 := fun e => hi (by simpa [e] using complex_analytic_eq_lem_858 i)
    by_cases hΛ : H.wt i ∈ Λ
    · have h0 := matrix_linear_mem_lem_1702 i ((matrix_linear_iff_lem_444 H Λ i).2 ⟨hi, hΛ⟩)
      set E := ad H.L O (Pi.single (op i) 1)
      have e1 : artin_galois_eq_lem_1714 H u₀⁻¹ * M - 1 = (artin_galois_eq_lem_1714 H (u₀⁻¹ * u₁) - 1) + (artin_galois_eq_lem_1714 H (u₀⁻¹ * u₁) - 1) * Y + (Y - ad H.L O w) + ad H.L O w := by
        rw [hMN, h_ideal_eq_hyp_24, ← matrix_linear_eq_lem_1886]; noncomm_ring
      rw [e1, add_mul, add_mul, add_mul, trace_add, trace_add, trace_add, matrix_linear_eq_lem_9918 complex_analytic_eq_lem_858 hi] at h0
      rw [matrix_linear_ne_zero_lem_572 (H := H) (u₀⁻¹ * u₁), matrix_eq_zero_lem_290 h_le_hyp_6662, zero_add] at h0
      rw [← matrix_linear_ne_zero_lem_572 (H := H) (u₀⁻¹ * u₁)] at h0
      have hx : w i * PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i) ∈ I ^ (m + 1 + 1) := by
        rw [show w i * PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i) = -(((artin_galois_eq_lem_1714 H (u₀⁻¹ * u₁) - 1) * Y * E).trace + ((Y - ad H.L O w) * E).trace) by
          linear_combination h0]
        refine neg_mem (add_mem ?_ (ideal_exists_lem_94 (ideal_matrix_mem_lem h_step_hyp_17450)))
        rw [show m + 1 + 1 = 1 + (m + 1) by omega, pow_add, pow_one]
        exact ideal_exists_lem_94 (ideal_matrix_mem_lem (ideal_matrix_eq_lem_4 core_arithmetic_eq_lem_3242 hY))
      rw [show w i = w i * PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i) * Ring.inverse (PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i)) by
        rw [mul_assoc, Ring.mul_inverse_cancel _ (hκ i hi), mul_one]]
      exact Ideal.mul_mem_right _ _ hx
    · obtain ⟨mm, ν, cr⟩ := γ.submodule_eq_lem_354.artin_galois_exists_lem_268 hi (complex_analytic_eq_lem_858 i)
      obtain ⟨a, ha⟩ := mid cr
      have hwa : H.wt a = H.wt i + H.wt (op i) := H.matrixLinearDef_1292 i (op i) a ha
      have h_coeff_eq_hyp_48 : Y ∈ PolynomialRingsNs1658 H O Λ := sub_mem (matrix_linear_mem_lem_1222 h_dvd_hyp_186) (by rw [← diagonal_one]; exact matrix_linear_mem_lem_1052 (zero_mem Λ) _)
      have h_step_hyp_52078 : Y a (op i) = 0 := h_coeff_eq_hyp_48 a (op i) (by rw [hwa, add_sub_cancel_right]; exact hΛ)
      have h_step_hyp_30428 : ad H.L O w a (op i) = w i * (H.L.c i a (op i) : O) := by
        rw [matrix_sum_eq_lem_136, Finset.sum_eq_single i]
        · intro k _ hk
          have : H.L.c k a (op i) = 0 := by
            by_contra hc
            have e := H.matrixLinearDef_1292 k (op i) a hc
            rw [hwa] at e
            exact hk (H.one k i (add_right_cancel e).symm (by rw [(add_right_cancel e).symm]; exact hi))
          rw [this, Int.cast_zero, mul_zero]
        · simp
      have hx := h_step_hyp_17450 a (op i)
      rw [Matrix.sub_apply, h_step_hyp_52078, h_step_hyp_30428, zero_sub] at hx
      have hu := γ.str i a (op i) ha
      rw [show w i = -(-(w i * (H.L.c i a (op i) : O))) * Ring.inverse ((H.L.c i a (op i) : ℤ) : O) by
        rw [neg_neg, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]]
      exact Ideal.mul_mem_right _ _ (neg_mem hx)
  obtain ⟨MatrixLinearSizeNs, h_step_hyp_18114⟩ := matrix_linear_eq_zero_lem_1676 γ.submodule_eq_lem_354
  set mvpoly_poly_weighted_homog_le_lem_2 : IsPolynomialRingsEqPred490 n O := fun j => if H.wt j = 0 then w j else 0 with h_step_hyp_18508
  have h_step_hyp_38970 : IsIdealIdealMemPred J mvpoly_poly_weighted_homog_le_lem_2 := fun j => by
    simp only [h_step_hyp_18508]; split_ifs
    · exact hw j
    · exact J.zero_mem
  have h_le_hyp_15146 : IsIdealIdealMemPred (I ^ (m + 1 + 1)) (w - mvpoly_poly_weighted_homog_le_lem_2) := fun j => by
    simp only [h_step_hyp_18508, Pi.sub_apply]; split_ifs with hj
    · rw [sub_self]; exact zero_mem _
    · rw [sub_zero]; exact hwr j hj
  set τ : Fin l → O := fun k => ∑ j, mvpoly_poly_weighted_homog_le_lem_2 j * (MatrixLinearSizeNs j k : O) with h_step_hyp_22742
  have hτ : ∀ k, τ k ∈ J := fun k => Ideal.sum_mem _ fun j _ => J.mul_mem_right _ (h_step_hyp_38970 j)
  have matrix_det_le_of_cont_lem : ad H.L O mvpoly_poly_weighted_homog_le_lem_2 = diagonal fun a => ∑ k, (H.wt a k : O) * τ k := by
    ext a b
    rw [matrix_sum_eq_lem_136, diagonal_apply]
    split_ifs with hab
    · subst hab
      have : ∀ j, mvpoly_poly_weighted_homog_le_lem_2 j * (H.L.c j a a : O) = ∑ k, (H.wt a k : O) * (mvpoly_poly_weighted_homog_le_lem_2 j * (MatrixLinearSizeNs j k : O)) := fun j => by
        by_cases hj : H.wt j = 0
        · rw [h_step_hyp_18114 j hj a]; simp only [dotProduct]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        · simp [h_step_hyp_18508, hj]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
      simp only [h_step_hyp_22742, Finset.mul_sum]
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : H.wt j = 0
      · rw [matrix_linear_eq_zero_lem_1500 hj hab, Int.cast_zero, mul_zero]
      · simp [h_step_hyp_18508, hj]
  have h_step_hyp_5298 : I ≤ (⊥ : Ideal O).jacobson := IsAdicComplete.le_jacobson_bot I
  let v : Fin l → Oˣ := fun k => (Ideal.mem_jacobson_bot.1 (h_step_hyp_5298 (hJI (hτ k))) 1).unit
  have core_arithmetic_eq_lem_15176 : ∀ k, (v k : O) = 1 + τ k := fun k => by simp [v, add_comm]
  have polynomial_rings_le_lem_1402 : IsIdealIdealMemPred4 (J * J) (artin_galois_eq_lem_1714 H v - (1 + ad H.L O mvpoly_poly_weighted_homog_le_lem_2)) := by
    rw [matrix_det_le_of_cont_lem, ← diagonal_one, diagonal_add, artin_galois_eq_lem_1714, diagonal_sub]
    intro a b
    rw [diagonal_apply]
    split_ifs with hab
    · exact sum_mem_of_ideal_lem_6 hτ v core_arithmetic_eq_lem_15176 (H.wt a)
    · exact (J * J).zero_mem
  refine ⟨u₁ * v, ?_, ?_⟩
  · rw [← matrix_linear_eq_lem_1886, show artin_galois_eq_lem_1714 H u₁ * artin_galois_eq_lem_1714 H v - artin_galois_eq_lem_1714 H u₀ = artin_galois_eq_lem_1714 H u₁ * ((artin_galois_eq_lem_1714 H v - (1 + ad H.L O mvpoly_poly_weighted_homog_le_lem_2)) + ad H.L O mvpoly_poly_weighted_homog_le_lem_2) + (artin_galois_eq_lem_1714 H u₁ - artin_galois_eq_lem_1714 H u₀) by
      noncomm_ring]
    exact matrix_eq_lem_1690 (ideal_matrix_eq_lem (matrix_eq_lem_1690 (matrix_linear_eq_lem_13242 (le_trans Ideal.mul_le_right hJI) polynomial_rings_le_lem_1402)
      (matrix_linear_eq_lem_13242 hJI (ideal_mem_lem_40 h_step_hyp_38970)))) h1
  · rw [← matrix_linear_eq_lem_1886, hMN, h_ideal_eq_hyp_24]
    rw [show artin_galois_eq_lem_1714 H u₁ * (1 + Y) - artin_galois_eq_lem_1714 H u₁ * artin_galois_eq_lem_1714 H v = artin_galois_eq_lem_1714 H u₁ * ((Y - ad H.L O w) + ad H.L O (w - mvpoly_poly_weighted_homog_le_lem_2) - (artin_galois_eq_lem_1714 H v - (1 + ad H.L O mvpoly_poly_weighted_homog_le_lem_2))) by
      rw [matrix_linear_eq_lem_7996]; noncomm_ring]
    exact ideal_matrix_eq_lem (matrix_eq_lem_2434 (matrix_eq_lem_1690 h_step_hyp_17450 (ideal_mem_lem_40 h_le_hyp_15146)) (matrix_linear_eq_lem_13242 h_le_hyp_4674 polynomial_rings_le_lem_1402))
end h_step_hyp_51438

section h_step_hyp_53790
open PureShimura.L PureShimura.MatrixLinearNs1452.MatrixLinearXNs
variable {H : ArtinGaloisNs1828 n l} {Λ : ArtinGaloisFramesNs l} {I : Ideal O}

theorem matrix_linear_exists_lem_1238 [IsAdicComplete I O] (γ : CoreArithmeticNs654 H O) {op : Fin n → Fin n} (complex_analytic_eq_lem_858 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i))) (t₀ : CoreArithmeticNs1920 n O) (ht₀ : t₀ ∈ T H (⊤ : Subring O))
    (hreg : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) (g : CoreArithmeticNs1920 n O) (h_le_hyp_13138 : g ∈ G H Λ (⊤ : Subring O))
    (hcg : IsIdealMemPred4 I g t₀) : ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), IsIdealMemPred4 I k 1 ∧ k * g = t * k := by
  classical
  obtain ⟨u₀, -, rfl⟩ := coeff_iff_lem_50.1 ht₀
  have hχ : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (((complex_analytic_eq_lem_4 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) := by
    intro i hi hΛ
    have h := hreg i hi hΛ
    simp only [artin_galois_eq_lem_1714, diagonal_apply_eq] at h
    have e : ((complex_analytic_eq_lem_4 u₀⁻¹ (H.wt i) : Oˣ) : O) * ((complex_analytic_eq_lem_4 u₀ (H.wt i) : Oˣ) : O) = 1 := by
      rw [← Units.val_mul, ← matrix_linear_eq_lem_3816, inv_mul_cancel]; simp [complex_analytic_eq_lem_4]
    rw [show ((complex_analytic_eq_lem_4 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1 = -(((complex_analytic_eq_lem_4 u₀⁻¹ (H.wt i) : Oˣ) : O) * (((complex_analytic_eq_lem_4 u₀ (H.wt i) : Oˣ) : O) - 1)) by
      linear_combination e]
    exact ((Units.isUnit _).mul h).neg
  have hg : IsIdealIdealMemPred4 I (g - artin_galois_eq_lem_1714 H u₀) := hcg
  obtain ⟨L, hL, matrix_linear_mem_lem_1702⟩ := matrix_linear_eq_zero_lem_814 (Λ := Λ) complex_analytic_eq_lem_858 hκ hχ hg
  have hsL : ∀ i ∈ IsMatrixLinearIffPred140 H Λ, H.wt i ≠ 0 ∧ H.wt i ∈ Λ := fun i hi => (matrix_linear_iff_lem_444 H Λ i).1 hi
  have h_step_hyp_53926 : ∀ i ∈ (IsMatrixLinearIffPred140 H Λ).reverse, H.wt i ≠ 0 ∧ H.wt i ∈ Λ := fun i hi => hsL i (List.mem_reverse.1 hi)
  set k := idealDef_66 H (Ring.inverse 2) (IsMatrixLinearIffPred140 H Λ) L
  set k' := idealDef_66 H (Ring.inverse 2) (IsMatrixLinearIffPred140 H Λ).reverse (-L)
  have h_le_hyp_916 : k * k' = 1 := matrix_linear_eq_lem_2392 γ.toArtinGaloisNs636 _ (fun i hi => (hsL i hi).1) L
  have h_le_hyp_2560 : k' * k = 1 := by
    have := matrix_linear_eq_lem_2392 γ.toArtinGaloisNs636 (IsMatrixLinearIffPred140 H Λ).reverse (fun i hi => (h_step_hyp_53926 i hi).1) (-L)
    rwa [List.reverse_reverse, neg_neg] at this
  have hM : matrixLinearDef_842 H Λ g L ∈ G H Λ (⊤ : Subring O) := mul_mem (mul_mem (matrix_linear_mem_lem_768 _ hsL L) h_le_hyp_13138) (matrix_linear_mem_lem_768 _ h_step_hyp_53926 (-L))
  have card_le_lem_1152 : ∀ m : ℕ, ∃ u₁ : Fin l → Oˣ, IsIdealIdealMemPred4 I (artin_galois_eq_lem_1714 H u₁ - artin_galois_eq_lem_1714 H u₀) ∧ IsIdealIdealMemPred4 (I ^ (m + 1)) (matrixLinearDef_842 H Λ g L - artin_galois_eq_lem_1714 H u₁) := by
    intro m
    induction m with
    | zero => exact ⟨u₀, by rw [sub_self]; exact matrix_le_lem_94, by rw [zero_add, pow_one]; exact matrix_linear_prop_lem_1584 hg hL⟩
    | succ m ih =>
      obtain ⟨u₁, h1, h2⟩ := ih
      exact matrix_linear_prop_lem_220 γ complex_analytic_eq_lem_858 hκ hM matrix_linear_mem_lem_1702 h1 h2
  have absDef_164 : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hoff : ∀ a b, a ≠ b → matrixLinearDef_842 H Λ g L a b = 0 := by
    intro a b hab
    refine IsHausdorff.haus' (I := I) _ fun m => (absDef_164 _ _ _).2 ?_
    obtain ⟨u₁, -, h2⟩ := card_le_lem_1152 m
    have := h2 a b
    rw [Matrix.sub_apply, artin_galois_eq_lem_1714, diagonal_apply_ne _ hab, sub_zero] at this
    rw [sub_zero]
    exact Ideal.pow_le_pow_right m.le_succ this
  have h_log_hyp_324 : matrixLinearDef_842 H Λ g L = diagonal fun a => matrixLinearDef_842 H Λ g L a a := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [diagonal_apply_ne _ hab, hoff a b hab]
  obtain ⟨M', -, hMM'⟩ := matrix_linear_exists_lem_162 γ.toArtinGaloisNs636 hM
  have h_coeff_eq_hyp_48 : matrixLinearDef_842 H Λ g L ∈ PolynomialRingsNs1658 H O {0} := by rw [h_log_hyp_324]; exact matrix_linear_mem_lem_1052 (Set.mem_singleton 0) _
  have h_step_hyp_29554 : matrixLinearDef_842 H Λ g L ∈ T H (⊤ : Subring O) := γ.tor (matrix_linear_mem_lem_466 γ.toArtinGaloisNs636 hM) hMM' h_coeff_eq_hyp_48 fun _ => Subring.mem_top _
  refine ⟨k, matrix_linear_mem_lem_768 _ hsL L, _, h_step_hyp_29554, fun i j => abs_eq_lem_1350 _ hL i j, ?_⟩
  rw [matrixLinearDef_842, mul_assoc, h_le_hyp_2560, mul_one]
end h_step_hyp_53790

open PureShimura.L PureShimura.MatrixLinearNs1452.MatrixLinearXNs in
theorem matrix_linear_eq_lem_3572 : LinIndepAbsStruct := by
  intro n l H σ
  obtain ⟨c₀, hc₀⟩ := MatrixLinearStruct130 σ
  choose op complex_analytic_eq_lem_858 h_le_hyp_14672 using σ.matrix_linear_eq_lem_3368
  have h_step_hyp_48446 : ∀ i, PureShimura.matrix_linear_mem_lem_2370 H.L ℤ i (op i) ≠ 0 := fun i h => h_le_hyp_14672 i (by
    have : PureShimura.matrix_linear_mem_lem_2370 H.L ℝ i (op i) = ((PureShimura.matrix_linear_mem_lem_2370 H.L ℤ i (op i) : ℤ) : ℝ) := by simp [PureShimura.matrix_linear_mem_lem_2370]
    rw [this, h, Int.cast_zero])
  obtain ⟨c1, hc1⟩ := Finite.exists_le fun i : Fin n => (PureShimura.matrix_linear_mem_lem_2370 H.L ℤ i (op i)).natAbs
  refine ⟨c₀ + c1 + 2, by omega, fun Λ O _ I _ _ ok => ?_⟩
  have hu : IsUnit (((c₀ + c1 + 2).factorial : ℕ) : O) := ok.unit'
  have γ : CoreArithmeticNs654 H O := hc₀ _ (by omega) O hu
  have hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i)) := fun i _ => by
    have : PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i) = ((PureShimura.matrix_linear_mem_lem_2370 H.L ℤ i (op i) : ℤ) : O) := by simp [PureShimura.matrix_linear_mem_lem_2370]
    rw [this]
    exact val_mem_lem_76 hu (h_step_hyp_48446 i) ((hc1 i).trans (by omega))
  refine ⟨fun t₀ ht₀ hreg g hg hcg => matrix_linear_exists_lem_1238 γ complex_analytic_eq_lem_858 hκ t₀ ht₀ hreg g hg hcg, fun y₀ y hy0 hu' hy => ?_⟩
  exact matrix_linear_exists_of_ideal_lem_6 I (Ring.mul_inverse_cancel _ γ.two) y₀ y hy0 hu' hy

end PureShimura.MatrixLinearNs1452
