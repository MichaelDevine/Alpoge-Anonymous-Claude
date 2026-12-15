import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLinearEq
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.MatrixLinearNs2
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
theorem matrix_linear_eq_lem_13710 (u : Fin l → Rˣ) (i) (a : R) : artin_galois_eq_lem_1714 H u * x H i a = x H i (complex_analytic_eq_lem_4 u (H.wt i) * a) * artin_galois_eq_lem_1714 H u := matrix_linear_lt_lem_144 (matrix_eq_zero_lem_176 u i) a
theorem matrix_linear_eq_lem_8562 (u : Fin l → Rˣ) (i) (a : R) : x H i a * artin_galois_eq_lem_1714 H u = artin_galois_eq_lem_1714 H u * x H i ((complex_analytic_eq_lem_4 u (H.wt i))⁻¹.1 * a) := by
  rw [matrix_linear_eq_lem_13710, Units.mul_inv_cancel_left]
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
theorem matrix_linear_exists_lem_1222 (h : g ∈ T H A) (hu : g' ∈ U H A Ψ) : ∃ y ∈ U H A Ψ, g * g' = y * g := by
  obtain ⟨u, a, rfl⟩ := coeff_iff_lem_50.1 h
  exact matrix_linear_exists_lem_638 _ (fun i b c d e => ⟨_, matrix_linear_ne_zero_lem_592 b c (mul_mem (matrix_linear_mem_lem_1000 a _).1 e), matrix_linear_eq_lem_13710 u i d⟩) hu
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

end PureShimura.MatrixLinearNs1452.MatrixLinearNs2
