import Proofs.CombinatoricsGraph.XMatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs228.X
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832 PureShimura.L PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv WittSubspaceNs24 matrixMatrixDef_106 coeff_deg_sum_mem_lem)

variable {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} (ρ : ArtinGaloisNs2632 D 𝔱) {p d M : ℕ} {v : CoreArithmeticNs226 p} {β δ η : CoreArithmeticNs1920 D.n ℚ}
theorem matrix_linear_eq_lem_2282 (x : IsPolynomialRingsEqPred490 D.n ℂ) : ρ.ω.map Int.cast * ad D.L ℂ x = ad D.L ℂ x * ρ.ω.map Int.cast := by
  simp only [ad, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := congrArg (Int.castRingHom ℂ).mapMatrix (ρ.cen.2.1 (Pi.single j 1))
  rw [map_mul, map_mul, show ad D.L ℤ (Pi.single j 1) = D.L.c j by ext; simp [ad, Pi.single_apply]] at this
  exact this
theorem submodule_abs_mem_lem {A : CoreArithmeticNs1920 D.n ℂ} {x : IsPolynomialRingsEqPred490 D.n ℂ} {l : ℂ} (h : A *ᵥ x = l • x) (m : ℕ) : (A ^ m) *ᵥ x = l ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
theorem all {ι : Type} (e : Module.Basis ι ℂ (IsPolynomialRingsEqPred490 D.n ℂ)) (A : CoreArithmeticNs1920 D.n ℂ) (W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)) (h : ∀ j, A *ᵥ e j ∈ W) (z) :
    A *ᵥ z ∈ W := (Submodule.span_le (p := W.comap A.mulVecLin)).2 (Set.range_subset_iff.2 h) (e.mem_span z)
theorem matrix_linear_eq_lem_494 (α : CoreArithmeticNs1920 D.n ℚ) (x) : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (α *ᵥ x)) = coeff_deg_sum_mem_lem α *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) := (congrArg mvpoly_poly_eq_lem_10 (matrix_eq_lem_1592 α x)).symm.trans (matrix_prime_coprime_eq_lem α _)
theorem matrix_ne_lem_12 (t : ℚ) (x : CoreArithmeticNs1920 D.n ℚ) : coeff_deg_sum_mem_lem (t • x) = (t : ℂ) • coeff_deg_sum_mem_lem x := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem det_eq_lem_342 {f : Fin 3 → ℂ} (h : f 1 = 1) (h' : f 0 * f 2 = 1) {a b} (n : a ≠ b) (e : f a = f b) (c) : f c ^ 2 = 1 := by
  have : f 0 = f 2 := by fin_cases a <;> fin_cases b <;> simp_all [eq_comm (a := (1 : ℂ))]
  fin_cases c <;> simp_all [pow_two]
theorem matrix_linear_eq_of_prime_coprime_lem_2 (hp : p.Prime) (c : d.Coprime p) (h : ArtinGaloisNs3002 D D (d * p) β) : MatrixLinearNs36 v.V.toSubring ((p : ℂ) • coeff_deg_sum_mem_lem β) := by
  have := (artin_galois_eq_lem_6298 h).smul (val_ne_zero_of_prime_coprime_lem (v := v) hp c).2
  rwa [Nat.cast_mul, mul_smul, inv_smul_smul₀ (val_ne_zero_of_prime_coprime_lem (v := v) hp c).1] at this
theorem matrix_linear_eq_lem_11854 (hk : ArtinGaloisNs3002 D D d δ) (f : ∀ a ∈ 𝔱, δ *ᵥ a = a) : ∃ x : _ → ℂ, (∀ j, coeff_deg_sum_mem_lem δ *ᵥ ρ.e j = x j • ρ.e j) ∧
    ∀ τ, x (τ, 1) = 1 ∧ x (τ, 0) * x (τ, 2) = 1 := by
  have o : ∀ τ, coeff_deg_sum_mem_lem δ *ᵥ ρ.e (τ, 1) = ρ.e (τ, 1) := fun τ => (Submodule.span_le (p := LinearMap.eqLocus (coeff_deg_sum_mem_lem δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (matrix_linear_eq_lem_494 δ a).symm.trans (by rw [f a m]; rfl)) (ρ.tor τ)
  choose x hx using LinearRecurrenceNs94.core_arithmetic_eq_lem_7054 ρ.wt (combinatorics_graph_eq_lem_2026 hk) o
  refine ⟨x, hx, fun τ => ⟨smul_left_injective ℂ (ρ.e.ne_zero _) (((hx _).symm.trans (o τ)).trans (one_smul _ _).symm), ?_⟩⟩
  obtain ⟨⟨s, c⟩, n⟩ : ∃ b, ρ.e (τ, 0) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ ρ.e b ≠ 0 := by_contra fun z => ρ.e.ne_zero (τ, 0)
    (eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_14 D.mem) (dotProduct_eq_zero _ fun y => by
      rw [← dotProduct_mulVec, ← ρ.e.sum_repr y]; simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul,
        fun b => not_not.1 (not_exists.1 z b), smul_zero, Finset.sum_const_zero]))
  have k := matrix_eq_lem_1636 (L := D.L) (ρ.e (τ, 1)) (ρ.e (τ, 0)) (ρ.e (s, c))
  rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, ← neg_smul] at k
  have k := mul_right_cancel₀ n k
  obtain ⟨rfl, rfl⟩ : τ = s ∧ c = 2 := by
    by_cases e : τ = s
    · refine ⟨e, Fin.ext (Nat.cast_injective (R := ℂ) ?_)⟩
      rw [ite_eq_left rfl, ite_eq_left e] at k
      simp only [Fin.val_zero, Nat.cast_zero, Fin.val_two, Nat.cast_ofNat] at k ⊢
      linear_combination -k
    · simp [e] at k
  have := congrArg (fun X => ρ.e (τ, 0) ⬝ᵥ X *ᵥ ρ.e (τ, 2)) ((combinatorics_graph_eq_lem_2026 hk).matrix_linear_mem_lem_2370 (matrix_linear_eq_lem_3484 hk))
  simp only [← mulVec_mulVec] at this
  rw [dotProduct_mulVec, vecMul_transpose, hx, hx, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul] at this
  exact mul_right_cancel₀ n (this.trans (one_mul _).symm)
theorem val_eq_lem_176 {σ} {x : _ → ℂ} (h : WittSubspaceNs24 v 𝔱 M (ρ.e (σ, 1)) δ) (e : ∀ j, coeff_deg_sum_mem_lem δ *ᵥ ρ.e j = x j • ρ.e j) (j) :
    v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) :=
  h.2.2.2 _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (e j)
theorem matrix_linear_ne_lem_136 {σ} {x : _ → ℂ} (h : WittSubspaceNs24 v 𝔱 M (ρ.e (σ, 1)) δ) (e : ∀ j, coeff_deg_sum_mem_lem δ *ᵥ ρ.e j = x j • ρ.e j) {N : ℕ} (o : 0 < N)
    {c : Fin 3} (n : c ≠ 1) : x (σ, c) ^ N ≠ 1 := fun z => by
  have := congrArg v.V.valuation z
  rw [map_pow, map_one, pow_eq_one_iff_of_nonneg zero_le o.ne', val_eq_lem_176 ρ h e, ite_eq_left rfl, zpow_eq_one_iff_right₀ zero_le v.lt.ne] at this
  exact n (Fin.ext (by simp only [Fin.val_one] at this ⊢; omega))
theorem submodule_exists_lem_22 (σ) : CoreArithmeticNs966 𝔱 (ρ.e (σ, 1)) := ⟨Submodule.span_mono (by rintro _ ⟨a, m, rfl⟩; exact ⟨_, submodule_iff_lem_144 m, rfl⟩) (ρ.tor σ), fun x l n e =>
  by_contra fun z => n (ρ.e.repr.injective (Finsupp.ext fun j => (LinearRecurrenceNs94.core_arithmetic_eq_zero_lem_128 ρ.e (ρ.wt σ) e fun q => z
    ⟨if σ = j.1 then 1 - (j.2.1 : ℤ) else 0, q.symm.trans (by split_ifs <;> simp)⟩).trans (by simp)))⟩
theorem matrix_linear_not_lem_8 (convexMeasureDef_126 : D.CoreArithmeticNs236 ⊤ D.y₀) {ι : Type} (g : ι → CoreArithmeticNs1920 D.n ℚ) (x : ι → _ → ℂ) (e : ∀ i j, coeff_deg_sum_mem_lem (g i) *ᵥ ρ.e j = x i j • ρ.e j)
    (n : ∀ j, ∃ i, ∀ c, c ≠ 1 → x i (ρ.J j, c) ≠ 1) (τ) (h : ∀ i c, x i (τ, c) = 1) : False := by
  let Ω : CoreArithmeticNs1920 D.n ℂ := ρ.ω.map Int.cast - ρ.a τ • 1
  have eΩ : ∀ j, Ω *ᵥ ρ.e j = (ρ.a j.1 - ρ.a τ) • ρ.e j := fun j => by
    rw [sub_mulVec, ρ.cen.2.2, smul_mulVec, one_mulVec, sub_smul]
  have e' : ∀ i j, (coeff_deg_sum_mem_lem (g i) - 1) *ᵥ ρ.e j = (x i j - 1) • ρ.e j := fun i j => by rw [sub_mulVec, e, one_mulVec, sub_smul, one_smul]
  let R := LinearMap.range Ω.mulVecLin
  let U : MatrixLinearNs1520 D.n := (R.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)
  have c : ∀ y : IsPolynomialRingsEqPred490 D.n ℚ, mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y) = Rat.castHom ℂ ∘ y := fun y => funext fun _ => Complex.ofReal_ratCast _
  have u : ∀ y, y ∈ U ↔ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y) ∈ R := fun y => c y ▸ Iff.rfl
  have b : ∀ j, Pi.basisFun ℂ _ j = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (Pi.single j 1 : IsPolynomialRingsEqPred490 D.n ℚ)) := fun j => funext fun a => by
    simp [c, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  have s : ∀ i z, (coeff_deg_sum_mem_lem (g i) - 1) *ᵥ z ∈ core_arithmetic_le_lem U := fun i => all (Pi.basisFun ℂ _) _ _ fun j => by
    have q : coeff_deg_sum_mem_lem (g i - 1) = coeff_deg_sum_mem_lem (g i) - 1 := (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (congrArg _ matrix_mem_lem_142)
    rw [b, ← q, ← matrix_linear_eq_lem_494]
    refine Submodule.subset_span ⟨_, (u _).2 ?_, rfl⟩
    rw [matrix_linear_eq_lem_494, q]
    refine all ρ.e _ _ (fun ⟨σ, a⟩ => ?_) _
    rw [e']
    by_cases o : σ = τ
    · rw [o, h, sub_self, zero_smul]; exact zero_mem _
    · exact R.smul_mem _ ((R.smul_mem_iff (sub_ne_zero.2 (ρ.cen.1.ne o))).1 ⟨_, eΩ (σ, a)⟩)
  have t := convexMeasureDef_126.2 U (fun y _ y' m => (u _).2 (by
    obtain ⟨z, f⟩ := (u _).1 m
    refine ⟨ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y)) *ᵥ z, ?_⟩
    rw [matrix_linear_eq_lem_494, ← f, show coeff_deg_sum_mem_lem (ad D.L ℚ y) = _ from matrix_sum_eq_lem_132 (Rat.castHom ℂ) y, ← c, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      mulVec_mulVec, sub_mul, mul_sub, matrix_linear_eq_lem_2282, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])) (by
    rintro _ ⟨-, z, rfl⟩
    have := all ρ.e (ad D.L ℂ (Complex.I • mvpoly_poly_eq_lem_10 D.y₀)) (core_arithmetic_le_lem U) (fun ⟨σ, a⟩ => by
      rw [ρ.matrix_linear_eq_lem_1488, sum_mem_lem_2116, sum_mulVec]
      refine sum_mem fun j _ => ?_
      rw [ρ.wt]
      split_ifs with o
      · obtain ⟨i, n⟩ := n j
        obtain rfl : ρ.J j = σ := o
        by_cases q : a = 1
        · simp [q]
        · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (sub_ne_zero.2 (n a q))).1 (e' i _ ▸ s i _))
      · simp) (mvpoly_poly_eq_lem_10 z)
    rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, Submodule.smul_mem_iff _ Complex.I_ne_zero, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158] at this
    exact matrix_linear_iff_lem_1258.2 fun φ => convex_measure_iff_lem_52.1 this (φ ∘ₗ Complex.reLm.restrictScalars ℚ))
  obtain ⟨z, f⟩ := all (Pi.basisFun ℂ _) 1 R (fun j => by rw [one_mulVec, b]; exact (u _).1 (t trivial)) (ρ.e (τ, 0))
  simpa [show Ω *ᵥ z = _ from f] using LinearRecurrenceNs94.norm_le_of_matrix_abs_lem_2 ρ.e eΩ z (τ, 0)
theorem matrix_linear_eq_lem_8860 {S : Set (CoreArithmeticNs1920 D.n ℚ)} (sp : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ S) {A : CoreArithmeticNs1920 D.n ℂ} {h : IsPolynomialRingsEqPred490 D.n ℂ}
    (f : ∀ s ∈ S, A *ᵥ coeff_deg_sum_mem_lem s *ᵥ h = coeff_deg_sum_mem_lem s *ᵥ h) (x : IsPolynomialRingsEqPred490 D.n ℂ) : A *ᵥ ad D.L ℂ x *ᵥ h = ad D.L ℂ x *ᵥ h := by
  have k : ∀ s ∈ Submodule.span ℚ S, A *ᵥ coeff_deg_sum_mem_lem s *ᵥ h = coeff_deg_sum_mem_lem s *ᵥ h := fun s m => by
    induction m using Submodule.span_induction with
    | mem x m => exact f x m
    | zero => simp
    | add x y _ _ a b => rw [show coeff_deg_sum_mem_lem (x + y) = coeff_deg_sum_mem_lem x + coeff_deg_sum_mem_lem y from map_add (Rat.castHom ℂ).mapMatrix x y, add_mulVec, mulVec_add, a, b]
    | smul t x _ a => rw [matrix_ne_lem_12, smul_mulVec, mulVec_smul, a]
  simp only [ad, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← matrixLinearDef_906, show matrixMatrixDef_106 (D.L.c j) = ad D.L ℚ (Pi.single j 1) by simp [ad, Pi.single_apply]]
  exact k _ (sp _)
theorem core_arithmetic_prop_lem_2 (hp : p.Prime) (c : M.Coprime p) {r : ℕ} (hr : r.Prime) (b : ArtinGaloisNs3002 D D p β) (h : IsArtinGaloisExistsPred490 D r M η)
    (m : MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem (β * η * β⁻¹))) : IsArtinGaloisExistsPred490 D r M (β * η * β⁻¹) := by
  obtain ⟨⟨j, h⟩, k, A, e⟩ := h
  obtain ⟨-, mvpoly_poly_eq_lem_1986, -, -, ⟨B, polynomial_rings_eq_lem_4406⟩, B', polynomial_rings_eq_lem_3516⟩ := complex_analytic_iff_lem_66.1 b
  obtain ⟨M0, Mi⟩ := val_ne_zero_of_prime_coprime_lem (v := v) hp c
  have MatrixLinearNs328 : (M : ℚ) ≠ 0 := by exact_mod_cast M0
  obtain ⟨Z, z⟩ := matrix_linear_prop_lem_304 (v := v) hp (α := (M : ℚ)⁻¹ • (r : ℚ) ^ k • (β * η * β⁻¹ - 1)) (fun x y => by
    simpa [one_apply, apply_ite (Rat.cast : ℚ → ℂ)] using ((m.core_arithmetic_prop_lem_12 .mvpoly_poly_eq_lem).smul (pow_mem (natCast_mem _ r) k)).smul Mi x y) 2 ⟨B * A * B', by
      rw [matrix_eq_lem_1324, matrix_eq_lem_1324, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, (eq_inv_smul_iff₀ MatrixLinearNs328).2 e.symm]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one, mvpoly_poly_eq_lem_1986]
      module⟩
  have q : Eqv r M (β * η * β⁻¹) 1 := ⟨k, Z, by rw [z, smul_inv_smul₀ MatrixLinearNs328]⟩
  obtain ⟨_, _, a⟩ := artin_galois_exists_lem_706 (matrix_eq_lem_350 ▸ q : Eqv r M _ (matrixMatrixDef_106 1))
  exact ⟨abs_eq_lem_482 hr (complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 b h) (core_arithmetic_eq_lem_25606 b)) a, q⟩
def MatrixLinearNs2806 (v : CoreArithmeticNs226 p) (σ : Fin ρ.r) (β : CoreArithmeticNs1920 D.n ℚ) : Prop := (∃ d : ℕ, d.Coprime p ∧ ArtinGaloisNs3002 D D (d * p) β) ∧
  MatrixLinearNs36 v.V.toSubring ((ρ.ω.map Int.cast - ρ.a σ • 1) * coeff_deg_sum_mem_lem β) ∧ ¬ MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem β)
variable (k : (matrix_linear_mem_lem_2370 D.L ℂ).det⁻¹ ∈ v.V)
include k
theorem matrix_mem_of_det_lem (h : ArtinGaloisNs3002 D D d β) (m : MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem β)) : MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem β⁻¹) :=
  IsNormNormLePred k (matrix_linear_eq_lem_1504 h ▸ MatrixLinearNs36.mul (fun i j => m j i) det_mem_lem_8)
theorem matrix_linear_mem_lem_994 (h : ArtinGaloisNs3002 D D d β) (m : ∀ i, MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem β⁻¹ * coeff_deg_sum_mem_lem (ad D.L ℚ (Pi.single i 1)) * coeff_deg_sum_mem_lem β)) : MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem β) := by
  refine combinatorics_graph_eq_lem_4208 h ▸ matrix_mem_of_det_lem k (core_arithmetic_eq_lem_25606 h) (IsNormNormLePred k fun i j => ?_)
  have e := m j
  rw [show coeff_deg_sum_mem_lem (ad D.L ℚ _) = _ from matrix_sum_eq_lem_132 (Rat.castHom ℂ) _, ← (combinatorics_graph_eq_lem_2026 (core_arithmetic_eq_lem_25606 h)).matrix_linear_eq_lem_11628 (matrix_eq_lem_1966 h),
    show Rat.castHom ℂ ∘ Pi.single j 1 = Pi.single j 1 from funext fun a => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]] at e
  rw [show (matrix_linear_mem_lem_2370 D.L ℂ * coeff_deg_sum_mem_lem β⁻¹) i j = Pi.single i 1 ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ coeff_deg_sum_mem_lem β⁻¹ *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply], matrix_linear_eq_lem_12614]
  refine sum_mem fun y _ => (MatrixLinearNs36.ad fun z => ?_).mul e y y
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
open IsLocalRing in
theorem card_le_of_mvpoly_poly_lem_20 (combinatoricsGraphDef_234 : IsPrimeZmodExistsPred14) (matrix_linear_eq_lem_12938 : IsFinrankSubmodulePrimeExistsPred) {E E' : CoreArithmeticNs1920 D.n ℂ} {t : Fin D.n ≃ Fin ρ.r × Fin 3} (i : E' * E = 1)
    (h_eq_hyp_1880 : ρ.ω.map Int.cast = E * diagonal ((fun j => ρ.a j.1) ∘ t) * E') (a : MatrixLinearNs36 v.V.toSubring E) (a' : MatrixLinearNs36 v.V.toSubring E')
    (u : ∀ σ τ, (ρ.a σ - ρ.a τ)⁻¹ ∈ v.V) (hp : p.Prime) (p2 : p ≠ 2) (σ) : ∃ (S : Finset (IsPolynomialRingsEqPred490 D.n (ZMod p))) (MatrixLinearNs1998 : CoreArithmeticNs1920 D.n ℚ → _ → Prop),
      S.card ≤ p + 1 ∧ (∀ β, MatrixLinearNs2806 ρ v σ β → ∃ s ∈ S, MatrixLinearNs1998 β s) ∧ ∀ β β' s, MatrixLinearNs1998 β s → MatrixLinearNs1998 β' s → MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem (β⁻¹ * β')) := by
  classical
  have am : ∀ σ, ρ.a σ ∈ v.V := fun σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (matrix_linear_iff_lem_1086 i a a').1 (h_eq_hyp_1880 ▸ matrixLinearDef_906 ρ.ω ▸ matrix_linear_iff_lem_600 ρ.ω) _
    rwa [t.apply_symm_apply] at this
  have l := v.lt
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using matrix_linear_le_lem_2338 m h
  have := Fact.mk hp
  have := matrix_linear_eventually_lem_106 (v := v) hp
  let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
  let a₀ := fun τ => (⟨_, am τ⟩ : v.V)
  let E₀ : CoreArithmeticNs1920 D.n v.V := of fun x y => ⟨_, a x y⟩
  let E₁ : CoreArithmeticNs1920 D.n v.V := of fun x y => ⟨_, a' x y⟩
  have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
  have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
  have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (h_eq_hyp_1880.trans (by
    simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
  have det_le_lem_16 : ∀ (R : Type) [CommRing R], (matrix_linear_mem_lem_2370 D.L R).det = (matrix_linear_mem_lem_2370 D.L ℤ).det := fun R _ => (Int.cast_det _).symm
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := finrank_submodule_eq_zero_of_det_prime_lem ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
    (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
    (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
    ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
      have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
        nu (sub_ne_zero.2 (ρ.cen.1.ne n)) (u _ _) ((val_lt_of_mvpoly_poly_lem_10 (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
      exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
    (matrix_linear_eq_lem_9502 ρ _) (fun z => nu (det_ne_zero_lem_14 D.mem) k (by
      obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((det_le_lem_16 _).symm.trans z)
      rw [det_le_lem_16, e, Int.cast_mul, Int.cast_natCast]; exact matrix_linear_le_lem_2338 (intCast_mem _ m) l))
  obtain ⟨ln, S, s1, s2⟩ := matrix_linear_eq_lem_12938 _ p _ W p2 matrix_eq_zero_lem_248 abelianHeightsDef_260 complexAnalyticDef_38
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have matrix_linear_eq_lem_6312 : ∀ {B B' : CoreArithmeticNs1920 D.n ℤ} {β β'} {d d' : ℕ}, matrixMatrixDef_106 B = ((d * p : ℕ) : ℚ) • β → matrixMatrixDef_106 B' = ((d' * p : ℕ) : ℚ) • β' →
      matrixMatrixDef_106 (Bᵀ * matrix_linear_mem_lem_2370 D.L ℤ * B') = (p ^ 2 : ℚ) • ((d * d' : ℕ) : ℚ) • (βᵀ * matrix_linear_mem_lem_2370 D.L ℚ * β') := fun {B B' β β' d d'} e e' => by
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324, show matrixMatrixDef_106 Bᵀ = (matrixMatrixDef_106 B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, smul_smul]
    exact congrArg₂ _ (by push_cast; ring) rfl
  refine ⟨S, fun β s => ∃ d : ℕ, d.Coprime p ∧ ArtinGaloisNs3002 D D (d * p) β ∧ ∃ B, matrixMatrixDef_106 B = ((d * p : ℕ) : ℚ) • β ∧ MatrixLinearNs774 (p ^ 2) (Bᵀ * matrix_linear_mem_lem_2370 D.L ℤ * B) 0 ∧
    ∃ u : IsPolynomialRingsEqPred490 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u, s1, fun β ⟨⟨d, co, b⟩, e, n⟩ => ?_, ?_⟩
  · obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, ⟨B, eB⟩, -⟩ := complex_analytic_iff_lem_66.1 b
    have o : Bᵀ * matrix_linear_mem_lem_2370 D.L ℤ * B = (p : ℤ) ^ 2 • (d * d : ℤ) • matrix_linear_mem_lem_2370 D.L ℤ := matrix_eq_lem_362 (by
      rw [matrix_linear_eq_lem_6312 eB eB, L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 polynomial_rings_eq_lem_4406.1 mvpoly_poly_eq_lem_1986, matrix_eq_lem_2158, matrix_eq_lem_2158]; push_cast; rfl)
    let x := fun j i => (B i j : ZMod p)
    have x0 : ∀ j j', x j ⬝ᵥ matrix_linear_mem_lem_2370 D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
      simpa [mul_apply, mulVec, dotProduct, matrix_linear_mem_lem_2370, x, -zsmul_eq_mul] using
        congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
    have polynomialRingsDef_244 : B.map Int.cast = (p : ℂ) • (d : ℂ) • coeff_deg_sum_mem_lem β := (matrixLinearDef_906 B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp [mul_assoc, mul_left_comm])
    have tensorLiouvilleDef_118 : ∀ j, x j ∈ W := fun j => complexAnalyticDef_128 _ (funext fun y => by
      have := (val_lt_of_mvpoly_poly_lem_10 ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
        have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : CoreArithmeticNs1920 D.n ℂ) =
            (p : ℂ) • (d : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * coeff_deg_sum_mem_lem β : CoreArithmeticNs1920 D.n ℂ) := by
          rw [← mul_smul_comm, ← mul_smul_comm, ← polynomialRingsDef_244, sub_mul, smul_mul_assoc, one_mul]
        simpa [mul_apply, a₀] using congrFun₂ this y j)) (matrix_linear_le_lem_2338 (e.smul (natCast_mem _ d) y j) l))
      simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
    obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
      obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
      have := mul_mem (val_ne_zero_of_prime_coprime_lem (v := v) hp co).2 (intCast_mem _ m)
      rwa [mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * (d * coeff_deg_sum_mem_lem β y j) by simpa [e] using congrFun₂ polynomialRingsDef_244 y j),
        inv_mul_cancel_left₀ (val_ne_zero_of_prime_coprime_lem (v := v) hp co).1] at this
    obtain ⟨s, m, c, e⟩ := s2 _ (tensorLiouvilleDef_118 j) (x0 j j) x1
    choose c' e' using fun j' => ln _ (tensorLiouvilleDef_118 j) _ (tensorLiouvilleDef_118 j') x1 (x0 j j) (x0 j j') (x0 j' j')
    have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    exact ⟨s, m, d, co, b, B, eB, fun y y' => ⟨d * d * matrix_linear_mem_lem_2370 D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
      fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
  rintro β β' s ⟨d, co, h, B, e, b⟩ ⟨d', artin_galois_eq_zero_lem_818, -, B', e', b'⟩
  choose Z z using combinatoricsGraphDef_234 _ p _ B B' s hp p2 matrix_eq_zero_lem_248 (by rintro _ (rfl | rfl); exacts [b, b'])
  have o : matrixMatrixDef_106 (of Z) = ((d * d' : ℕ) : ℚ) • (βᵀ * matrix_linear_mem_lem_2370 D.L ℚ * β') := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
    simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (matrix_linear_eq_lem_6312 e e') x y))
  refine IsNormNormLePred k ?_
  obtain ⟨d0, d1⟩ := val_ne_zero_of_prime_coprime_lem (v := v) hp (co.mul_left artin_galois_eq_zero_lem_818)
  have := (matrix_linear_iff_lem_600 (S := v.V.toSubring) (of Z)).smul d1
  rwa [o, matrix_ne_lem_12, Rat.cast_natCast, inv_smul_smul₀ d0, matrix_eq_lem_2252, matrix_eq_lem_2252, show coeff_deg_sum_mem_lem (matrix_linear_mem_lem_2370 D.L ℚ) = matrix_linear_mem_lem_2370 D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
    show coeff_deg_sum_mem_lem βᵀ = (coeff_deg_sum_mem_lem β)ᵀ from rfl, ← matrix_linear_eq_lem_1504 h, mul_assoc, ← matrix_eq_lem_2252] at this

end PureShimura.MatrixLinearNs228.X
