import Proofs.MatrixLinear.WittSubspaceDegreeNs4WittSubspace606
import Proofs.WittSubspace.WittSubspaceDegreeNs4DegreeAbsSumProd
import Proofs.PolynomialRings.ExplicitBoundsWittSubspaceMem

noncomputable section

namespace ExplicitBounds.WittSubspaceDegreeNs4

open MvPolynomial WittJetPolynomials

def wittSubspaceDef_10 {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → WittSubspaceNs940.mvpolyPolyDef_128 R s
    m) (M' : R)
    (N : ℕ) (Q : WittSubspaceNs940.mvpolyPolyDef_128 R s m) : WittSubspaceNs940.mvpolyPolyDef_128 R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem polynomial_rings_exists_lem_320 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : WittSubspaceNs940.FinrankSubmoduleMonoStruct K R s H) {M M' : R} {g : ℕ} (h_le_hyp_6800 : M * M' = 1) (hM : M ∈ Φ.space
        g)
    (hM' : M' ∈ Φ.space g) (N d B : ℕ) (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) :
    ∃ U ∈ Φ.space (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨M' ^ k, Φ.mono (by gcongr; omega) (abs_sum_prod_mem_lem_28 Φ hM' k), by rw [pow_add, mul_comm]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨M ^ k, Φ.mono (by gcongr; omega) (abs_sum_prod_mem_lem_28 Φ hM k), ?_⟩
    rw [pow_add, mul_left_comm, ← mul_pow, h_le_hyp_6800, one_pow, mul_one]

private theorem mvpoly_poly_eq_lem_52 {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, smul_eq_mul, ← map_pow,
    ← map_prod, ← pow_mul, Finset.prod_pow_eq_pow_sum, Nat.mul_comm]

private theorem supp_sum_mem_lem_52 {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem sum_eq_lem_2120 (p : ℕ) {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (WittSubspaceNs940.IsWittPrimeMonoLePred p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [WittSubspaceNs940.IsWittPrimeMonoLePred, mul_ite]

private theorem supp_sum_mem_lem_10 (p : ℕ) {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) *
        ((α * ((v.2 : ℕ) + 1) - wittSubspaceDef_606 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b : ℤ) -
        ∑ i, (wittSubspaceDef_606 g i₀ i : ℤ) * (Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b : ℤ) := by
  simp only [supp_sum_mem_lem_52, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∑ i, (wittSubspaceDef_606 g i₀ i : ℤ) * ((b v : ℤ) * (WittSubspaceNs940.IsWittPrimeMonoLePred p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (wittSubspaceDef_606 g i₀ i : ℤ) * (WittSubspaceNs940.IsWittPrimeMonoLePred p i v : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, sum_eq_lem_2120 p (fun i => (wittSubspaceDef_606 g i₀ i : ℤ)) v]
  simp only [WittSubspaceNs940.wittSubspaceDef_150]
  push_cast
  ring

private theorem polynomial_rings_prop_of_supp_coeff_lem {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : WittSubspaceNs940.FinrankSubmoduleMonoStruct K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        WittSubspaceNs940.mvpolyPolyDef_128 R s m) (Q : WittSubspaceNs940.mvpolyPolyDef_128 R s m)
    (h_le_hyp_6800 : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, IsWittSubspacePropPred2 p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (h_coeff_eq_hyp_48 : ∀ b ∈ Q.support, IsAbsLePred2 p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) (α : ℕ)
    (hα : α ≥ 8 * g) :
    IsWittSubspacePropPred2 p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (wittSubspaceDef_606 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m))
      (wittSubspaceDef_10 i₀ η M' (l * p ^ m) Q) := by
  set Ψ := prime_eq_lem_132 p K Φ m g α i₀
  let φ : Fin s × Fin m → WittSubspaceNs940.mvpolyPolyDef_128 R s m := fun v => if v.1 = i₀ then η v.2 else X v
  let sumDef_256 : Fin s × Fin m → ℤ := fun v =>
    (α * ((v.2 : ℕ) + 1) - wittSubspaceDef_606 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
  have h_step_hyp_20834 : ∀ v, C (M' ^ WittSubspaceNs940.IsWittPrimeMonoLePred p i₀ v) * φ v ∈ Ψ.F (sumDef_256 v) := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v.1 = i₀
    · have h := (matrix_linear_iff_lem_134 Φ m g α i₀ _ _).mpr (hη α hα v.2)
      simp only [φ, sumDef_256, WittSubspaceNs940.IsWittPrimeMonoLePred, wittSubspaceDef_606, core_arithmetic_eq_lem_15176]
      exact_mod_cast h
    · simpa [φ, sumDef_256, WittSubspaceNs940.IsWittPrimeMonoLePred, core_arithmetic_eq_lem_15176] using matrix_linear_mem_lem_2788 Φ m g α i₀ v
  rw [← matrix_linear_iff_lem_134 Φ m, wittSubspaceDef_10, Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨h_step_hyp_44340, hwt, -⟩ := h_coeff_eq_hyp_48 b hb
  obtain ⟨U, hU, h_eq_hyp_3798⟩ := polynomial_rings_exists_lem_320 Φ h_le_hyp_6800 hM hM' (l * p ^ m)
    (Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i₀) b) (c * p ^ m)
        (by zify; linarith [(abs_le.mp (h_step_hyp_44340 i₀)).1])
    (by zify; linarith [(abs_le.mp (h_step_hyp_44340 i₀)).2])
  have heq : C (M' ^ (l * p ^ m)) * aeval φ (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U * b.prod
          fun v e => (C (M' ^ WittSubspaceNs940.IsWittPrimeMonoLePred p i₀ v) * φ v) ^ e := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul,
      ← mvpoly_poly_eq_lem_52 (τ := Fin s × Fin m) (WittSubspaceNs940.IsWittPrimeMonoLePred p i₀) M' b, h_eq_hyp_3798, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) * sumDef_256 v ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (wittSubspaceDef_606 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [supp_sum_mem_lem_10 p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b : ℤ) ≤ α * w₀ := by gcongr
    have h2 : ∑ i, (wittSubspaceDef_606 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (wittSubspaceDef_606 g i₀ i : ℤ) * (Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h_step_hyp_44340 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact mono_eq_lem_28 Φ m g α i₀ hle <| Ψ.mul (Ψ.mul
    (matrix_linear_mem_lem_1412 Φ m g α i₀ D _ (hD b)) (matrix_linear_mem_lem_1412 Φ m g α i₀ _ U hU))
    (sum_prod_mem_lem_32 Ψ b.support _ _ fun v _ => witt_subspace_mem_lem_530 Ψ (h_step_hyp_20834 v) (b v))

theorem polynomial_rings_prop_of_supp_lem_8 {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : WittSubspaceNs940.FinrankSubmoduleMonoStruct K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        WittSubspaceNs940.mvpolyPolyDef_128 R s m) (Q : WittSubspaceNs940.mvpolyPolyDef_128 R s m)
    (h_le_hyp_6800 : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, IsWittSubspacePropPred2 p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (h_coeff_eq_hyp_48 : ∀ b ∈ Q.support, IsAbsLePred2 p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    PolynomialRingsNs1934 (WittSubspaceNs940.wittSubspaceDef_150 p) w₀ (wittSubspaceDef_10 i₀ η M' (l * p ^ m) Q) ∧
      ∀ y ≥ c, ∀ b, IsAbsLePred2 p l y w₀ b →
        (wittSubspaceDef_10 i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.space (D + 25 * g * s * y * p ^ m) := by
  have key := polynomial_rings_prop_of_supp_coeff_lem Φ i₀ η Q h_le_hyp_6800 hM hM' hη h_coeff_eq_hyp_48 hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    set Z : ℤ := (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (wittSubspaceDef_606 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (wittSubspaceDef_606 g i₀ i : ℤ) * (Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b : ℤ)
    refine (MvPolynomial.mem_support_iff.mp hb) ((key (8 * g + Z.toNat + 1) (by omega) b).1 ?_)
    have IsConvexMeasureExistsPred82 : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b : ℤ) := by omega
    have mvpoly_poly_tot_deg_le_lem_206 : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b : ℤ) :=
            by gcongr
    simp only [sumDef_544]
    push_cast at mvpoly_poly_tot_deg_le_lem_206 ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨h_step_hyp_44340, -, core_arithmetic_exists_lem_718⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have h_mem_hyp_4048 : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (wittSubspaceDef_606 g i₀ i : ℤ) * (Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b : ℤ) ≤
        ∑ i, (wittSubspaceDef_606 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) =
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr : (wittSubspaceDef_606 g i₀ i : ℤ) ≤ 8 * g := by
        unfold wittSubspaceDef_606; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (h_step_hyp_44340 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b : ℤ)
          -
        ((l : ℤ) - c) * (p : ℤ) ^ m ≤ (y + c) * (p : ℤ) ^ m by linarith)
        (show (0 : ℤ) ≤ wittSubspaceDef_606 g i₀ i by positivity)
      have h2 := mul_le_mul_of_nonneg_right hr
        (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b + y * (p : ℤ) ^ m :=
        by exact_mod_cast core_arithmetic_exists_lem_718
    have e1 := mul_le_mul_of_nonneg_left
      (show (w₀ : ℤ) - Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) := by gcongr
    have matrix_linear_eq_lem_9940 : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤
        s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by gcongr
    have matrix_linear_eq_lem_662 : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [sumDef_544]
    push_cast at hsum ⊢
    linarith

end ExplicitBounds.WittSubspaceDegreeNs4
