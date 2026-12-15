import Proofs.WittSubspace.WittSubspaceNs878MvpolyPolyMvpoly

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
namespace MatrixLinearNs2496
open _root_.NumberField Matrix Function

theorem padic_norm_prime_iff_lem (q : Nat.Primes) (x : ℚ) : WittSubspaceNs430.padicNormAbsPrimeDef (some q) x =
    ((padicNorm (q : ℕ) x : ℚ) : ℝ) := rfl

theorem padic_norm_prime_abs_eq_lem (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceNs430.MatrixLinearNs12.WittSubspaceNs188) (w : Option Nat.Primes) (x y : ℚ) :
    WittSubspaceNs430.padicNormAbsPrimeDef w (x * y) = WittSubspaceNs430.padicNormAbsPrimeDef w x * WittSubspaceNs430.padicNormAbsPrimeDef w y := by
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_350.1, ← witt_subspace_eq_of_mvpoly_poly_lem_350.1, ← witt_subspace_eq_of_mvpoly_poly_lem_350.1, map_mul]

theorem prime_abs_lt_lem_8 (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceNs430.MatrixLinearNs12.WittSubspaceNs188) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠
    0) :
    0 < WittSubspaceNs430.padicNormAbsPrimeDef w x := by
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_350.1]
  exact AbsoluteValue.pos _ hx

theorem log_supp_eq_lem_4 (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceNs430.MatrixLinearNs12.WittSubspaceNs188) {x : ℚ} (hx : x ≠ 0) :
    (support fun q : Nat.Primes => Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) x)).Finite :=
  (witt_subspace_eq_of_mvpoly_poly_lem_350.2.2 x hx).1.preimage (Option.some_injective _).injOn

theorem log_prime_supp_eq_lem (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceNs430.MatrixLinearNs12.WittSubspaceNs188) {B : Type} [Finite B] (h : B
    → ℚ)
    (J : Nat.Primes → B) : (support fun q : Nat.Primes => Real.log
        (WittSubspaceNs430.padicNormAbsPrimeDef (some q) (h (J q)))).Finite := by
  have hβ : ∀ β : B, (support
      fun q : Nat.Primes => Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) (h β))).Finite := by
    intro β
    by_cases h0 : h β = 0
    · convert Set.finite_empty
      ext q
      simp [h0, padic_norm_prime_iff_lem]
    · exact log_supp_eq_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 h0
  refine (Set.finite_iUnion hβ).subset fun q hq => Set.mem_iUnion.2 ⟨J q, hq⟩

theorem log_prime_eq_of_sum_lem (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceNs430.MatrixLinearNs12.WittSubspaceNs188) {x : ℚ} (hx : x ≠ 0) :
    ∑ᶠ q : Nat.Primes, Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) x) = -Real.log |(x : ℝ)| := by
  have h := (witt_subspace_eq_of_mvpoly_poly_lem_350.2.2 x hx).2.1
  rw [finsum_option (f :=
      fun w => Real.log (WittSubspaceNs430.padicNormAbsPrimeDef w x)) (log_supp_eq_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 hx)] at h
  have h0 : WittSubspaceNs430.padicNormAbsPrimeDef none x = |(x : ℝ)| := rfl
  rw [h0] at h
  linarith

open Classical in
def IsFinPlaceIdealNormIdealExistsPred6 {B τ : Type} (j : B → ℚ) (u : B → τ → ℚ) (J : Nat.Primes → B) (q : Nat.Primes) : ℝ :=
  Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) (j (J q))) - if ∃ k, WittSubspaceNs430.padicNormAbsPrimeDef (some q) (u (J q) k)
      ≠ 1 then Real.log
      (q : ℕ) else 0

theorem fin_place_log_finite_of_inf_place_lem_2 {B τ : Type} (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = WittSubspaceNs430.padicNormAbsPrimeDef (some (e w)) x)
    (j : B → ℚ) (u : B → τ → ℚ) (I : B) (J : Nat.Primes → B) :
    Arithmetic2.V.infPlaceFinPlaceDef_4 j u (fun _ => I) (fun w => J (e w)) = Real.log |(j I : ℝ)| + ∑ᶠ q,
        IsFinPlaceIdealNormIdealExistsPred6 j u J q := by
  classical
  unfold Arithmetic2.V.infPlaceFinPlaceDef_4 IsFinPlaceIdealNormIdealExistsPred6
  congr 1
  · simp [Rat.infinitePlace_apply]
  · rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    simp only [(he w).1, (he w).2]

open Classical in
def primeSpectrumValDef (M : ℕ) (x : ℚ) : Finset ℕ :=
  (Finset.range (x.num.natAbs * x.den + 1)).filter fun q => q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1

def padicNormPrimeProdDef (M : ℕ) (x : ℚ) : ℕ := ∏ q ∈ primeSpectrumValDef M x, q

theorem padic_norm_prime_ne_lem {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ primeSpectrumValDef M x) :
    q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1 := (Finset.mem_filter.1 h).2

theorem witt_subspace_mem_of_prime_spectrum_val_lem {M : ℕ} {x : ℚ} (hx : x ≠ 0) {q : ℕ} (hq : q.Prime) (hM : ¬ q ∣ M)
    (hn : padicNorm q x ≠ 1) : q ∈ primeSpectrumValDef M x := by
  have := Fact.mk hq
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2
      (Nat.lt_succ_of_le (Nat.le_of_dvd ?_ ?_)), hq, hM, hn⟩
  · exact Nat.mul_pos (Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx)) x.den_pos
  · by_contra hd
    apply hn
    rw [hq.dvd_mul, not_or] at hd
    have h1 : padicNorm q (x.num : ℚ) = 1 :=
        (padicNorm.int_eq_one_iff _).2 (fun h => hd.1 (Int.natCast_dvd.1 h))
    have h2 : padicNorm q (x.den : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).2 hd.2
    rw [← Rat.num_div_den x, padicNorm.div, h1, h2, div_one]

theorem prime_lt_lem_26 (M : ℕ) (x : ℚ) : 0 < padicNormPrimeProdDef M x :=
  Finset.prod_pos fun _ hq => (padic_norm_prime_ne_lem hq).1.pos

theorem schemes_curves_mem_lem_2 {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (h : q ∣ padicNormPrimeProdDef M x) :
    q ∈ primeSpectrumValDef M x := by
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (padic_norm_prime_ne_lem hp).1).1 hqp]

theorem padic_norm_eq_lem {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ primeSpectrumValDef M x) :
    padicNorm q (padicNormPrimeProdDef M x : ℚ) = (q : ℚ)⁻¹ := by
  have hq := (padic_norm_prime_ne_lem h).1
  have := Fact.mk hq
  have hnd : ¬ q ∣ ∏ p ∈ (primeSpectrumValDef M x).erase q, p := by
    intro hd
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hd
    exact Finset.ne_of_mem_erase hp ((Nat.prime_dvd_prime_iff_eq hq
      (padic_norm_prime_ne_lem (Finset.mem_of_mem_erase hp)).1).1 hqp).symm
  rw [padicNormPrimeProdDef, ← Finset.mul_prod_erase _ _ h, Nat.cast_mul, padicNorm.mul,
      padicNorm.padicNorm_p_of_prime,
    (padicNorm.nat_eq_one_iff _).2 hnd, mul_one]

theorem padic_norm_le_of_prime_lem_2 {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (t : ℤ) :
    padicNorm q ((t : ℚ) / padicNormPrimeProdDef M x) ≤ if q ∣ M ∨ padicNorm q x = 1 then 1
        else (q : ℚ) := by
  have := Fact.mk hq
  have ht : padicNorm q (t : ℚ) ≤ 1 := padicNorm.of_int t
  rw [padicNorm.div]
  by_cases hS : q ∈ primeSpectrumValDef M x
  · have h := padic_norm_prime_ne_lem hS
    rw [padic_norm_eq_lem hS, if_neg (by tauto), div_inv_eq_mul]
    calc padicNorm q (t : ℚ) * q ≤ 1 * q := by gcongr
      _ = q := one_mul _
  · have hnd : ¬ q ∣ padicNormPrimeProdDef M x := fun h => hS (schemes_curves_mem_lem_2 hq h)
    rw [(padicNorm.nat_eq_one_iff _).2 hnd, div_one]
    split_ifs
    · exact ht
    · exact ht.trans (by exact_mod_cast hq.one_lt.le)

theorem padic_norm_le_of_prime_lem_4 {q P : ℕ} (hq : q.Prime) (h : q ∣ P) : padicNorm q (P : ℚ) ≤
    (q : ℚ)⁻¹ := by
  have := Fact.mk hq
  have := (padicNorm.dvd_iff_norm_le (p := q) (n := 1) (z := (P : ℤ))).1
      (by simpa using Int.natCast_dvd_natCast.2 h)
  simpa using this

theorem matrix_linear_ne_zero_lem_116 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (h : ∀ I, mvpolyPolyMvpolyDef μ I = 0) :
    ∃ v₀ : Fin s → ℚ, v₀ ≠ 0 ∧ ∀ φ, v₀ ⬝ᵥ μ φ = 0 := by
  classical
  have h_mem_hyp_2074 : Submodule.span ℚ (Set.range μ) ≠ ⊤ := by
    intro htop
    obtain ⟨t, primeSpectrumIdealPrimeDef, h_step_hyp_51894, hli⟩ := exists_linearIndependent ℚ (Set.range μ)
    let b : Module.Basis t ℚ (Fin s → ℚ) :=
        Module.Basis.mk hli (by rw [Subtype.range_coe, h_step_hyp_51894, htop])
    let e : Fin s ≃ t := (Pi.basisFun ℚ (Fin s)).indexEquiv b
    have hmem : ∀ k, ∃ φ, μ φ = ((e k : t) : Fin s → ℚ) := fun k => primeSpectrumIdealPrimeDef (e k).2
    choose I hI using hmem
    have h_lin_indep_hyp_58 : LinearIndependent ℚ (Matrix.of fun a k => μ (I k) a).col := by
      have heq : (Matrix.of fun a k => μ (I k) a).col = fun k => ((e k : t) : Fin s → ℚ) := by
        ext k a
        simp [Matrix.col, hI]
      rw [heq]
      exact hli.comp e e.injective
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 h_lin_indep_hyp_58)
    exact hd.ne_zero (h I)
  obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h_mem_hyp_2074)
  have key : ∀ x, (fun a => g fun j => if a = j then 1 else 0) ⬝ᵥ x = g x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ g x]
    simp [dotProduct, mul_comm]
  refine ⟨fun a => g fun j => if a = j then 1 else 0, fun h0 => hg0
      (LinearMap.ext fun x => ?_), fun φ => ?_⟩
  · rw [← key x, h0, zero_dotProduct, LinearMap.zero_apply]
  · rw [key]
    exact LinearMap.mem_ker.1 (hg (Submodule.subset_span ⟨φ, rfl⟩))


theorem abs_exists_lem_322 {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (μ : Φ → Fin s → ℚ) (M ρ C : ℕ)
    (abs_eq_lem_500 : (Fin s → ℚ) → Fin C) (h : ∀ I, mvpolyPolyMvpolyDef μ I = 0) :
    ∃ v v', v ≠ v' ∧ abs_eq_lem_500 v = abs_eq_lem_500 v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧
      PolynomialRingsStruct156 M f μ (v - v') := by
  obtain ⟨v₀, hv₀, h_step_hyp_48130⟩ := matrix_linear_ne_zero_lem_116 μ h
  obtain ⟨t, t', h_ne_hyp_304, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (C + 1) => abs_eq_lem_500 (((t : ℕ) : ℚ) • v₀)) (by simp)
  refine ⟨((t : ℕ) : ℚ) • v₀, ((t' : ℕ) : ℚ) • v₀, fun heq => h_ne_hyp_304 (Fin.ext ?_), hcol, fun φ => ?_,
    fun φ q _ => ?_⟩
  · exact_mod_cast smul_left_injective ℚ hv₀ heq
  · simp only [smul_dotProduct, h_step_hyp_48130, smul_zero, abs_zero, and_self]
    positivity
  · simp only [sub_dotProduct, smul_dotProduct, h_step_hyp_48130, smul_zero, sub_self, padicNorm.zero]
    split_ifs <;> positivity


def matrixDetDef_86 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun a k => μ (I k) a

theorem det_eq_lem_356 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) :
    (matrixDetDef_86 μ I).det = mvpolyPolyMvpolyDef μ I := rfl

theorem abs_le_lem_2424 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ} (hm : mvpolyPolyMvpolyDef μ I₀ ≠ 0)
    (hmax : ∀ I, |mvpolyPolyMvpolyDef μ I| ≤ |mvpolyPolyMvpolyDef μ I₀|) (φ : Φ) (k : Fin s) :
    |((matrixDetDef_86 μ I₀)⁻¹ *ᵥ μ φ) k| ≤ 1 := by
  have hc : (matrixDetDef_86 μ I₀).updateCol k (μ φ) = matrixDetDef_86 μ (Function.update I₀ k φ) := by
    ext a k'
    by_cases hk : k' = k
    · subst hk
      simp [matrixDetDef_86]
    · simp [matrixDetDef_86, Matrix.updateCol_ne hk, Function.update_of_ne hk]
  have h1 : ((matrixDetDef_86 μ I₀)⁻¹ *ᵥ μ φ) k = mvpolyPolyMvpolyDef μ (Function.update I₀ k φ) / mvpolyPolyMvpolyDef μ I₀ := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
        Pi.smul_apply, smul_eq_mul,
      Matrix.cramer_apply, hc, Ring.inverse_eq_inv, det_eq_lem_356, det_eq_lem_356,
          div_eq_inv_mul]
  rw [h1, abs_div]
  exact (div_le_one (abs_pos.2 hm)).2 (hmax _)

theorem matrix_linear_eq_lem_574 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ}
    (hm : mvpolyPolyMvpolyDef μ I₀ ≠ 0) (k : Fin s) :
    (matrixDetDef_86 μ I₀)⁻¹ *ᵥ μ (I₀ k) = Pi.single k 1 := by
  have h1 : μ (I₀ k) = matrixDetDef_86 μ I₀ *ᵥ Pi.single k 1 := by
    rw [Matrix.mulVec_single_one]
    ext a
    simp [matrixDetDef_86, Matrix.col]
  rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (matrixDetDef_86 μ I₀)
    (by rw [det_eq_lem_356]; exact isUnit_iff_ne_zero.2 hm), Matrix.one_mulVec]

theorem prod_eq_lem_20 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I₀ : Fin s → Φ) (r : Φ → ℚ)
    (J : Fin s → Φ) :
    mvpolyPolyMvpolyDef (fun φ a => r φ * ((matrixDetDef_86 μ I₀)⁻¹ *ᵥ μ φ) a) J =
      (∏ k, r (J k)) * ((mvpolyPolyMvpolyDef μ I₀)⁻¹ * mvpolyPolyMvpolyDef μ J) := by
  have matrix_eq_zero_lem_168 : (Matrix.of fun a k => ((matrixDetDef_86 μ I₀)⁻¹ *ᵥ μ (J k)) a) =
      (matrixDetDef_86 μ I₀)⁻¹ * matrixDetDef_86 μ J := by
    ext a k
    simp [matrixDetDef_86, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h1 := Matrix.det_mul_row (fun k => r (J k))
      (Matrix.of fun a k => ((matrixDetDef_86 μ I₀)⁻¹ *ᵥ μ (J k)) a)
  simp only [Matrix.of_apply] at h1
  rw [mvpolyPolyMvpolyDef, h1, matrix_eq_zero_lem_168, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, det_eq_lem_356,
    det_eq_lem_356]


theorem log_prop_of_prime_prod_lem (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceNs430.MatrixLinearNs12.WittSubspaceNs188) {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (hf : ∀ φ, f φ ≠ 0)
    (μ ν : Φ → Fin s → ℚ) {M D : ℕ} (hM : 0 < M) (hD : 0 < D) (I₀ : Fin s → Φ) (hm : mvpolyPolyMvpolyDef μ I₀ ≠ 0)
    (hν : ∀ J, mvpolyPolyMvpolyDef ν J = (∏ k, ((padicNormPrimeProdDef M (f (J k)) : ℚ) / D)) *
        ((mvpolyPolyMvpolyDef μ I₀)⁻¹ * mvpolyPolyMvpolyDef μ J))
    (J : Nat.Primes → Fin s → Φ) (matrix_eq_zero_lem_168 : ∀ q, mvpolyPolyMvpolyDef ν (J q) ≠ 0) (h_eq_hyp_3220 : ∀ q, mvpolyPolyMvpolyDef μ (J q) ≠ 0)
        (q : Nat.Primes) :
    Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) (mvpolyPolyMvpolyDef ν (J q))) ≤
      IsFinPlaceIdealNormIdealExistsPred6 (mvpolyPolyMvpolyDef μ) (fun I k => f (I k)) J q + -Real.log
          (WittSubspaceNs430.padicNormAbsPrimeDef (some q) ((M : ℚ) * (D : ℚ) ^ s * mvpolyPolyMvpolyDef μ I₀)) := by
  have hq : (q : ℕ).Prime := q.2
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have h_step_hyp_61424 : (M : ℚ) * (D : ℚ) ^ s * mvpolyPolyMvpolyDef μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have h_lt_hyp_200 : 0 < M * ∏ k, padicNormPrimeProdDef M (f (J q k)) :=
    Nat.mul_pos hM (Finset.prod_pos fun k _ => prime_lt_lem_26 _ _)
  have hP0 : ((M * ∏ k, padicNormPrimeProdDef M (f (J q k)) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h_lt_hyp_200.ne'
  have coreArithmeticDef_2274 : mvpolyPolyMvpolyDef ν (J q) * ((M : ℚ) * (D : ℚ) ^ s * mvpolyPolyMvpolyDef μ I₀) =
      ((M * ∏ k, padicNormPrimeProdDef M (f (J q k)) : ℕ) : ℚ) * mvpolyPolyMvpolyDef μ (J q) := by
    rw [hν, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    field_simp
  have habs := congrArg (WittSubspaceNs430.padicNormAbsPrimeDef (some q)) coreArithmeticDef_2274
  rw [padic_norm_prime_abs_eq_lem witt_subspace_eq_of_mvpoly_poly_lem_350 (some q) (mvpolyPolyMvpolyDef ν (J q)), padic_norm_prime_abs_eq_lem witt_subspace_eq_of_mvpoly_poly_lem_350 (some q) _ (mvpolyPolyMvpolyDef μ (J q))] at habs
  have ha := prime_abs_lt_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 (some q) (matrix_eq_zero_lem_168 q)
  have hx := prime_abs_lt_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 (some q) h_step_hyp_61424
  have hb := prime_abs_lt_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 (some q) (h_eq_hyp_3220 q)
  have hp := prime_abs_lt_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 (some q) hP0
  have diff_on_diff_exists_lem_8 := congrArg Real.log habs
  rw [Real.log_mul ha.ne' hx.ne', Real.log_mul hp.ne' hb.ne'] at diff_on_diff_exists_lem_8
  have h_log_le_hyp_12 : Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) ((M * ∏ k, padicNormPrimeProdDef M (f (J q k)) : ℕ) :
      ℚ)) +
      Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) (mvpolyPolyMvpolyDef μ (J q))) ≤ IsFinPlaceIdealNormIdealExistsPred6 (mvpolyPolyMvpolyDef μ)
          (fun I k => f (I k)) J q := by
    unfold IsFinPlaceIdealNormIdealExistsPred6
    split_ifs with hk
    · obtain ⟨k, hk⟩ := hk
      beta_reduce at hk
      have hdvd : (q : ℕ) ∣ M * ∏ k, padicNormPrimeProdDef M (f (J q k)) := by
        by_cases h_dvd_hyp_212 : (q : ℕ) ∣ M
        · exact h_dvd_hyp_212.mul_right _
        · have hmem : (q : ℕ) ∈ primeSpectrumValDef M (f (J q k)) :=
            witt_subspace_mem_of_prime_spectrum_val_lem (hf _) hq h_dvd_hyp_212 (fun h1 => hk (by rw [padic_norm_prime_iff_lem, h1, Rat.cast_one]))
          have h1 : (q : ℕ) ∣ padicNormPrimeProdDef M (f (J q k)) :=
              Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
          exact Dvd.dvd.mul_left
              (h1.trans (Finset.dvd_prod_of_mem (fun k => padicNormPrimeProdDef M (f (J q k)))
            (Finset.mem_univ k))) _
      have h2 := padic_norm_le_of_prime_lem_4 hq hdvd
      have h3 : Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) ((M * ∏ k, padicNormPrimeProdDef M (f (J q k)) : ℕ) :
          ℚ)) ≤
          -Real.log (q : ℕ) := by
        rw [← Real.log_inv]
        refine Real.log_le_log hp ?_
        rw [padic_norm_prime_iff_lem]
        have h4 := (Rat.cast_le (K := ℝ)).2 h2
        rwa [Rat.cast_inv, Rat.cast_natCast] at h4
      linarith
    · have h3 : Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q)
        ((M * ∏ k, padicNormPrimeProdDef M (f (J q k)) : ℕ) : ℚ)) ≤ 0 := by
        refine Real.log_nonpos hp.le ?_
        rw [padic_norm_prime_iff_lem]
        have := Fact.mk hq
        exact ((Rat.cast_le (K := ℝ)).2 (padicNorm.of_nat _)).trans_eq Rat.cast_one
      linarith
  linarith


theorem matrix_linear_prop_of_fin_place_ideal_norm_lem (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceNs430.MatrixLinearNs12.WittSubspaceNs188) (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = WittSubspaceNs430.padicNormAbsPrimeDef (some (e w)) x)
    {s : ℕ} {Φ : Type} [Fintype Φ] (f : Φ → ℚ) (hf : ∀ φ, f φ ≠ 0) (μ ν : Φ → Fin s → ℚ)
        {M D : ℕ} (hM : 0 < M)
    (hD : 0 < D) (I₀ : Fin s → Φ) (hm : mvpolyPolyMvpolyDef μ I₀ ≠ 0)
    (hν : ∀ J, mvpolyPolyMvpolyDef ν J = (∏ k, ((padicNormPrimeProdDef M (f (J k)) : ℚ) / D)) *
        ((mvpolyPolyMvpolyDef μ I₀)⁻¹ * mvpolyPolyMvpolyDef μ J))
    {V : ℝ} (hV : IsWittSubspacePropPred8 f μ V) (J : Nat.Primes → Fin s → Φ) (matrix_eq_zero_lem_168 : ∀ q, mvpolyPolyMvpolyDef ν (J q) ≠ 0) :
    ∑ᶠ q, Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) (mvpolyPolyMvpolyDef ν (J q))) ≤ V + Real.log M + Real.log ((D :
        ℝ) ^ s) := by
  have h_eq_hyp_3220 : ∀ q, mvpolyPolyMvpolyDef μ (J q) ≠ 0 := fun q h0 => matrix_eq_zero_lem_168 q (by rw [hν, h0, mul_zero, mul_zero])
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have h_step_hyp_61424 : (M : ℚ) * (D : ℚ) ^ s * mvpolyPolyMvpolyDef μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have hframe := (fin_place_log_finite_of_inf_place_lem_2 e he (mvpolyPolyMvpolyDef μ) (fun I k => f (I k)) I₀ J).symm.trans_le
    (hV _ _ (fun _ => hm) fun w => h_eq_hyp_3220 (e w))
  have h_supp_eq_hyp_34 : (support fun q => IsFinPlaceIdealNormIdealExistsPred6 (mvpolyPolyMvpolyDef μ) (fun I k => f (I k)) J q).Finite := by
    have hind : ∀ k : Fin s, (support fun q : Nat.Primes =>
        Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) ((fun β : Fin s → Φ => f (β k)) (J q)))).Finite :=
      fun k => log_prime_supp_eq_lem witt_subspace_eq_of_mvpoly_poly_lem_350 (fun β => f (β k)) J
    refine ((log_prime_supp_eq_lem witt_subspace_eq_of_mvpoly_poly_lem_350 (mvpolyPolyMvpolyDef μ) J).union (Set.finite_iUnion hind)).subset ?_
    intro q hq
    rw [mem_support] at hq
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, mem_support, not_or, not_exists, not_not] at hno
    have hk : ¬ ∃ k, WittSubspaceNs430.padicNormAbsPrimeDef (some q) (f (J q k)) ≠ 1 := by
      push_neg
      exact fun k => Real.eq_one_of_pos_of_log_eq_zero (prime_abs_lt_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 _ (hf _)) (hno.2 k)
    exact hq (by simp only [IsFinPlaceIdealNormIdealExistsPred6, if_neg hk, hno.1, sub_zero])
  have h_step_hyp_38460 : (support fun q : Nat.Primes => -Real.log
      (WittSubspaceNs430.padicNormAbsPrimeDef (some q) ((M : ℚ) * (D : ℚ) ^ s * mvpolyPolyMvpolyDef μ I₀))).Finite :=
    (log_supp_eq_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_61424).subset fun q hq => by simpa [mem_support] using hq
  have h_log_le_hyp_386 : Real.log |(((M : ℚ) * (D : ℚ) ^ s * mvpolyPolyMvpolyDef μ I₀ : ℚ) : ℝ)| =
      Real.log M + Real.log ((D : ℝ) ^ s) + Real.log |(mvpolyPolyMvpolyDef μ I₀ : ℝ)| := by
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hD' : (D : ℝ) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD.ne')
    have h1 : |(((M : ℚ) * (D : ℚ) ^ s * mvpolyPolyMvpolyDef μ I₀ : ℚ) : ℝ)| = (M : ℝ) *
        (D : ℝ) ^ s * |(mvpolyPolyMvpolyDef μ I₀ : ℝ)| := by
      push_cast
      rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    rw [h1, Real.log_mul (mul_ne_zero hM' hD') (abs_ne_zero.2 (Rat.cast_ne_zero.2 hm)),
        Real.log_mul hM' hD']
  calc ∑ᶠ q, Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) (mvpolyPolyMvpolyDef ν (J q)))
      ≤ ∑ᶠ q, (IsFinPlaceIdealNormIdealExistsPred6 (mvpolyPolyMvpolyDef μ) (fun I k => f (I k)) J q +
          -Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) ((M : ℚ) * (D : ℚ) ^ s * mvpolyPolyMvpolyDef μ I₀))) := by
        refine finsum_le_finsum ?_ ?_ fun q => log_prop_of_prime_prod_lem witt_subspace_eq_of_mvpoly_poly_lem_350 f hf μ ν hM hD I₀ hm hν J matrix_eq_zero_lem_168 h_eq_hyp_3220 q
        · exact log_prime_supp_eq_lem witt_subspace_eq_of_mvpoly_poly_lem_350 (mvpolyPolyMvpolyDef ν) J
        · exact (h_supp_eq_hyp_34.union h_step_hyp_38460).subset (support_add _ _)
    _ = ∑ᶠ q, IsFinPlaceIdealNormIdealExistsPred6 (mvpolyPolyMvpolyDef μ) (fun I k => f (I k)) J q +
          ∑ᶠ q, -Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) ((M : ℚ) * (D : ℚ) ^ s * mvpolyPolyMvpolyDef μ I₀)) := by
        apply finsum_add_distrib
        · exact h_supp_eq_hyp_34
        · exact h_step_hyp_38460
    _ = ∑ᶠ q, IsFinPlaceIdealNormIdealExistsPred6 (mvpolyPolyMvpolyDef μ) (fun I k => f (I k)) J q +
          Real.log |(((M : ℚ) * (D : ℚ) ^ s * mvpolyPolyMvpolyDef μ I₀ : ℚ) : ℝ)| := by
        rw [finsum_neg_distrib, log_prime_eq_of_sum_lem witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_61424, neg_neg]
    _ ≤ V + Real.log M + Real.log ((D : ℝ) ^ s) := by
        rw [h_log_le_hyp_386]
        linarith

end ExplicitBounds.CountingFieldsBounds.MatrixLinearNs2496

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
open Matrix MatrixLinearNs2496

theorem matrix_linear_eq_zero_lem_872 : MatrixLinearNs2496 := by
  classical
  intro IsDisjointAbsPrimeEventuallyPred witt_subspace_eq_of_mvpoly_poly_lem_350 dual s Φ _ f μ V M ρ C abs_eq_lem_500 hf hM hV hC
  by_cases IsPolyCoeffNatDegLePred6 : ∀ I, mvpolyPolyMvpolyDef μ I = 0
  · exact abs_exists_lem_322 f μ M ρ C abs_eq_lem_500 IsPolyCoeffNatDegLePred6
  push_neg at IsPolyCoeffNatDegLePred6
  obtain ⟨I₁, hI₁⟩ := IsPolyCoeffNatDegLePred6
  have : Nonempty (Fin s → Φ) := ⟨I₁⟩
  obtain ⟨I₀, hI₀⟩ := Finite.exists_max fun I : Fin s → Φ => |mvpolyPolyMvpolyDef μ I|
  have hm : mvpolyPolyMvpolyDef μ I₀ ≠ 0 := fun h0 =>
    hI₁ (abs_eq_zero.1 (le_antisymm (by simpa [h0] using hI₀ I₁) (abs_nonneg _)))
  obtain ⟨e, he⟩ := IsDisjointAbsPrimeEventuallyPred
  set D : ℕ := ∏ φ, padicNormPrimeProdDef M (f φ) with hD
  have h_lt_hyp_780 : 0 < D := Finset.prod_pos fun φ _ => prime_lt_lem_26 _ _
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast h_lt_hyp_780.ne'
  set ν : Φ → Fin s → ℚ := fun φ a => (padicNormPrimeProdDef M (f φ) : ℚ) / D *
      ((matrixDetDef_86 μ I₀)⁻¹ *ᵥ μ φ) a with hν
  have h_step_hyp_20860 : ∀ J, mvpolyPolyMvpolyDef ν J = (∏ k, ((padicNormPrimeProdDef M (f (J k)) : ℚ) / D)) *
      ((mvpolyPolyMvpolyDef μ I₀)⁻¹ * mvpolyPolyMvpolyDef μ J) :=
    fun J => prod_eq_lem_20 μ I₀ (fun φ => (padicNormPrimeProdDef M (f φ) : ℚ) / D) J
  have h_mem_hyp_2074 : ∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν) := by
    intro a
    have hc0 : (padicNormPrimeProdDef M (f (I₀ a)) : ℚ) ≠ 0 :=
        by exact_mod_cast (prime_lt_lem_26 _ _).ne'
    have hdvd : padicNormPrimeProdDef M (f (I₀ a)) ∣ D :=
      Finset.dvd_prod_of_mem (fun φ => padicNormPrimeProdDef M (f φ)) (Finset.mem_univ _)
    have h1 : (Pi.single a 1 : Fin s → ℚ) =
        ((D / padicNormPrimeProdDef M (f (I₀ a)) : ℕ) : ℤ) • ν (I₀ a) := by
      ext b
      simp only [hν, matrix_linear_eq_lem_574 μ hm, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
          Nat.cast_div hdvd hc0]
      rw [← mul_assoc, div_mul_div_comm, mul_comm (D : ℚ) _, div_self
          (mul_ne_zero hc0 hD0), one_mul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I₀ a, rfl⟩)
  obtain ⟨C', cl, hC', polynomial_rings_eq_lem_148⟩ := dual s Φ ν (V + Real.log M + Real.log ((D : ℝ) ^ s)) h_mem_hyp_2074
    fun J matrix_eq_zero_lem_168 => matrix_linear_prop_of_fin_place_ideal_norm_lem witt_subspace_eq_of_mvpoly_poly_lem_350 e he f hf μ ν hM h_lt_hyp_780 I₀ hm h_step_hyp_20860 hV J matrix_eq_zero_lem_168
  obtain ⟨w, hw⟩ : ∃ w : (Fin s → Fin (ρ * D)) → Fin s → ℚ, ∀ y k, w y k = ((y k : ℕ) : ℚ) / D :=
    ⟨_, fun _ _ => rfl⟩
  have h_step_hyp_63228 : ∀ y φ, (w y ᵥ* (matrixDetDef_86 μ I₀)⁻¹) ⬝ᵥ μ φ = w y ⬝ᵥ ((matrixDetDef_86 μ I₀)⁻¹ *ᵥ μ φ) :=
    fun y φ => (Matrix.dotProduct_mulVec _ _ _).symm
  have hcard : Fintype.card (Fin C' × Fin C) < Fintype.card (Fin s → Fin (ρ * D)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have h_le_hyp_5952 : (0 : ℝ) < (D : ℝ) ^ s := pow_pos (by exact_mod_cast h_lt_hyp_780) s
    have hE : Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) = M * Real.exp V *
        (D : ℝ) ^ s := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hMr, Real.exp_log h_le_hyp_5952]
      ring
    have h1 : (C' : ℝ) * C < ((ρ * D : ℕ) : ℝ) ^ s :=
      calc (C' : ℝ) * C ≤ Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) * C := by gcongr
        _ = (C * M * Real.exp V) * (D : ℝ) ^ s := by rw [hE]; ring
        _ < (ρ : ℝ) ^ s * (D : ℝ) ^ s := mul_lt_mul_of_pos_right hC h_le_hyp_5952
        _ = ((ρ * D : ℕ) : ℝ) ^ s := by push_cast; ring
    exact_mod_cast h1
  obtain ⟨y, y', h_step_hyp_19990, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun y => (cl fun a => ((y a : ℕ) : ℤ), abs_eq_lem_500 (w y ᵥ* (matrixDetDef_86 μ I₀)⁻¹))) hcard
  have h_step_hyp_48136 : cl (fun a => ((y a : ℕ) : ℤ)) = cl fun a => ((y' a : ℕ) : ℤ) := congrArg Prod.fst hF
  have h_finrank_eq_hyp_20 : abs_eq_lem_500 (w y ᵥ* (matrixDetDef_86 μ I₀)⁻¹) = abs_eq_lem_500 (w y' ᵥ* (matrixDetDef_86 μ I₀)⁻¹) :=
    congrArg Prod.snd hF
  have ideal_mem_lem_130 : ∀ y k, (w y ᵥ* (matrixDetDef_86 μ I₀)⁻¹) ⬝ᵥ μ (I₀ k) = w y k := by
    intro y k
    rw [h_step_hyp_63228, matrix_linear_eq_lem_574 μ hm, dotProduct_single, mul_one]
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ y φ, |(w y ᵥ* (matrixDetDef_86 μ I₀)⁻¹) ⬝ᵥ μ φ| ≤ s * ρ := by
    intro y φ
    rw [h_step_hyp_63228, dotProduct]
    calc |∑ k, w y k * ((matrixDetDef_86 μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ∑ k, |w y k *
          ((matrixDetDef_86 μ I₀)⁻¹ *ᵥ μ φ) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin s, (ρ : ℚ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          have h1 : |w y k| ≤ ρ := by
            rw [hw, abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast h_lt_hyp_780)]
            exact_mod_cast (y k).isLt.le
          calc |w y k| * |((matrixDetDef_86 μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ρ * 1 :=
                mul_le_mul h1 (abs_le_lem_2424 μ hm hI₀ φ k) (abs_nonneg _) (by positivity)
            _ = ρ := mul_one _
      _ = s * ρ := by simp
  refine ⟨w y ᵥ* (matrixDetDef_86 μ I₀)⁻¹, w y' ᵥ* (matrixDetDef_86 μ I₀)⁻¹,
    fun heq => h_step_hyp_19990 (funext fun k => Fin.ext ?_), h_finrank_eq_hyp_20, fun φ => ⟨supp_coeff_le_of_mvpoly_poly_lem_80 y φ, supp_coeff_le_of_mvpoly_poly_lem_80 y' φ⟩,
        fun φ q hq => ?_⟩
  · have h1 := congrArg (· ⬝ᵥ μ (I₀ k)) heq
    simp only [ideal_mem_lem_130, hw] at h1
    exact_mod_cast (div_left_inj' hD0).1 h1
  · obtain ⟨t, ht⟩ := polynomial_rings_eq_lem_148 _ _ h_step_hyp_48136 φ
    have hc0 : (padicNormPrimeProdDef M (f φ) : ℚ) ≠ 0 := by exact_mod_cast (prime_lt_lem_26 _ _).ne'
    have heq : (w y ᵥ* (matrixDetDef_86 μ I₀)⁻¹ - w y' ᵥ* (matrixDetDef_86 μ I₀)⁻¹) ⬝ᵥ μ φ =
        (t : ℚ) / padicNormPrimeProdDef M (f φ) := by
      rw [eq_div_iff hc0, sub_dotProduct, h_step_hyp_63228, h_step_hyp_63228, ← ht]
      simp only [dotProduct, hν, hw]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast
      ring
    rw [heq, Nat.cast_ite, Nat.cast_one]
    exact padic_norm_le_of_prime_lem_2 hq t

end ExplicitBounds.CountingFieldsBounds
