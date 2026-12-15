import Proofs.WittSubspace.FlatMatrixLinearStruct290
import Proofs.PolynomialRings.PolynomialRingsNs940MvpolyPolyExists

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940 (mvpoly_poly_eq_lem_1514)

namespace ArtinGaloisIdentityNs

section WittSubspaceWeightsNs4
variable {K : Type} [Field K]

theorem mvpoly_poly_tot_deg_le_lem_14 {σ : Type} (j : ℕ) (x : MvPolynomial σ K) :
    ((j : MvPolynomial σ K) * x).totalDegree ≤ x.totalDegree := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) j]
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

theorem mvpoly_poly_sum_exists_lem {σ : Type} (x y : MvPolynomial σ K) (N d : ℕ) (hx : x.totalDegree ≤ d)
    (hy : y.totalDegree ≤ d) : ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ N * d ∧ x ^ N = y ^ N + (x - y) * Q := by
  refine ⟨∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i), ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    refine (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_pow x i).trans (Nat.mul_le_mul_left i hx)
    have h2 := (totalDegree_pow y (N - 1 - i)).trans (Nat.mul_le_mul_left (N - 1 - i) hy)
    have h3 : i * d + (N - 1 - i) * d ≤ N * d := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have := geom_sum₂_mul x y N
    linear_combination (-1 : MvPolynomial σ K) * this

theorem mvpoly_poly_eq_of_matrix_lem_10 {σ : Type} (f : MvPolynomial (Fin 2) K) (u w y : MvPolynomial σ K) (hu : u.totalDegree ≤ 1)
    (hw : w.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1) : ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ f.totalDegree ∧
      aeval ![u, y] f = aeval ![w, y] f + (u - w) * Q := by
  classical
  have key : ∀ (m : Fin 2 →₀ ℕ) (c : K), ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ m 0 + m 1 ∧
      aeval ![u, y] (monomial m c) = aeval ![w, y] (monomial m c) + (u - w) * Q := by
    intro m c
    obtain ⟨Q, hQ, e⟩ := mvpoly_poly_sum_exists_lem u w (m 0) 1 hu hw
    refine ⟨C c * Q * y ^ m 1, ?_, ?_⟩
    · have h1 := (totalDegree_pow y (m 1)).trans (Nat.mul_le_mul_left (m 1) hy)
      have h2 := totalDegree_mul (C c * Q) (y ^ m 1)
      have h3 := totalDegree_mul (C c) Q
      rw [totalDegree_C] at h3
      omega
    · simp only [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, algebraMap_eq]
      rw [e]
      ring
  choose Q hQ e using key
  have IsPolyCoeffNatDegLePred6 : ∀ m ∈ f.support, m 0 + m 1 ≤ f.totalDegree := fun m hm => by
    have := le_totalDegree hm
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  refine ⟨∑ m ∈ f.support, Q m (f.coeff m), (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun m hm => (hQ m _).trans (IsPolyCoeffNatDegLePred6 m hm)), ?_⟩
  have hs : ∀ v : Fin 2 → MvPolynomial σ K, aeval v f = ∑ m ∈ f.support, aeval v (monomial m (f.coeff m)) := by
    intro v
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs, hs, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => e m _

def wittSubspaceDef_454 (j : ℕ) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 1 - C (j : K) * X 0, X 0] h

theorem mvpoly_poly_ne_zero_lem_90 (j : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : wittSubspaceDef_454 j h ≠ 0 := by
  intro e
  apply h0
  have hc : (aeval ![X 1, X 0 + C (j : K) * X 1]).comp (aeval ![X 1 - C (j : K) * X 0, X 0]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp
  have := DFunLike.congr_fun hc h
  rw [AlgHom.comp_apply, AlgHom.id_apply] at this
  unfold wittSubspaceDef_454 at e
  rw [e, map_zero] at this
  exact this.symm

theorem artin_galois_prop_of_mvpoly_poly_lem_274 (j : ℕ) {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (wittSubspaceDef_454 j h).IsHomogeneous δ := by
  have h1 : (X 1 - C (j : K) * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    have hc := (isHomogeneous_C (Fin 2) (j : K)).mul (isHomogeneous_X K (0 : Fin 2))
    rw [zero_add] at hc
    exact (isHomogeneous_X K (1 : Fin 2)).sub hc
  have hg : ∀ i, (![X 1 - C (j : K) * X 0, X 0] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact h1
    · exact isHomogeneous_X K (0 : Fin 2)
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) ![X 1 - C (j : K) * X 0, X 0]
    (fun r => isHomogeneous_C _ r) hg
  rw [one_mul] at this
  unfold wittSubspaceDef_454
  rw [aeval_def]
  exact this

end WittSubspaceWeightsNs4

section Identity
variable {K : Type} [Field K]

theorem tot_deg_le_of_mvpoly_poly_lem_86 {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (hφ : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem mvpoly_poly_tot_deg_le_lem_48 (j δ G N : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hG : G ≤ N) : ∃ A₁ A₂ : MvPolynomial (Fin 6) K, A₁.totalDegree ≤ 2 * N ∧ A₂.totalDegree ≤ 2 * N + δ - G ∧
      X 2 ^ δ * (X 3 * X 2 + X 4 * X 1) ^ N =
        aeval ![X 2 - C (j : K) * X 1, X 1] h * A₁ + X 2 ^ G * A₂ := by
  have key : ∀ r : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous N ∧ q₂.IsHomogeneous (N + δ - G) ∧
      (r ≤ N → X 1 ^ δ * (X 1 ^ r * X 0 ^ (N - r)) = wittSubspaceDef_454 j h * q₁ + X 1 ^ G * q₂) := by
    intro r
    by_cases hr : r ≤ N
    · have hF : (X 1 ^ r * X 0 ^ (N - r) : MvPolynomial (Fin 2) K).IsHomogeneous N := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) r).mul (isHomogeneous_X_pow (R := K) (0 : Fin 2) (N - r))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := mvpoly_poly_eq_lem_1514 (mvpoly_poly_ne_zero_lem_90 j h0) (artin_galois_prop_of_mvpoly_poly_lem_274 j hh) hF hG
      exact ⟨q₁, q₂, h₁, h₂, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hr⟩
  choose q₁ q₂ h₁ h₂ e using key
  set ψ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 6) K := rename ![(1 : Fin 6), 2] with hψ
  have h_coeff_eq_hyp_48 : ψ (wittSubspaceDef_454 j h) = aeval ![X 2 - C (j : K) * X 1, X 1] h := by
    have hc : ψ.comp (aeval ![X 1 - C (j : K) * X 0, X 0]) = aeval ![X 2 - C (j : K) * X 1, X 1] := by
      refine algHom_ext fun i => ?_
      fin_cases i <;> simp [hψ]
    exact DFunLike.congr_fun hc h
  have hwt : ∀ r ≤ N, ((N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r))).totalDegree ≤ N := by
    intro r hr
    refine (mvpoly_poly_tot_deg_le_lem_14 _ _).trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_X_pow, totalDegree_X_pow]
    omega
  refine ⟨∑ r ∈ Finset.range (N + 1), (N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r)) * ψ (q₁ r),
    ∑ r ∈ Finset.range (N + 1), (N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r)) * ψ (q₂ r),
    ?_, ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr => ?_)
    have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have : (ψ (q₁ r)).totalDegree ≤ N := by
      rw [hψ]
      exact (totalDegree_rename_le _ _).trans (tot_deg_le_of_mvpoly_poly_lem_86 (h₁ r))
    exact (totalDegree_mul _ _).trans ((add_le_add (hwt r hr') this).trans (by omega))
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr => ?_)
    have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have : (ψ (q₂ r)).totalDegree ≤ N + δ - G := by
      rw [hψ]
      exact (totalDegree_rename_le _ _).trans (tot_deg_le_of_mvpoly_poly_lem_86 (h₂ r))
    exact (totalDegree_mul _ _).trans ((add_le_add (hwt r hr') this).trans (by omega))
  · rw [← h_coeff_eq_hyp_48, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have coreArithmeticDef_1504 := congrArg ψ (e r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
    simp only [map_mul, map_add, map_pow, hψ, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at coreArithmeticDef_1504
    rw [← hψ] at coreArithmeticDef_1504
    simp only [mul_pow]
    linear_combination ((N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r))) * coreArithmeticDef_1504

theorem mvpoly_poly_tot_deg_le_lem_260 (j δ k G : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ k) : ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (Fin 6) K, Q₁.totalDegree ≤ 2 * G + 3 * k ∧
      Q₂.totalDegree ≤ 2 * G + 3 * k ∧ Q₃.totalDegree ≤ 2 * G + 3 * k ∧ Q₄.totalDegree ≤ 2 * G + 3 * k ∧
      X 2 ^ k * X 5 ^ (G + k) = rename ![(0 : Fin 6), 1] h * Q₁ + X 2 ^ G * Q₂ +
        (X 2 - X 0 - (j : MvPolynomial (Fin 6) K) * X 1) * Q₃ + (X 5 - X 3 * X 2 - X 4 * X 1) * Q₄ := by
  set N := G + k with hN
  have hL : (X 3 * X 2 + X 4 * X 1 : MvPolynomial (Fin 6) K).totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
  have h_le_hyp_13834 : (X 5 : MvPolynomial (Fin 6) K).totalDegree ≤ 2 := by rw [totalDegree_X]; omega
  obtain ⟨MatrixLinearNs556, h_measurable_hyp_90, eA⟩ := mvpoly_poly_sum_exists_lem (X 5) (X 3 * X 2 + X 4 * X 1) N 2 h_le_hyp_13834 hL
  obtain ⟨A₁, A₂, hA₁, hA₂, eB⟩ := mvpoly_poly_tot_deg_le_lem_48 (K := K) j δ G N h0 hh (by omega)
  have hu : (X 2 - C (j : K) * X 1 : MvPolynomial (Fin 6) K).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]) ?_)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  obtain ⟨D, hD, coreArithmeticDef_430⟩ := mvpoly_poly_eq_of_matrix_lem_10 h (X 2 - C (j : K) * X 1) (X 0) (X 1) hu (by rw [totalDegree_X])
    (by rw [totalDegree_X])
  have h_eq_hyp_9790 : (rename ![(0 : Fin 6), 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 6) K) =
      aeval ![X 0, X 1] := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp
  have hj : (C (j : K) : MvPolynomial (Fin 6) K) = (j : MvPolynomial (Fin 6) K) := map_natCast C j
  have mvpolyPolyDef_862 : (X 2 : MvPolynomial (Fin 6) K) ^ k = X 2 ^ (k - δ) * X 2 ^ δ := by
    rw [← pow_add]
    congr 1
    omega
  have h_eq_hyp_6942 : D.totalDegree ≤ δ := hD.trans (tot_deg_le_of_mvpoly_poly_lem_86 hh)
  refine ⟨X 2 ^ (k - δ) * A₁, X 2 ^ (k - δ) * A₂, X 2 ^ (k - δ) * D * A₁, X 2 ^ k * MatrixLinearNs556, ?_, ?_, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_mul (X 2 ^ (k - δ) : MvPolynomial (Fin 6) K) D
    rw [totalDegree_X_pow] at this
    omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · rw [DFunLike.congr_fun h_eq_hyp_9790 h]
    rw [hj] at eB coreArithmeticDef_430
    linear_combination (X 2 ^ k : MvPolynomial (Fin 6) K) * eA + X 2 ^ (k - δ) * eB +
      (X 2 ^ (k - δ) * A₁) * coreArithmeticDef_430 + (X 3 * X 2 + X 4 * X 1) ^ N * mvpolyPolyDef_862

end Identity

section ConvexMeasureNs280
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

theorem artin_galois_mem_of_prime_lem_34 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : ConvexMeasureNs280 p n ι}
    (hQ : Q ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (AlgClosureLoc6 p) ω γ) : Q ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (AlgClosureLoc6 p) ω γ' :=
  (supp_iff_lem_50 (p := p)).2 fun a ha => ((supp_iff_lem_50 (p := p)).1 hQ a ha).trans h

theorem witt_subspace_eq_lem_2702 (hn : 0 < n) {ι : Type} (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (AlgClosureLoc6 p) (X l) = X (σ := ConvexMeasureNs106 (fun _ : ι => n)) ⟨(l, 0), hn⟩ ^ p ^ (n - 1) := by
  rw [IsPolynomialRingsExistsPred102, aeval_X]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos hn]

theorem polynomial_rings_eq_of_prime_lem (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (v : ConvexMeasureNs106 (fun _ : ι => n)) (core_arithmetic_eq_lem_15176 : v.1.2 = 0) :
    deg_ne_lem p ω (Finsupp.single v (p ^ (n - 1))) = ω v.1.1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [deg_ne_lem, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [val_iff_lem_160, nsmul_eq_mul, Nat.cast_pow, core_arithmetic_eq_lem_15176, zero_add, Nat.add_sub_cancel]
  field_simp
  ring

theorem witt_subspace_mem_lem_518 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (AlgClosureLoc6 p) (X l) ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (AlgClosureLoc6 p) ω (ω l) := by
  classical
  let v : ConvexMeasureNs106 (fun _ : ι => n) := ⟨(l, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : ι => n)).support = {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  rw [witt_subspace_eq_lem_2702 hn]
  refine (supp_iff_lem_50 (p := p)).2 fun a ha => ?_
  change a ∈ (X v ^ p ^ (n - 1) : CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : ι => n)).support at ha
  rw [hsupp, Finset.mem_singleton] at ha
  subst ha
  exact (polynomial_rings_eq_of_prime_lem hn ω _ rfl).le

theorem witt_eq_of_mvpoly_poly_lem_12 {ι : Type} (f : MvPolynomial ι ℤ) :
    symbol p n f = eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (AlgClosureLoc6 p)) (map (Int.castRingHom (WittSubspaceNs46 p)) f) := by
  rw [symbol, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

theorem schemes_curves_eq_of_mvpoly_poly_lem_170 {σ S : Type} [CommRing S] {f g : MvPolynomial σ ℤ →+* S} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) h

theorem coeff_eq_of_mvpoly_poly_lem_386 {ι : Type} (f : MvPolynomial ι ℤ) : mvpolyPolySubmoduleDef_26 p n f = (symbol p n f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (AlgClosureLoc6 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  haveI : CharP (ConvexMeasureNs280 p n ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (ConvexMeasureNs280 p n ι) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (AlgClosureLoc6 p)).toRingHom.comp (map (Int.castRingHom _)) =
      (iterateFrobenius (ConvexMeasureNs280 p n ι) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (eval₂Hom (Int.castRingHom _) (threeSiteGhzOrWittVar p (fun _ : ι => n) (AlgClosureLoc6 p)))) := by
    refine schemes_curves_eq_of_mvpoly_poly_lem_170 fun l => ?_
    simp [IsPolynomialRingsExistsPred102, iterateFrobenius_def, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h f
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_eval₂Hom, iterateFrobenius_def,
    WittVector.constantCoeff_apply] at this
  rw [mvpolyPolySubmoduleDef_26, symbol]
  exact this

theorem artin_galois_mem_of_mvpoly_poly_lem_98 (hn : 0 < n) {ι κ : Type} (k : ℕ) (hk : 1 ≤ k) (r : κ → MvPolynomial ι ℤ) (j : κ) :
    mvpolyPolySubmoduleDef_26 p n (r j) ∈ submoduleAbsDef_20 p (AlgClosureLoc6 p) n k (fun i => symbol p n (r i)) := by
  classical
  let v : ConvexMeasureNs106 (fun _ : κ => n) := ⟨(j, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : κ => n)).support = {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := polynomial_rings_eq_of_prime_lem hn 1 v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (supp_iff_lem_72 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact IsPolyCoeffNatDegLePred6.ge
  · refine (supp_iff_lem_50 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [IsPolyCoeffNatDegLePred6]
    exact_mod_cast hk
  · rw [coeff_eq_of_mvpoly_poly_lem_386]
    simp only [AlgHom.toLinearMap_apply, map_pow, ideal_eq_lem_354]
    rfl

theorem witt_subspace_mem_of_mvpoly_poly_lem_32 {ι σ : Type} (g : σ → ConvexMeasureNs280 p n ι) (hg : ∀ i, g i ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (AlgClosureLoc6 p) 1 1)
    (f : MvPolynomial σ (AlgClosureLoc6 p)) {d : ℕ} (hf : f.totalDegree ≤ d) :
    aeval g f ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (AlgClosureLoc6 p) 1 d := by
  classical
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (m : σ →₀ ℕ) (s : Finset σ),
      ∏ i ∈ s, g i ^ m i ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (AlgClosureLoc6 p) 1 (∑ i ∈ s, (m i : ℝ)) := by
    intro m s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      refine (supp_iff_lem_50 (p := p)).2 fun a ha => ?_
      have ha0 : a = 0 := by
        by_contra h'
        exact (mem_support_iff.1 ha) (by simp [coeff_one, Ne.symm h'])
      subst ha0
      simp [deg_ne_lem]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have := abs_mem_lem_232 (hg a) (m a)
      rw [mul_one] at this
      exact witt_subspace_mem_lem_190 this ih
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (artin_galois_mem_of_prime_lem_34 ?_ (mvpoly_poly_tot_deg_le_lem_206 m m.support))
  have := (le_totalDegree hm).trans hf
  have e : (∑ i ∈ m.support, (m i : ℝ)) = ((m.sum fun _ e => e : ℕ) : ℝ) := by
    rw [Finsupp.sum, Nat.cast_sum]
  rw [e]
  exact_mod_cast this

end ConvexMeasureNs280

end ArtinGaloisIdentityNs

open ArtinGaloisIdentityNs in
theorem artin_galois_eq_lem_2940 : ArtinGaloisIdentityNs := by
  intro p _ n k k₁ k' G j δ ι κ x i₀ i₁ ρ u e τ γ Ω W h hn h0 hh hδ hk' h_le_hyp_2296 h_le_hyp_12318 hu he h_step_hyp_61992 hγ hyp
  classical
  obtain ⟨Q₁, Q₂, Q₃, Q₄, hQ₁, hQ₂, h_eq_hyp_7566, h_step_hyp_42660, eq⟩ := mvpoly_poly_tot_deg_le_lem_260 (K := MatrixLinearNs370.AlgClosureLoc6 p) j δ k G h0 hh hδ
  obtain ⟨g, hg⟩ : ∃ g : Fin 6 → ConvexMeasureNs280 p n ι, g = fun i => IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (x i)) :=
    ⟨_, rfl⟩
  have hg1 : ∀ i, g i ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := fun i => by
    rw [hg]
    simpa using witt_subspace_mem_lem_518 (p := p) hn 1 (x i)
  have hX : mvpolyPolySubmoduleDef_26 p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) =
      mvpolyPolySubmoduleDef_26 p n Ω * aeval g (X 2 ^ k * X 5 ^ (G + k) : MvPolynomial (Fin 6) (MatrixLinearNs370.AlgClosureLoc6 p)) := by
    simp [mvpolyPolySubmoduleDef_26, hg, mul_assoc]
  have hH : aeval g (rename ![(0 : Fin 6), 1] h) =
      IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (rename ![x 0, x 1] h) := by
    rw [aeval_rename]
    have hc : (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)).comp (rename ![x 0, x 1]) =
        aeval (g ∘ ![(0 : Fin 6), 1]) := by
      refine algHom_ext fun i => ?_
      fin_cases i <;> simp [hg]
    exact (DFunLike.congr_fun hc h).symm
  have hR₀ : aeval g (X 2 - X 0 - (j : MvPolynomial (Fin 6) (MatrixLinearNs370.AlgClosureLoc6 p)) * X 1) = mvpolyPolySubmoduleDef_26 p n (ρ i₀) := by
    rw [h_le_hyp_2296]
    simp [mvpolyPolySubmoduleDef_26, hg]
  have hR₁ : aeval g (X 5 - X 3 * X 2 - X 4 * X 1 : MvPolynomial (Fin 6) (MatrixLinearNs370.AlgClosureLoc6 p)) = mvpolyPolySubmoduleDef_26 p n (ρ i₁) := by
    rw [h_le_hyp_12318]
    simp [mvpolyPolySubmoduleDef_26, hg]
  have hsplit : mvpolyPolySubmoduleDef_26 p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) =
      mvpolyPolySubmoduleDef_26 p n Ω * IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (rename ![x 0, x 1] h) * aeval g Q₁ +
        g 2 ^ G * (mvpolyPolySubmoduleDef_26 p n Ω * aeval g Q₂) + mvpolyPolySubmoduleDef_26 p n (ρ i₀) * (mvpolyPolySubmoduleDef_26 p n Ω * aeval g Q₃) +
        mvpolyPolySubmoduleDef_26 p n (ρ i₁) * (mvpolyPolySubmoduleDef_26 p n Ω * aeval g Q₄) := by
    rw [hX, eq]
    simp only [map_add, map_mul, map_pow, aeval_X]
    rw [hH, hR₀, hR₁]
    ring
  unfold submoduleMvpolyPolyDef_8 at hyp ⊢
  simp only [← witt_eq_of_mvpoly_poly_lem_12] at hyp ⊢
  set N₀ := submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k' (fun i => symbol p n (ρ i))
  set N₁ := null (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k' (fun i => symbol p n (ρ i)) τ γ
    (fun j _ => IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (u j)) ^ e j) 1
  have schemes_curves_mem_lem_272 : (1 : ℕ) ≤ k' := by omega
  have h_step_hyp_24702 : ∀ Q : MvPolynomial (Fin 6) (MatrixLinearNs370.AlgClosureLoc6 p), Q.totalDegree ≤ 2 * G + 3 * k →
      mvpolyPolySubmoduleDef_26 p n Ω * aeval g Q ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k' := fun Q hQ =>
    artin_galois_mem_of_prime_lem_34 (by push_cast; exact_mod_cast (show k₁ + (2 * G + 3 * k) ≤ k' by omega))
      (witt_subspace_mem_lem_190 h_step_hyp_61992.1 (witt_subspace_mem_of_mvpoly_poly_lem_32 g hg1 Q hQ))
  have core_arithmetic_exists_lem_630 : ∀ P, P ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k' →
      P ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ (γ 1) →
      P ∈ (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {g 2 ^ G} ⊔ N₀ ⊔ N₁) * IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k' →
      P ∈ null (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k' (fun i => symbol p n (ρ i)) τ γ
        (fun j _ => IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (u j)) ^ e j) 2 := by
    intro P h1 h2 h3
    have hU : IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (u 1)) ^ e 1 = g 2 ^ G := by rw [hu, he, hg]
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
      (Submodule.mem_iInf _).2 fun _ => ?_⟩)
    simpa only [hU] using h3
  refine core_arithmetic_exists_lem_630 _ ?_ ?_ ?_
  · rw [hX]
    have := witt_subspace_mem_of_mvpoly_poly_lem_32 g hg1 (X 2 ^ k * X 5 ^ (G + k) : MvPolynomial (Fin 6) (MatrixLinearNs370.AlgClosureLoc6 p))
      (d := k + (G + k)) ((totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]))
    exact artin_galois_mem_of_prime_lem_34 (by push_cast; exact_mod_cast (show k₁ + (k + (G + k)) ≤ k' by omega)) (witt_subspace_mem_lem_190 h_step_hyp_61992.1 this)
  · have ha := abs_mem_lem_232 (witt_subspace_mem_lem_518 (p := p) hn τ (x 2)) k
    have hM := abs_mem_lem_232 (witt_subspace_mem_lem_518 (p := p) hn τ (x 5)) (G + k)
    have := witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 h_step_hyp_61992.2 ha) hM
    simp only [mvpolyPolySubmoduleDef_26, map_mul, map_pow, map_X] at this ⊢
    refine artin_galois_mem_of_prime_lem_34 ?_ this
    push_cast
    linarith
  · rw [hsplit]
    have h_eq_hyp_2056 : N₀ ≤ Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {g 2 ^ G} ⊔ N₀ ⊔ N₁ := le_sup_right.trans le_sup_left
    have hS₁ : N₁ ≤ Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {g 2 ^ G} ⊔ N₀ ⊔ N₁ := le_sup_right
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · have hmul : IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k₁ *
          IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((2 * G + 3 * k : ℕ) : ℝ) ≤
          IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k' :=
        Submodule.mul_le.2 fun a ha b hb =>
          artin_galois_mem_of_prime_lem_34 (by push_cast; exact_mod_cast (show k₁ + (2 * G + 3 * k) ≤ k' by omega)) (witt_subspace_mem_lem_190 ha hb)
      have := Submodule.mul_mem_mul hyp (witt_subspace_mem_of_mvpoly_poly_lem_32 g hg1 Q₁ hQ₁)
      rw [mul_assoc] at this
      exact (Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul (sup_le h_eq_hyp_2056 hS₁ ha) (hmul hb)) this
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self _))) (h_step_hyp_24702 Q₂ hQ₂)
    · exact Submodule.mul_mem_mul (h_eq_hyp_2056 (artin_galois_mem_of_mvpoly_poly_lem_98 hn k' schemes_curves_mem_lem_272 ρ i₀)) (h_step_hyp_24702 Q₃ h_eq_hyp_7566)
    · exact Submodule.mul_mem_mul (h_eq_hyp_2056 (artin_galois_mem_of_mvpoly_poly_lem_98 hn k' schemes_curves_mem_lem_272 ρ i₁)) (h_step_hyp_24702 Q₄ h_step_hyp_42660)

end Arithmetic2.Flat
