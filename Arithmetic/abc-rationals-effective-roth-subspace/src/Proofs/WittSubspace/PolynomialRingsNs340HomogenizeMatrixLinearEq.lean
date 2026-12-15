import Proofs.MatrixLinear.PolynomialRingsNs340MatrixLinear1180
import Proofs.WittSubspace.PolynomialRingsNs340WittSubspaceEq
import Proofs.ArtinGalois.PolynomialRingsNs340WittSubspaceMem
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMem
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
import Proofs.WittSubspace.PolynomialRingsNs1992TensorLiouvilleEq

open scoped BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

private theorem matrix_linear_eq_lem_7436 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem witt_subspace_eq_lem_1276 {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem witt_subspace_eq_lem_2628 {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (PolynomialRingsNs1992.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k =>
    rw [PolynomialRingsNs1992.inj_eq_lem_112, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul,
      smul_eq_mul]
    ring

private theorem witt_subspace_le_lem_256 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

section IsPolynomialRingsExistsPred102
variable (p : ℕ) (hn : 0 < n)

private abbrev wittSubspaceDef_924 : (PolynomialRingsStruct210 ι φ s →₀ ℕ) →+ CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n) :=
  PolynomialRingsNs1992.up (PolynomialRingsNs1992.IsWittSubspaceLePred2 (dep := fun _ : PolynomialRingsStruct210 ι φ s => n) fun _ => hn)
    fun _ => p ^ (n - 1)

private theorem witt_subspace_eq_lem_2702 (K : Type) [Field K] (l : PolynomialRingsStruct210 ι φ s) :
    IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct210 ι φ s => n) K (X l) =
      X (PolynomialRingsNs1992.IsWittSubspaceLePred2 (dep := fun _ : PolynomialRingsStruct210 ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [IsPolynomialRingsExistsPred102, aeval_X]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hn, ↓reduceDIte]
  rfl

private theorem sum_mem_lem_1718 (K : Type) [Field K] {α : Type} (S : Finset α)
    (m : α → PolynomialRingsStruct210 ι φ s →₀ ℕ) (c : α → ℤ) :
    IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct210 ι φ s => n) K
            (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (wittSubspaceDef_924 p hn (m a)) (Int.castRingHom K (c a)) := by
  simp only [map_sum, map_monomial]
  exact Finset.sum_congr rfl fun a _ => PolynomialRingsNs1992.polynomial_rings_eq_of_mvpoly_poly_lem_166 (witt_subspace_eq_lem_2702 p hn K) _ _

private theorem supp_coeff_mem_of_mvpoly_poly_lem_116 (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → PolynomialRingsStruct210 ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  simp only [map_sum, rename_monomial]

private theorem witt_subspace_prop_lem_394 (τ : ι → ℝ) (a : ι →₀ ℕ) :
    matrixDef_272 p n k τ (wittSubspaceDef_924 (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (mvpolyPolyDef_696 n k τ) a := by
  rw [matrixDef_272, witt_subspace_eq_lem_2628, matrix_linear_eq_lem_7436, ← witt_subspace_eq_lem_1276]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [PolynomialRingsNs1992.IsWittSubspaceLePred2, pow_zero, mul_one]
  rfl

end IsPolynomialRingsExistsPred102

section homogenize
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (hn : 0 < n) (τ : ι → ℝ)

omit [Fact p.Prime] in
private theorem matrix_linear_eq_lem_10894 (N : ℕ) (m : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n)) (c : K) :
    wittSubspaceDef_804 p K n k hn τ N (monomial m c) =
      monomial (m + Finsupp.single (wittSubspaceDef_796 n hn) (N - matrixDef_272 p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [wittSubspaceDef_804, hc]
  · simp [wittSubspaceDef_804, support_monomial, hc]

private theorem sum_mem_lem_634 (N : ℕ) {α : Type} (S : Finset α)
    (F : α → CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) :
    wittSubspaceDef_804 p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, wittSubspaceDef_804 p K n k hn τ N (F a) :=
  map_sum (AddMonoidHom.mk' _ (matrix_linear_eq_lem_7372 (hn := hn) (τ := τ) N)) F S

private theorem witt_subspace_eq_lem_2550 {B : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)} {E : ℕ}
    (hB : B ∈ IsSubmoduleAbsLePred p _ K (IsSuppLePred2 n k τ) E) (m : ℕ) :
    wittSubspaceDef_804 p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) =
      wittSubspaceDef_804 p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, matrix_linear_prop_lem_2012, pow_zero]
  | succ m ih =>
    have val_fld_3706 := (matrix_linear_iff_lem_870 _ _).1
      (by simpa only [← Nat.cast_mul] using abs_mem_lem_232 hB m)
    rw [pow_succ, pow_succ, ← ih, ← matrix_linear_eq_lem_378 val_fld_3706 ((matrix_linear_iff_lem_870 _ _).1 hB)]
    congr 1
    ring

variable (p)

private theorem witt_subspace_eq_of_mvpoly_poly_lem_470 (U : MvPolynomial ι ℤ) :
    wittSubspaceDef_804 p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (p ^ (n - 1) * mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) U)
        (IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p)
          (map (Int.castRingHom _) (rename (Sum.inl : ι → PolynomialRingsStruct210 ι φ s) U))) =
      IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) (mvpolyPolyDef_10 (s := s) (φ := φ)
        (mvpolyPolyDef_696 n k τ) (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) U) U)) := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_116, mvpolyPolyDef_10, sum_mem_lem_1718 p hn, sum_mem_lem_1718 p hn, sum_mem_lem_634]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [matrix_linear_eq_lem_10894, witt_subspace_prop_lem_394, map_add, PolynomialRingsNs1992.inj_eq_lem_112,
    ← mul_tsub]
  rfl

include hn in
private theorem witt_subspace_mem_of_mvpoly_poly_lem_144 (U : MvPolynomial ι ℤ) :
    IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → PolynomialRingsStruct210 ι φ s) U)) ∈
      mvpolyPolyDef_922 p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (p ^ (n - 1) * mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) U) := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_116, sum_mem_lem_1718 p hn]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change matrixDef_272 p n k τ _ ≤ _
  rw [witt_subspace_prop_lem_394]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)

include hn in
private theorem witt_subspace_mem_of_mvpoly_poly_lem_60 {d : ℕ} (V : MvPolynomial (PolynomialRingsStruct210 ι φ s) ℤ)
    (hV : V.totalDegree ≤ d) :
    IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) V) ∈
      IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct210 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 d := by
  have h := sum_mem_lem_1718 p hn (MatrixLinearNs370.AlgClosureLoc6 p) V.support id V.coeff
  simp only [id, ← V.as_sum] at h
  rw [h]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change deg_ne_lem p 1 _ ≤ (d : ℝ)
  rw [PolynomialRingsNs1992.witt_subspace_eq_lem_1712 (fun _ => hn)]
  have h1 : Finsupp.weight (fun _ => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hV
  exact_mod_cast h1

end homogenize

private theorem witt_subspace_le_lem_1170 {c G U : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc : c = (n + 1) * k ^ 2) (hU : U ≤ c * k) :
    G * U + c * k + n * k ≤ wittSubspaceDef_180 n k ∧ G * k + 2 * G + n * k ≤ wittSubspaceDef_180 n k := by
  have hE : wittSubspaceDef_180 n k = 12 * (c * k ^ 3) := by rw [wittSubspaceDef_180, polynomialRingsDef_386, hc]; ring
  have core_arithmetic_eq_lem_1694 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have prop_fld_1940 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have norm_le_lem_26 : k ^ 2 ≤ c := hc ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have e1 : G * U ≤ c * k ^ 3 :=
    calc G * U ≤ k * (c * k) := Nat.mul_le_mul hG hU
      _ = c * k ^ 2 := by ring
      _ ≤ c * k ^ 3 := Nat.mul_le_mul_left _ prop_fld_1940
  have e2 : c * k ≤ c * k ^ 3 := Nat.mul_le_mul_left _ (core_arithmetic_eq_lem_1694.trans prop_fld_1940)
  have matrix_linear_eq_lem_9940 : k ^ 2 ≤ c * k ^ 3 := norm_le_lem_26.trans (Nat.le_mul_of_pos_right _ (pow_pos hk 3))
  have matrix_linear_eq_lem_662 : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have matrix_linear_eq_lem_8308 : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem witt_subspace_prop_of_mvpoly_poly_lem_164 (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} (p : ℕ) [Fact p.Prime]
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) {j : ℕ} (hj : j < s) (f : φ)
    (hu : (u j f).totalDegree ≤ k) (hg : g j f ≤ k) {A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n}
    (hA : A ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k) :
    mvpolyPolyDef_1212 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (mvpolyPolyDef_1252 p n u g j f * A) ∈
        IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (IsSuppLePred2 n k τ) (wittSubspaceDef_180 n k) ∧
      wittSubspaceDef_532 p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (wittSubspaceDef_180 n k)
          (mvpolyPolyDef_1212 (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (mvpolyPolyDef_1252 p n u g j f * A)) ∈
        (Submodule.span _ {wittSubspaceDef_396 (s := s) p n g j f} ⊔
            Arithmetic2.submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_1110 k) (mvpolyPolyDef_568 (s := s) p n k τ ρ
                u)) *
          IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (2 * (wittSubspaceDef_180 n k : ℝ)) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c, hc⟩ : ∃ c, c = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have hw : ∀ l, mvpolyPolyDef_696 n k τ l ≤ c := fun l => by
    rw [mvpolyPolyDef_696, Nat.ceil_le, hc, polynomialRingsDef_386]
    push_cast
    nlinarith [(hτ l).2, (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2)]
  set w := mvpolyPolyDef_696 n k τ
  set U := mvpolyPolySuppDef_94 w (u j f)
  set G := g j f
  have hU : U ≤ c * k := Finset.sup_le fun a ha => by
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hu
    calc Finsupp.weight w a ≤ Finsupp.weight (fun _ => c * 1) a :=
          witt_subspace_le_lem_256 (fun l => by rw [mul_one]; exact hw l) a
      _ = c * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := witt_subspace_eq_lem_1276 c _ a
      _ ≤ c * k := Nat.mul_le_mul_left _ h1
  obtain ⟨h_le_hyp_5756, h_card_le_hyp_78⟩ := witt_subspace_le_lem_1170 hk hnk hg hc hU
  have hGU : G * U ≤ wittSubspaceDef_180 n k := by omega
  have h_eq_hyp_822 : A ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (w l : ℝ)) ((c : ℝ) * k) := by
    refine PolynomialRingsNs940.matrix_linear_mem_lem_974 (ω' := fun _ => (c : ℝ)) (fun l => by exact_mod_cast hw l)
      le_rfl (supp_iff_lem_50.2 fun a ha => ?_)
    rw [PolynomialRingsNs940.matrix_linear_le_lem_2118]
    exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, h_step_hyp_3266⟩ := witt_subspace_prop_lem_418 (s := s) (φ := φ) k τ hn hA h_eq_hyp_822
  set Φ := mvpolyPolyDef_1212 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ A
  set B := IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p)
    (map (Int.castRingHom _) (rename (Sum.inl : ι → PolynomialRingsStruct210 ι φ s) (u j f)))
  have hφ : mvpolyPolyDef_1212 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (mvpolyPolyDef_1252 p n u g j f * A) =
      B ^ G * Φ := by
    simp only [mvpolyPolyDef_1252, map_mul, map_pow, witt_subspace_prop_of_mvpoly_poly_lem_24, B, Φ, G]
  have h_mem_hyp_2510 := witt_subspace_mem_of_mvpoly_poly_lem_144 (s := s) (φ := φ) (k := k) p hn τ (u j f)
  have hB := (matrix_linear_iff_lem_870 _ _).2 h_mem_hyp_2510
  have h_le_hyp_7374 : (G : ℝ) * U + c * k + n * k ≤ wittSubspaceDef_180 n k := by exact_mod_cast h_le_hyp_5756
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := k.cast_nonneg
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 hB G) hφA)
    linarith
  have hΦ : Φ ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (IsSuppLePred2 n k τ)
      ((wittSubspaceDef_180 n k - G * U : ℕ) : ℝ) := by
    refine PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) ?_ hφA
    rw [Nat.cast_sub hGU]
    push_cast
    linarith
  have h_le_hyp_7698 : B ^ G ∈ mvpolyPolyDef_922 p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (p ^ (n - 1) * (G * U)) :=
    (matrix_linear_iff_lem_870 _ _).1 (by simpa only [← Nat.cast_mul] using abs_mem_lem_232 hB G)
  have hsplit := matrix_linear_eq_lem_378 (hn := hn) h_le_hyp_7698 ((matrix_linear_iff_lem_870 _ _).1 hΦ)
  rw [← mul_add, Nat.add_sub_cancel' hGU] at hsplit
  rw [hφ, wittSubspaceDef_532, hsplit, witt_subspace_eq_lem_2550 hn τ hB, witt_subspace_eq_of_mvpoly_poly_lem_470 p hn τ]
  have log_height_le_lem_26 : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  have hH := matrix_linear_mem_lem_1896 (k := k) (hn := hn) (τ := τ)
    (N := p ^ (n - 1) * (wittSubspaceDef_180 n k - G * U)) h_step_hyp_3266
  rw [log_height_le_lem_26] at hH
  have hY := matrix_linear_mem_lem_1896 (k := k) (hn := hn) (τ := τ) (N := p ^ (n - 1) * U)
    (witt_subspace_mem_of_mvpoly_poly_lem_60 p hn (rename (Sum.inl : ι → PolynomialRingsStruct210 ι φ s) (u j f))
      ((totalDegree_rename_le _ _).trans hu))
  rw [log_height_le_lem_26, witt_subspace_eq_of_mvpoly_poly_lem_470 p hn τ] at hY
  have hX : ∀ l : PolynomialRingsStruct210 ι φ s, IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct210 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X l) ∈
      IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct210 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := fun l => by
    simpa using witt_subspace_mem_of_mvpoly_poly_lem_60 p hn (X l) (totalDegree_X l).le
  have hrel := artin_galois_prop_of_mvpoly_poly_lem_430 (s := s) (k := k) hn hk τ ρ u p
    (Sum.inr ((⟨j, hj⟩, f), 0))
  rw [artin_galois_prop_of_mvpoly_poly_lem_346 hn τ ρ u p] at hrel
  have h_step_hyp_45502 : mvpolyPolyAbsDef_20 n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      mvpolyPolyDef_10 (s := s) (φ := φ) w U (u j f) -
        X (mvpolyPolyDef_1218 ⟨j, hj⟩ f 0) * X (mvpolyPolyDef_1218 ⟨j, hj⟩ f 1) := rfl
  rw [h_step_hyp_45502] at hrel
  simp only [map_sub, map_mul, map_X] at hrel
  have h_step_hyp_14294 : wittSubspaceDef_396 (s := s) p n g j f =
      IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (mvpolyPolyDef_1218 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ G := by
    simp only [wittSubspaceDef_396, IsMvpolyPolyLtPred26, hj, ↓reduceDIte, map_X, G]
  rw [h_step_hyp_14294]
  generalize IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _)
    (mvpolyPolyDef_10 (s := s) (φ := φ) w U (u j f))) = Y at hY hrel ⊢
  generalize wittSubspaceDef_804 p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (p ^ (n - 1) * (wittSubspaceDef_180 n k - G * U))
    Φ = H at hH ⊢
  have core_arithmetic_eq_lem_15176 := hX (mvpolyPolyDef_1218 ⟨j, hj⟩ f 0)
  have he := hX (mvpolyPolyDef_1218 ⟨j, hj⟩ f 1)
  generalize IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (mvpolyPolyDef_1218 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = v
    at core_arithmetic_eq_lem_15176 hrel ⊢
  generalize IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (mvpolyPolyDef_1218 (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = e
    at he hrel ⊢
  set D : ℝ := k + U + 2
  have h_eq_hyp_2202 : Y ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 D := PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl)
    (by simp only [D]; linarith) hY
  have h_mem_hyp_2124 : v * e ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 D := PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl)
    (by simp only [D]; linarith [(U.cast_nonneg : (0 : ℝ) ≤ U)])
    (witt_subspace_mem_lem_190 core_arithmetic_eq_lem_15176 he)
  have hQ : ∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i) ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (G * D) := by
    refine Submodule.sum_mem _ fun i hi => PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) ?_
      (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_eq_hyp_2202 i) (abs_mem_lem_232 h_mem_hyp_2124 _))
    have hi' : i + (G - 1 - i) ≤ G := by have := Finset.mem_range.1 hi; omega
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (by positivity)
  have heq : Y ^ G * H = v ^ G * (e ^ G * H) +
      (Y - v * e) * ((∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i)) * H) := by
    linear_combination (-H) * geom_sum₂_mul Y (v * e) G
  have hcs : ((wittSubspaceDef_180 n k - G * U : ℕ) : ℝ) = wittSubspaceDef_180 n k - (G : ℝ) * U := by
    rw [Nat.cast_sub hGU, Nat.cast_mul]
  have h_le_hyp_5924 : (G : ℝ) * k + 2 * G + n * k ≤ wittSubspaceDef_180 n k := by exact_mod_cast h_card_le_hyp_78
  rw [hcs] at hH
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) ?_)
  · refine PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 he _) hH)
    nlinarith [(G.cast_nonneg : (0 : ℝ) ≤ G), (U.cast_nonneg : (0 : ℝ) ≤ U)]
  · refine PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) ?_ (witt_subspace_mem_lem_190 hQ hH)
    simp only [D]
    linarith

end ExplicitBounds.PolynomialRingsNs340
