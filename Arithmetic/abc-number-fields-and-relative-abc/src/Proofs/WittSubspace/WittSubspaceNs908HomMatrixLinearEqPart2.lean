import Proofs.ArtinGalois.WittSubspaceNs908BinomialAbs130
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMem
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private theorem matrix_linear_eq_lem_7436 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem witt_subspace_eq_lem_3412 {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; ring

private theorem witt_subspace_eq_lem_2628 {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (PolynomialRingsNs1992.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k => rw [PolynomialRingsNs1992.inj_eq_lem_112, Finsupp.weight_single, Finsupp.weight_single,
                    smul_eq_mul, smul_eq_mul]; ring

private theorem witt_subspace_le_lem_256 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_le_add ha hb
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; exact
                    Nat.mul_le_mul_left _ (h u)

private theorem witt_subspace_mem_lem {σ K : Type} [CommRing K] {S : Set (σ →₀ ℕ)}
    {m : σ →₀ ℕ} (hm : m ∈ S) (c : K) :
    monomial m c ∈ restrictSupport K S :=
  (mem_restrictSupport_iff _).2 fun x hx => by
    rw [Finset.mem_coe] at hx
    rwa [Finset.mem_singleton.1 (support_monomial_subset hx)]

section IsPolynomialRingsExistsPred102
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n)

private abbrev wittSubspaceDef_356 : (PolynomialRingsStruct44 ι φ s →₀ ℕ) →+ CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n) :=
  PolynomialRingsNs1992.up (PolynomialRingsNs1992.IsWittSubspaceLePred2 (dep := fun _ : PolynomialRingsStruct44 ι φ s => n) fun _ => hn) fun _ => p ^ (n - 1)

private theorem witt_subspace_eq_lem_2702 (K : Type) [Field K] (l : PolynomialRingsStruct44 ι φ s) :
    IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (X l) =
      X (PolynomialRingsNs1992.IsWittSubspaceLePred2 (dep := fun _ : PolynomialRingsStruct44 ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [IsPolynomialRingsExistsPred102, aeval_X]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos hn]
  rfl

private theorem witt_subspace_eq_lem_2042 (K : Type) [Field K] (b : PolynomialRingsStruct44 ι φ s →₀ ℕ) (c : K) :
    IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (monomial b c) = monomial (wittSubspaceDef_356 p hn b) c :=
  PolynomialRingsNs1992.polynomial_rings_eq_of_mvpoly_poly_lem_166 (witt_subspace_eq_lem_2702 p hn K) b c

private theorem sum_mem_lem_1718 (K : Type) [Field K] {α : Type} (S : Finset α) (m : α → PolynomialRingsStruct44 ι φ s →₀ ℕ)
    (c : α → ℤ) :
    IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (wittSubspaceDef_356 p hn (m a)) (Int.castRingHom K (c a)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_monomial, witt_subspace_eq_lem_2042]

private theorem supp_coeff_mem_of_mvpoly_poly_lem_116 (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → PolynomialRingsStruct44 ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain (Sum.inl : ι → PolynomialRingsStruct44 ι φ s) a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => rename_monomial _ _ _

private theorem witt_subspace_prop_lem_940 (k : ℕ) (τ : ι → ℝ) (a : ι →₀ ℕ) :
    IsWittSubspaceLePred124 p n k τ (wittSubspaceDef_356 (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (ackermannBound n k τ) a := by
  rw [IsWittSubspaceLePred124, witt_subspace_eq_lem_2628, matrix_linear_eq_lem_7436, ← witt_subspace_eq_lem_3412]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [PolynomialRingsNs1992.IsWittSubspaceLePred2, pow_zero, mul_one]
  rfl

end IsPolynomialRingsExistsPred102

section witt_subspace_eq_of_mvpoly_poly_lem_350
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) {p : ℕ}
  [Fact p.Prime]
  {K : Type} [Field K]

private theorem WittSubspaceHomNs.witt_subspace_eq_lem_2592 (hHL : WittSubspaceHomNs) {N N' : ℕ} {F G : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)}
    (hF : F ∈ IsSubmoduleAbsLePred12 p K n k τ N) (hG : G ∈ IsSubmoduleAbsLePred12 p K n k τ N') :
    ConvexMeasureNs2026 p K n k hn τ (N + N') (F * G) = ConvexMeasureNs2026 p K n k hn τ N F * ConvexMeasureNs2026 p K n k hn τ N' G :=
  (hHL ι φ n s k hn τ p K N N' F G).1 hF hG

private theorem WittSubspaceHomNs.witt_subspace_prop_lem_134 (hHL : WittSubspaceHomNs) (N : ℕ) :
    ConvexMeasureNs2026 (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (absDef_12 n hn) ^ N :=
  (hHL ι φ n s k hn τ p K 0 N 0 0).2.1

private theorem WittSubspaceHomNs.witt_subspace_eq_lem_2146 (hHL : WittSubspaceHomNs) (N : ℕ) (F G : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :
    ConvexMeasureNs2026 p K n k hn τ N (F + G) = ConvexMeasureNs2026 p K n k hn τ N F + ConvexMeasureNs2026 p K n k hn τ N G :=
  (hHL ι φ n s k hn τ p K N N F G).2.2.1

private theorem WittSubspaceHomNs.witt_subspace_mem_lem_302 (hHL : WittSubspaceHomNs) (N : ℕ)
    {F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)} {d : ℝ}
    (hF : F ∈ IsSubmoduleAbsLePred p _ K 1 d) : ConvexMeasureNs2026 p K n k hn τ N F ∈ IsSubmoduleAbsLePred p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) :=
  (hHL ι φ n s k hn τ p K N N F F).2.2.2.2.2.1 d hF

include hn in
private theorem WittSubspaceHomNs.witt_subspace_iff_lem_10 (hHL : WittSubspaceHomNs) (E : ℕ) (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :
    F ∈ IsSubmoduleAbsLePred p _ K (absDef_130 n k τ) E ↔ F ∈ IsSubmoduleAbsLePred12 p K n k τ (p ^ (n - 1) * E) :=
  (hHL ι φ n s k hn τ p K 0 0 F F).2.2.2.2.2.2.2.1 E

private theorem witt_subspace_eq_lem_50 (N : ℕ) (m : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) (c : K) :
    ConvexMeasureNs2026 p K n k hn τ N (monomial m c) = monomial
        (m + Finsupp.single (absDef_12 n hn) (N - IsWittSubspaceLePred124 p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [ConvexMeasureNs2026, hc]
  · rw [ConvexMeasureNs2026, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

private theorem WittSubspaceHomNs.sum_mem_lem_1268 (hHL : WittSubspaceHomNs) (N : ℕ) {α : Type} (S : Finset α)
    (F : α → CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :
    ConvexMeasureNs2026 p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, ConvexMeasureNs2026 p K n k hn τ N (F a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ConvexMeasureNs2026]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hHL.witt_subspace_eq_lem_2146 hn τ, ih]

private theorem WittSubspaceHomNs.witt_subspace_eq_lem_2516 (hHL : WittSubspaceHomNs) {B : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)} {E : ℕ}
    (hB : B ∈ IsSubmoduleAbsLePred p _ K (absDef_130 n k τ) E) (m : ℕ) :
    ConvexMeasureNs2026 p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) = ConvexMeasureNs2026 p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, hHL.witt_subspace_prop_lem_134 hn τ, pow_zero]
  | succ m ih =>
    have val_fld_3706 : B ^ m ∈ IsSubmoduleAbsLePred12 p K n k τ (p ^ (n - 1) * (m * E)) := by
      have h := abs_mem_lem_232 hB m
      rw [← Nat.cast_mul] at h
      exact (hHL.witt_subspace_iff_lem_10 hn τ _ _).1 h
    have h_mem_hyp_2510 : B ∈ IsSubmoduleAbsLePred12 p K n k τ (p ^ (n - 1) * E) := (hHL.witt_subspace_iff_lem_10 hn τ _ _).1 hB
    rw [pow_succ, pow_succ, ← ih, ← hHL.witt_subspace_eq_lem_2592 hn τ val_fld_3706 h_mem_hyp_2510]
    congr 1
    ring

end witt_subspace_eq_of_mvpoly_poly_lem_350

section hom
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
  [Fact p.Prime]

private theorem WittSubspaceHomNs.witt_subspace_eq_of_mvpoly_poly_lem_454 (hHL : WittSubspaceHomNs) (U : MvPolynomial ι ℤ) :
    ConvexMeasureNs2026 p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (p ^ (n - 1) * mvpolyPolySuppDef_14 (ackermannBound n k τ) U)
        (IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → PolynomialRingsStruct44 ι φ s) U))) =
      IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _)
              (hom (s := s) (φ := φ) (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) U) U)) := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_116, hom, sum_mem_lem_1718 p hn, sum_mem_lem_1718 p hn, hHL.sum_mem_lem_1268 hn τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [witt_subspace_eq_lem_50, witt_subspace_prop_lem_940, map_add, PolynomialRingsNs1992.inj_eq_lem_112, ← mul_tsub]
  rfl

include hn in
private theorem witt_subspace_mem_of_mvpoly_poly_lem_22 (U : MvPolynomial ι ℤ) :
    IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → PolynomialRingsStruct44 ι φ s) U)) ∈
      IsSubmoduleAbsLePred12 p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (p ^ (n - 1) * mvpolyPolySuppDef_14 (ackermannBound n k τ) U) := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_116, sum_mem_lem_1718 p hn]
  refine Submodule.sum_mem _ fun a ha => witt_subspace_mem_lem ?_ _
  show IsWittSubspaceLePred124 p n k τ _ ≤ _
  rw [witt_subspace_prop_lem_940]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight (ackermannBound n k τ) a) ha)

include hn in
private theorem witt_subspace_mem_of_mvpoly_poly_lem_46 {d : ℕ} (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → PolynomialRingsStruct44 ι φ s) U)) ∈
      IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 d := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_116, sum_mem_lem_1718 p hn]
  refine Submodule.sum_mem _ fun a ha => witt_subspace_mem_lem ?_ _
  show deg_ne_lem p 1 _ ≤ (d : ℝ)
  rw [PolynomialRingsNs1992.witt_subspace_eq_lem_1712 (fun _ => hn), matrix_linear_eq_lem_7436]
  have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hU
  exact_mod_cast h1

end hom

private theorem witt_subspace_le_lem_1170 {n k G c0 mvpolyPolySuppDef_14 : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc0 : c0 = (n + 1) * k ^ 2)
    (h_le_hyp_642 : mvpolyPolySuppDef_14 ≤ c0 * k) :
    G * mvpolyPolySuppDef_14 + c0 * k + n * k ≤ wittSubspaceDef_510 n k ∧ G * k + 2 * G + n * k ≤ wittSubspaceDef_510 n k := by
  have hE : wittSubspaceDef_510 n k = 12 * (c0 * k ^ 3) := by rw [wittSubspaceDef_510, polynomialRingsDef_772, hc0]; ring
  have prop_fld_1940 : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have core_arithmetic_eq_lem_1694 : k ^ 2 ≤ c0 := by rw [hc0]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have h_le_hyp_916 : k ≤ k ^ 2 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 2 := Nat.pow_le_pow_right hk (by norm_num)
  have e1 : G * mvpolyPolySuppDef_14 ≤ c0 * k ^ 3 :=
    calc G * mvpolyPolySuppDef_14 ≤ k * (c0 * k) := Nat.mul_le_mul hG h_le_hyp_642
      _ = c0 * k ^ 2 := by ring
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by norm_num))
  have e2 : c0 * k ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ prop_fld_1940
  have matrix_linear_eq_lem_9940 : k ^ 2 ≤ c0 * k ^ 3 :=
    calc k ^ 2 ≤ c0 := core_arithmetic_eq_lem_1694
      _ = c0 * 1 := (mul_one c0).symm
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hk)
  have matrix_linear_eq_lem_662 : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have matrix_linear_eq_lem_8308 : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem witt_subspace_le_lem_314 : WittSubspaceNs268 := by
  intro hHL hPL hBC ι κ φ _ _ _ n s k hn hnk τ ρ u g p _ hτ j hj f IsPolyCoeffNatDegLePred6 hg A hA
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have h_le_hyp_8318 : ∀ l, ackermannBound n k τ l ≤ c0 := fun l => by
    rw [ackermannBound, Nat.ceil_le, hc0, polynomialRingsDef_772]
    push_cast
    have h := mul_le_mul_of_nonneg_left (hτ l).2
        (by positivity : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2)
    linarith
  have h_le_hyp_642 : mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) ≤ c0 * k := by
    unfold mvpolyPolySuppDef_14
    refine Finset.sup_le fun a ha => ?_
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans IsPolyCoeffNatDegLePred6
    calc Finsupp.weight (ackermannBound n k τ) a ≤ Finsupp.weight (fun _ => c0 * 1) a :=
          witt_subspace_le_lem_256 (fun l => by rw [mul_one]; exact h_le_hyp_8318 l) a
      _ = c0 * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := witt_subspace_eq_lem_3412 c0 (fun _ => 1) a
      _ ≤ c0 * k := Nat.mul_le_mul_left _ h1
  obtain ⟨h_le_hyp_5756, h_card_le_hyp_78⟩ := witt_subspace_le_lem_1170 hk hnk hg hc0 h_le_hyp_642
  have hGE : g j f * mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) ≤ wittSubspaceDef_510 n k := by omega
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨-, -, h_eq_hyp_1636, h_step_hyp_23492⟩ := hPL ι φ n s k hn τ p (MatrixLinearNs370.AlgClosureLoc6 p) A
  have h_mem_hyp_4014 : A ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (ackermannBound n k τ l : ℝ)) ((c0 : ℝ) * k) := by
    refine PolynomialRingsNs940.matrix_linear_mem_lem_974 (ω' := fun _ => (c0 : ℝ))
        (fun l => by exact_mod_cast h_le_hyp_8318 l) le_rfl ?_
    refine supp_iff_lem_50.2 fun a ha => ?_
    rw [PolynomialRingsNs940.matrix_linear_le_lem_2118]
    exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, h_step_hyp_3266⟩ := h_eq_hyp_1636 k ((c0 : ℝ) * k) hA h_mem_hyp_4014
  have hφ : wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (mvpolyPolyMvpolyDef_430 p n u g j f * A) =
      IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _)
              (rename (Sum.inl : ι → PolynomialRingsStruct44 ι φ s) (u j f))) ^ g j f *
        wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ A := by
    rw [map_mul, show mvpolyPolyMvpolyDef_430 p n u g j f =
        IsPolynomialRingsExistsPred102 p _ _ (map (Int.castRingHom _) (u j f)) ^ g j f from rfl, map_pow, h_step_hyp_23492]
  have h_mem_hyp_2510 := witt_subspace_mem_of_mvpoly_poly_lem_22 (φ := φ) (s := s) (k := k) hn τ p (u j f)
  have h_eq_hyp_7682 := (hHL.witt_subspace_iff_lem_10 hn τ _ _).2 h_mem_hyp_2510
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_eq_hyp_7682 (g j f)) hφA)
    have h := (Nat.cast_le (α := ℝ)).2 h_le_hyp_5756
    push_cast at h
    linarith
  have hA2 : wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ A ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_130 n k τ)
              ((wittSubspaceDef_510 n k - g j f * mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) : ℕ) : ℝ) := by
    refine PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) ?_ hφA
    have h := (Nat.cast_le (α := ℝ)).2 h_le_hyp_5756
    rw [Nat.cast_sub hGE]
    push_cast at h ⊢
    linarith
  have h_eq_hyp_822 := (hHL.witt_subspace_iff_lem_10 hn τ _ _).1 hA2
  have h_step_hyp_23154 : IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _)
      (rename (Sum.inl : ι → PolynomialRingsStruct44 ι φ s) (u j f))) ^ g j f ∈
      IsSubmoduleAbsLePred12 p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (p ^ (n - 1) * (g j f * mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f))) := by
    have h := abs_mem_lem_232 h_eq_hyp_7682 (g j f)
    rw [← Nat.cast_mul] at h
    exact (hHL.witt_subspace_iff_lem_10 hn τ _ _).1 h
  have hsplit := hHL.witt_subspace_eq_lem_2592 hn τ h_step_hyp_23154 h_eq_hyp_822
  rw [← mul_add, Nat.add_sub_cancel' hGE] at hsplit
  rw [hφ, show wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (wittSubspaceDef_510 n k) =
      ConvexMeasureNs2026 p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (p ^ (n - 1) * wittSubspaceDef_510 n k) from rfl,
    hsplit, hHL.witt_subspace_eq_lem_2516 hn τ h_eq_hyp_7682, hHL.witt_subspace_eq_of_mvpoly_poly_lem_454 hn τ p]
  have hp0 : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have log_height_le_lem_26 : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp0]
  have hH := hHL.witt_subspace_mem_lem_302 (k := k) hn τ
      (p ^ (n - 1) * (wittSubspaceDef_510 n k - g j f * mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f))) h_step_hyp_3266
  rw [log_height_le_lem_26] at hH
  have h_le_hyp_11368 := hHL.witt_subspace_mem_lem_302 (k := k) hn τ (p ^ (n - 1) * mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f))
    (witt_subspace_mem_of_mvpoly_poly_lem_46 (φ := φ) (s := s) hn p (u j f) IsPolyCoeffNatDegLePred6)
  rw [log_height_le_lem_26, hHL.witt_subspace_eq_of_mvpoly_poly_lem_454 hn τ p] at h_le_hyp_11368
  have hX1 : ∀ l : PolynomialRingsStruct44 ι φ s, IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X l) ∈
      IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := fun l => by
    have h := witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (dep := fun _ : PolynomialRingsStruct44 ι φ s => n) (fun _ => hn)
        (isHomogeneous_X (MatrixLinearNs370.AlgClosureLoc6 p) l)
    rw [Nat.cast_one] at h
    exact PolynomialRingsNs940.matrix_linear_mem_lem_370 h
  obtain ⟨h_step_hyp_2062, h_step_hyp_37548⟩ := hBC ι κ φ n s k hn hk τ ρ u p (Sum.inr ((⟨j, hj⟩, f), 0))
  have h_step_hyp_45502 : mvpolyPolyAbsDef_80 n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      hom (s := s) (φ := φ) (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f)) (u j f) - X (polynomialRingsDef_220 ⟨j, hj⟩ f 0) * X
          (polynomialRingsDef_220 ⟨j, hj⟩ f 1) := rfl
  rw [h_step_hyp_2062, h_step_hyp_45502] at h_step_hyp_37548
  simp only [map_sub, map_mul, map_X] at h_step_hyp_37548
  have h_step_hyp_7794 : mvpolyPolyDef_304 (s := s) p n g j f =
      IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (polynomialRingsDef_220 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ g j f := by
    simp only [mvpolyPolyDef_304, IsMvpolyPolyLtPred4, dif_pos hj, map_X]
  rw [h_step_hyp_7794]
  generalize IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _)
    (hom (s := s) (φ := φ) (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f)) (u j f))) = Y at h_le_hyp_11368 h_step_hyp_37548 ⊢
  generalize ConvexMeasureNs2026 p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ
      (p ^ (n - 1) * (wittSubspaceDef_510 n k - g j f * mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f)))
    (wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ A) = H at hH ⊢
  have hv1 := hX1 (polynomialRingsDef_220 ⟨j, hj⟩ f 0)
  have he1 := hX1 (polynomialRingsDef_220 ⟨j, hj⟩ f 1)
  generalize IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (polynomialRingsDef_220 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = bv at hv1 h_step_hyp_37548 ⊢
  generalize IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (polynomialRingsDef_220 (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = artin_galois_eq_lem_2998 at he1 h_step_hyp_37548 ⊢
  have hD0 : (0 : ℝ) ≤ k + mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) + 2 := by positivity
  have h_eq_hyp_2202 := PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) (by linarith) h_le_hyp_11368
      (γ' := k + mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) + 2)
  have hxD := PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl)
    (by linarith [Nat.cast_nonneg (α := ℝ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f))]) (witt_subspace_mem_lem_190 hv1 he1)
    (γ' := k + mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) + 2)
  have hQ : (∑ i ∈ Finset.range (g j f), Y ^ i * (bv * artin_galois_eq_lem_2998) ^ (g j f - 1 - i)) ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (g j f * (k + mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) + 2)) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i + (g j f - 1 - i) ≤ g j f := by have := Finset.mem_range.1 hi; omega
    refine PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_eq_hyp_2202 i) (abs_mem_lem_232 hxD _))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hD0
  have h_eq_hyp_9550 := geom_sum₂_mul Y (bv * artin_galois_eq_lem_2998) (g j f)
  have heq : Y ^ g j f * H = bv ^ g j f * (artin_galois_eq_lem_2998 ^ g j f * H) +
      (Y - bv * artin_galois_eq_lem_2998) * ((∑ i ∈ Finset.range (g j f), Y ^ i * (bv * artin_galois_eq_lem_2998) ^ (g j f - 1 - i)) * H) := by
    linear_combination (-H) * h_eq_hyp_9550
  have hcs : ((wittSubspaceDef_510 n k - g j f * mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) : ℕ) : ℝ) =
      wittSubspaceDef_510 n k - (g j f : ℝ) * mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) := by rw [Nat.cast_sub hGE, Nat.cast_mul]
  have h2 := (Nat.cast_le (α := ℝ)).2 h_card_le_hyp_78
  push_cast at h2
  have hgk : (0 : ℝ) ≤ (g j f : ℝ) * k := by positivity
  have h_le_hyp_1368 : (0 : ℝ) ≤ (g j f : ℝ) * mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) := by positivity
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right h_step_hyp_37548) ?_)
  · refine PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 he1 _) hH)
    rw [hcs]
    linarith [Nat.cast_nonneg (α := ℝ) (g j f)]
  · refine PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) ?_ (witt_subspace_mem_lem_190 hQ hH)
    rw [hcs]
    linarith

end Arithmetic2.E.WittSubspaceNs908

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem witt_subspace_eq_lem_1560 (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i *
        ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem sum_mem_lem_1172 {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem coeff_eq_zero_of_witt_prime_lem {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]
    (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem witt_subspace_prop_of_prime_lem_34 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    absDef_464 (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) =
        threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl l) := rfl

theorem witt_subspace_prop_of_prime_lem_40 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    absDef_464 (ι := ι) (φ := φ) (s := s) p K n coreArithmeticDef_1746 = 1 + IsWittLtPred4 p K n := rfl

theorem witt_subspace_prop_of_prime_lem_82 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    absDef_464 (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem witt_subspace_prop_lem_218 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    polynomial_rings_eq_of_mvpoly_poly_lem_1040 (ι := ι) (φ := φ) (s := s) K n hn (X (absDef_12 n hn)) = 1 := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1040]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem witt_subspace_eq_lem_3512 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n))
    (core_arithmetic_eq_lem_15176 : v ≠ absDef_12 n hn) : polynomial_rings_eq_of_mvpoly_poly_lem_1040 K n hn (X v) = X v := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1040]
  refine (aeval_X _ _).trans ?_
  exact if_neg core_arithmetic_eq_lem_15176

theorem witt_subspace_prop_of_prime_lem_18 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [IsWittLtPred4]

theorem witt_prop_of_prime_lem_18 (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (IsCoreArithmeticLePred110 : ℕ) :
    WittVector.truncate n (wittSumDef_2 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n IsCoreArithmeticLePred110) *
      WittVector.truncate n (1 + IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n) ^ IsCoreArithmeticLePred110 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p)
      (m + 1)) with h_step_hyp_57466
  have hN : N ^ (m + 1) = 0 := by
    rw [h_step_hyp_57466, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeff_eq_zero_of_witt_prime_lem _ (witt_subspace_prop_of_prime_lem_18 p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ IsCoreArithmeticLePred110, WittVector.truncate (m + 1)
      (wittSumDef_2 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) IsCoreArithmeticLePred110) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((IsCoreArithmeticLePred110 + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro IsCoreArithmeticLePred110
    simp only [wittSumDef_2, map_sum, map_mul, map_intCast, map_pow, h_step_hyp_57466]
  rw [map_add, map_one, ← h_step_hyp_57466]
  induction IsCoreArithmeticLePred110 with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ IsCoreArithmeticLePred110 ih =>
    rw [hB] at ih ⊢
    have step := sum_mem_lem_1172 N m hN
        (fun i => (-1 : ℤ) ^ i * ((IsCoreArithmeticLePred110 + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((IsCoreArithmeticLePred110 + i - 1).choose i : ℤ)) (by simp) (fun i => witt_subspace_eq_lem_1560 IsCoreArithmeticLePred110 i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ IsCoreArithmeticLePred110), ← mul_assoc, step, ih]

end

end Arithmetic2.E.WittSubspaceNs908

end

end
