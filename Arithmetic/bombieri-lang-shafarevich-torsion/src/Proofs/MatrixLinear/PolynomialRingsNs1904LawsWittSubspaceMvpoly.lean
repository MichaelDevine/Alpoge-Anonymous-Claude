module
public import Proofs.PolynomialRings.PolynomialRingsNs1904ArtinGalois278
public import Proofs.MatrixLinear.PolynomialRingsNs1904TransportMatrixLinearEq
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Arithmetic2.PolynomialRingsNs260 Arithmetic2.AbelianHeights Fintype
open scoped Nat

variable {g : ℕ}

section Laws

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

private theorem mvpoly_poly_eq_lem_1406 {σ : Type} {g : ℕ} (m : ℕ) (hm : m ≤ 2 ^ g) :
    Bounded2 g (C (m : ℤ) : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 m (by simpa using hm)

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using mvpoly_poly_eq_lem_1406 (σ := σ) (g := g) 1 Nat.one_le_two_pow

private theorem matrix_linear_prop_of_mvpoly_poly_lem_318 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem matrix_linear_prop_of_mvpoly_poly_lem_24 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem card_sum_mem_of_mvpoly_poly_lem_24 {σ τ : Type} {g : ℕ} (S : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ j ∈ S, Bounded2 g (f j)) : Bounded2 (g + S.card) (∑ j ∈ S, f j) :=
  ((combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 S f hf).1

private theorem det_card_prop_of_mvpoly_poly_lem_2 {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ a b, Bounded2 g (M a b)) :
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hle : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨P, hP, hb, he⟩ := h
  exact ⟨P, hP, witt_subspace_prop_of_mvpoly_poly_lem_190 hle hb, he⟩

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {R S Λ : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : Λ → R)
    (P : MvPolynomial Λ ℤ) : f (aeval w P) = aeval (fun l => f (w l)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp => simp [hp]

end Laws

section WittSubspaceNs138

variable {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (s : ℕ)
include hG

private theorem polynomial_rings_le_lem_506 {i x : ℕ} (h : x ≤ (G^[i] s + 2) ^ (G^[i] s + 2)) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact h.trans (hG.2 _)

private theorem combinatorics_graph_le_lem_1586 {i j : ℕ} (hij : i ≤ j) : G^[i] s ≤ G^[j] s := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans (polynomial_rings_le_lem_506 hG s ?_)
    exact (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by omega) _)

private theorem abelian_heights_le_lem_4 {i j x : ℕ} (hx : x ≤ G^[i] s) (hij : i ≤ j) : x ≤ G^[j] s :=
  hx.trans (combinatorics_graph_le_lem_1586 hG s hij)

private theorem matrix_linear_le_lem_1186 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x ^ y ≤ G^[i + 1] s :=
  polynomial_rings_le_lem_506 hG s ((Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem matrix_linear_le_lem_752 {i x : ℕ} (hx : x ≤ (G^[i] s + 2) ^ 2) : x ≤ G^[i + 1] s :=
  polynomial_rings_le_lem_506 hG s (hx.trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem artin_galois_le_lem_3310 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x + y ≤ G^[i + 1] s :=
  matrix_linear_le_lem_752 hG s (by nlinarith)

private theorem artin_galois_le_lem_1806 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x * y ≤ G^[i + 1] s :=
  matrix_linear_le_lem_752 hG s (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))

private theorem matrix_linear_le_lem_2432 {i x : ℕ} (hx : x ≤ G^[i] s) : x ! ≤ G^[i + 1] s :=
  (Nat.factorial_le_pow x).trans (matrix_linear_le_lem_1186 hG s hx hx)

private theorem matrix_linear_le_lem_1536 {i : ℕ} (hi : 1 ≤ i) : 2 ≤ G^[i] s := by
  refine abelian_heights_le_lem_4 hG s (i := 1) ?_ hi
  rw [Function.iterate_one]
  exact (Nat.le_add_left 2 s).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 s))

end WittSubspaceNs138

section FinrankStruct144

private theorem ideal_matrix_eq_of_lin_indep_lem {B B' J C : Type} [CommRing B] [CommRing B'] [Algebra ℚ B'] [Algebra B B']
    [Finite C] (v : J → C → B) {r N₀ : ℕ} (hN₀ : 0 < N₀)
    (h : ∀ (A : Type) [Field A] (x : B →+* A), (N₀ : A) ≠ 0 →
      ∃ β : Fin r → J, LinearIndependent A fun b j => x (v (β b) j)) :
    Ideal.span (Set.range fun p : (Fin r → J) × (Fin r → C) =>
      algebraMap B B' (Matrix.of fun a b => v (p.1 b) (p.2 a)).det) = ⊤ := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨𝔪, h_step_hyp_60104, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
  let x : B →+* 𝔪.ResidueField := (algebraMap B' 𝔪.ResidueField).comp (algebraMap B B')
  have hN : (N₀ : 𝔪.ResidueField) ≠ 0 := by
    rw [← map_natCast ((algebraMap B' 𝔪.ResidueField).comp (algebraMap ℚ B')) N₀]
    exact (map_ne_zero _).mpr (by exact_mod_cast hN₀.ne')
  obtain ⟨β, hβ⟩ := h _ x hN
  obtain ⟨γ, hγ⟩ := matrix_det_ne_zero_lem_44 (fun b j => x (v (β b) j)) hβ
  apply hγ
  have hmem : algebraMap B B' (Matrix.of fun a b => v (β b) (γ a)).det ∈ 𝔪 :=
    hle (Ideal.subset_span ⟨(β, γ), rfl⟩)
  have h0 := (Ideal.algebraMap_residueField_eq_zero (I := 𝔪)).mpr hmem
  rw [← RingHom.comp_apply, RingHom.map_det] at h0
  exact h0

private theorem lin_indep_eq_of_matrix_det_lem_2 {B A J C : Type} [CommRing B] [Field A] (x : B →+* A)
    (v : J → C → B) {r : ℕ} (β : Fin r → J) (γ : Fin r → C)
    (h : x (Matrix.of fun a b => v (β b) (γ a)).det ≠ 0) :
    LinearIndependent A fun b j => x (v (β b) j) := by
  rw [RingHom.map_det] at h
  have hcols := Matrix.linearIndependent_cols_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  refine LinearIndependent.of_comp (LinearMap.funLeft A A γ) ?_
  have e : (LinearMap.funLeft A A γ) ∘ (fun b j => x (v (β b) j)) =
      fun b => Matrix.transpose (x.mapMatrix (Matrix.of fun a b => v (β b) (γ a))) b := by
    funext b a
    rfl
  rw [e]
  exact hcols

end FinrankStruct144

section Hull

variable {R K Λ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] (w : Λ → R) (h : R)

private abbrev mvpolyPolySurjDef : Option Λ → K := fun o => o.elim (algebraMap R K h)⁻¹ fun l => algebraMap R K (w l)

private theorem matrix_linear_mem_of_mvpoly_poly_lem_14 (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    (a : R) :
    algebraMap R K a ∈ matrixLinearDef_1596 (mvpolyPolySurjDef (K := K) w h) := by
  obtain ⟨P, rfl⟩ := hw a
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p l hp =>
    simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self (f := mvpolyPolySurjDef (K := K) w h) (some l)))

private theorem matrix_linear_mem_lem_452 {N : ℕ} {d : R} (hd : algebraMap R K d = N * algebraMap R K h) :
    (algebraMap R K d)⁻¹ ∈ matrixLinearDef_1596 (mvpolyPolySurjDef (K := K) w h) := by
  rw [hd, mul_inv, ← map_natCast (algebraMap ℚ K), ← map_inv₀]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (Algebra.subset_adjoin (Set.mem_range_self (f := mvpolyPolySurjDef (K := K) w h) none))

private theorem matrix_linear_mem_of_mvpoly_poly_lem_46 (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    {N : ℕ} {d : R} (hd : algebraMap R K d = N * algebraMap R K h) (z : coreArithmeticDef_690 (matrixLinearDef_4 K d) K) :
    (z : K) ∈ matrixLinearDef_1596 (mvpolyPolySurjDef (K := K) w h) := by
  have hB : ∀ b : matrixLinearDef_4 K d, (b : K) ∈ matrixLinearDef_1596 (mvpolyPolySurjDef (K := K) w h) := by
    rintro ⟨b, hb⟩
    change b ∈ _
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact matrix_linear_mem_lem_452 w h hd
    | algebraMap a => exact matrix_linear_mem_of_mvpoly_poly_lem_14 w h hw a
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨z, hz⟩ := z
  change z ∈ _
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    change ((m : K))⁻¹ ∈ _
    rw [← map_natCast (algebraMap ℚ K), ← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  | algebraMap b => exact hB b
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end Hull

theorem matrix_linear_prop_of_mvpoly_poly_lem_34 {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hA : IsWittSubspaceEqPred448 G) {s : ℕ}
    (log_height_finrank_log_le_lem_8 : WittSubspaceStruct272 s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, Bounded2 s (H i)) (h_ne_zero_hyp_280 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (val_fld_4070 : 0 < N) (hN : (G^[10] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (hN' : N ∣ (G^[25] s)!) (i : κ) {ν : Type} [Fintype ν] (hgs : g ≤ s) (hν : Fintype.card ν ≤ s)
    (P : SchemesCurvesNs168 (matrixLinearDef_4 K (D i)) ν g y)
    (P' : SchemesCurvesNs168 (coreArithmeticDef_690 (matrixLinearDef_4 K (D i)) K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f)
    (hc : P'.val_fld_3646 = P.val_fld_3646) (core_arithmetic_eq_lem_15176 : P'.volume = P.volume) (c₀ : ι) (hf : P'.IsDerivSumEqZeroPred c₀)
    [LinearOrder ι] (h_step_hyp_30618 : IsWittSubspaceEqPred300 (coreArithmeticDef_690 (matrixLinearDef_4 K (D i)) K) y)
    (hg' : IsMvpolyPolyIdealEqZeroPred10 (coreArithmeticDef_690 (matrixLinearDef_4 K (D i)) K) y)
    (h_step_hyp_7254 : ∀ 𝔪 : Ideal (coreArithmeticDef_690 (matrixLinearDef_4 K (D i)) K), 𝔪.IsMaximal →
      ∃ s' : Algebra.adjoin (coreArithmeticDef_690 (matrixLinearDef_4 K (D i)) K) (Set.range y) →ₐ[coreArithmeticDef_690 (matrixLinearDef_4 K (D i)) K]
        coreArithmeticDef_690 (matrixLinearDef_4 K (D i)) K, s' ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (h_mem_hyp_1406 : ∀ (B' : Type) [CommRing B'] [Algebra (matrixLinearDef_4 K (D i)) B'] (q m : ℕ), G^[20] s ≤ m →
      MatrixLinearNs8.WittSubspaceVanishingNs2 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 (RingHom.ker (aeval (R := matrixLinearDef_4 K (D i)) y)) (Unit →₀ B'))
      (MatrixLinearNs8.mvpolyPolySubmoduleDef_4 (RingHom.ker (aeval (R := matrixLinearDef_4 K (D i)) y)) (Unit →₀ B')) q m)
    (hp : Module.Projective (matrixLinearDef_4 K (D i)) (abs_exists_lem_108 (matrixLinearDef_4 K (D i)) y (G^[20] s))) {r L : ℕ}
    (hr : Module.finrank (matrixLinearDef_4 K (D i)) (abs_exists_lem_108 (matrixLinearDef_4 K (D i)) y (G^[20] s)) = r + 1)
    (l : Fin L → abs_exists_lem_108 (matrixLinearDef_4 K (D i)) y ((G^[20] s) + 2) →ₗ[matrixLinearDef_4 K (D i)] matrixLinearDef_4 K (D i))
    (V : Fin L → (Fin ((G^[20] s) + 2) → ι) → MvPolynomial Λ ℤ) (h_le_hyp_1048 : L ≤ G^[40] s)
    (hVs : ∀ j γ, Bounded2 (G^[40] s) (V j γ))
    (h_le_hyp_14946 : ∀ j γ, l j ⟨prodDef_62 y γ, matrix_linear_mem_lem_1108 _ _ _⟩ = algebraMap R (matrixLinearDef_4 K (D i)) (aeval w (V j γ)))
    (hsplit : ∃ t : Fin L → abs_exists_lem_108 (matrixLinearDef_4 K (D i)) y ((G^[20] s) + 2), ∀ u, u = ∑ j, l j u • t j)
    (h_step_hyp_18522 : ∀ (E : Fin g → ν) (j : Fin g) (β : Fin (G^[20] s) → ι), ∃ (C : (Fin ((G^[20] s) + 2) → ι) → MvPolynomial Λ ℤ)
      (e m' : ℕ), (∀ γ, Bounded2 (G^[30] s) (C γ)) ∧ e ≤ G^[30] s ∧ 0 < m' ∧ m' ∣ (G^[10] s)! ∧
      algebraMap R K ((m' : R) * aeval w (H i)) ^ e *
        (y c₀ ^ ((G^[20] s) + 2) * P.field E j (prodDef_62 y β / y c₀ ^ (G^[20] s))) =
        ∑ γ, algebraMap R K (aeval w (C γ)) * prodDef_62 y γ) :
    ∃ schemes_curves_prop_lem_1272 : ℕ, 0 < schemes_curves_prop_lem_1272 ∧ schemes_curves_prop_lem_1272 ∣ (G^[60] s)! ∧ ∀ (A : Type) [Field A] (x : matrixLinearDef_4 K (D i) →+* A), (schemes_curves_prop_lem_1272 : A) ≠ 0 →
      ∃ β : Fin r → Fin (G^[20] s) → ι, LinearIndependent A fun b (j : (Fin g → ν) × Fin g × Fin L) => x (l j.2.2
        ⟨_, P.matrix_linear_mem_lem_2180 hy j.1 j.2.1 c₀ (matrix_linear_mem_lem_1108 _ y (β b))⟩) := by
  classical
  obtain ⟨τ, _, yb, hind, hτ, hcard, hsize⟩ := log_height_finrank_log_le_lem_8
  rw [Fintype.card_sum] at hcard
  have h_step_hyp_31642 : IsDomain R := hinj.isDomain _
  have hHK : algebraMap R K (aeval w (H i)) ≠ 0 := fun h0 => h_ne_zero_hyp_280 i (hinj (by rw [h0, map_zero]))
  have val_fld_532 : (N : K) ≠ 0 := by exact_mod_cast val_fld_4070.ne'
  have h_ne_zero_hyp_1494 : algebraMap R K (D i) = N * algebraMap R K (aeval w (H i)) := by rw [hD, map_mul, map_natCast]
  have hD0 : D i ≠ 0 := fun h0 => mul_ne_zero val_fld_532 hHK (by rw [← h_ne_zero_hyp_1494, h0, map_zero])
  have : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ (aeval w).toRingHom hw
  have : IsLocalization.Away (D i) (matrixLinearDef_4 K (D i)) := schemes_curves_eq_of_irred_lem hinj hD0
  have : IsNoetherianRing (matrixLinearDef_4 K (D i)) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (D i)) _ inferInstance
  obtain ⟨N₀, hN₀, h_ne_zero_hyp_1762⟩ := matrix_linear_prop_of_ideal_deriv_lem hy P P' hd hc core_arithmetic_eq_lem_15176 c₀ hf h_step_hyp_30618 hg' h_step_hyp_7254 (n₀ := G^[20] s)
    (fun B' _ _ q m hm => matrix_linear_prop_lem_1650 y (fun B'' _ _ => h_mem_hyp_1406 B'' q m hm) B') le_rfl hp hr l hsplit
  set val : (Fin (G^[20] s) → ι) → (Fin g → ν) × Fin g × Fin L → matrixLinearDef_4 K (D i) := fun β j => l j.2.2
    ⟨_, P.matrix_linear_mem_lem_2180 hy j.1 j.2.1 c₀ (matrix_linear_mem_lem_1108 _ y β)⟩ with zmodDef_48
  have htop := ideal_matrix_eq_of_lin_indep_lem (B' := coreArithmeticDef_690 (matrixLinearDef_4 K (D i)) K) val hN₀ h_ne_zero_hyp_1762
  obtain ⟨c, hc1⟩ := Ideal.mem_span_range_iff_exists_fun.mp (htop ▸ Submodule.mem_top :
    (1 : coreArithmeticDef_690 (matrixLinearDef_4 K (D i)) K) ∈ _)
  choose MatrixLinearNs730 e m' hC he h_ne_zero_hyp_428 hm' heq using h_step_hyp_18522
  have hentry : ∀ β (j : (Fin g → ν) × Fin g × Fin L),
      algebraMap R (matrixLinearDef_4 K (D i)) ((m' j.1 j.2.1 β : R) * aeval w (H i)) ^ e j.1 j.2.1 β * val β j =
        ∑ γ, algebraMap R (matrixLinearDef_4 K (D i)) (aeval w (MatrixLinearNs730 j.1 j.2.1 β γ)) *
          algebraMap R (matrixLinearDef_4 K (D i)) (aeval w (V j.2.2 γ)) := by
    intro β j
    have hpc : algebraMap R (matrixLinearDef_4 K (D i)) ((m' j.1 j.2.1 β : R) * aeval w (H i)) ^ e j.1 j.2.1 β •
        (⟨_, P.matrix_linear_mem_lem_2180 hy j.1 j.2.1 c₀ (matrix_linear_mem_lem_1108 _ y β)⟩ :
          abs_exists_lem_108 (matrixLinearDef_4 K (D i)) y (G^[20] s + 2)) =
        ∑ γ, algebraMap R (matrixLinearDef_4 K (D i)) (aeval w (MatrixLinearNs730 j.1 j.2.1 β γ)) •
          (⟨prodDef_62 y γ, matrix_linear_mem_lem_1108 _ _ _⟩ : abs_exists_lem_108 (matrixLinearDef_4 K (D i)) y (G^[20] s + 2)) := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_sum]
      simp only [Submodule.coe_smul, Algebra.smul_def, map_pow]
      exact heq j.1 j.2.1 β
    have := congrArg (l j.2.2) hpc
    simp only [map_smul, map_sum, h_le_hyp_14946, smul_eq_mul] at this
    exact this
  let CombinatoricsGraphNs324 : MvPolynomial Λ ℤ := MvPolynomial.C (((G^[10] s)! : ℕ) : ℤ) * H i
  let Q : (Fin (G^[20] s) → ι) → (Fin g → ν) × Fin g × Fin L → MvPolynomial Λ ℤ := fun β j =>
    CombinatoricsGraphNs324 ^ (G^[30] s - e j.1 j.2.1 β) * MvPolynomial.C ((((G^[10] s)! / m' j.1 j.2.1 β : ℕ) : ℤ) ^ e j.1 j.2.1 β) *
      ∑ γ, MatrixLinearNs730 j.1 j.2.1 β γ * V j.2.2 γ
  have hQ : ∀ β j, algebraMap R (matrixLinearDef_4 K (D i)) (aeval w CombinatoricsGraphNs324) ^ G^[30] s * val β j =
      algebraMap R (matrixLinearDef_4 K (D i)) (aeval w (Q β j)) := by
    intro β j
    obtain ⟨q, hq⟩ := hm' j.1 j.2.1 β
    obtain ⟨k, hk⟩ : ∃ k, G^[30] s = k + e j.1 j.2.1 β := ⟨_, (Nat.sub_add_cancel (he _ _ _)).symm⟩
    have log_height_le_lem_26 : (G^[10] s)! / m' j.1 j.2.1 β = q := by rw [hq, Nat.mul_div_cancel_left _ (h_ne_zero_hyp_428 _ _ _)]
    have h1 := hentry β j
    simp only [Q, CombinatoricsGraphNs324]
    rw [log_height_le_lem_26, hk, Nat.add_sub_cancel, hq]
    simp only [map_mul, map_pow, map_sum, Nat.cast_mul, map_natCast] at h1 ⊢
    linear_combination ((((m' j.1 j.2.1 β : ℕ) : matrixLinearDef_4 K (D i)) * (q : matrixLinearDef_4 K (D i)) *
      algebraMap R (matrixLinearDef_4 K (D i)) (aeval w (H i))) ^ k * (q : matrixLinearDef_4 K (D i)) ^ e j.1 j.2.1 β) * h1
  let h_eq_hyp_122 := (Fin r → Fin (G^[20] s) → ι) × (Fin r → (Fin g → ν) × Fin g × Fin L)
  let minor : h_eq_hyp_122 → matrixLinearDef_4 K (D i) := fun p => (Matrix.of fun a b => val (p.1 b) (p.2 a)).det
  let h_mvpoly_poly_hyp_72 : h_eq_hyp_122 → MvPolynomial Λ ℤ := fun p => (Matrix.of fun a b => Q (p.1 b) (p.2 a)).det
  have h_step_hyp_22058 : ∀ p, algebraMap R (matrixLinearDef_4 K (D i)) (aeval w CombinatoricsGraphNs324) ^ (G^[30] s * r) * minor p =
      algebraMap R (matrixLinearDef_4 K (D i)) (aeval w (h_mvpoly_poly_hyp_72 p)) := by
    intro p
    have e1 : ((algebraMap R (matrixLinearDef_4 K (D i))).comp (aeval w).toRingHom).mapMatrix
        (Matrix.of fun a b => Q (p.1 b) (p.2 a)) =
        (algebraMap R (matrixLinearDef_4 K (D i)) (aeval w CombinatoricsGraphNs324) ^ G^[30] s) • Matrix.of fun a b => val (p.1 b) (p.2 a) := by
      refine Matrix.ext fun a b => ?_
      exact (hQ (p.1 b) (p.2 a)).symm
    have e2 := congrArg Matrix.det e1
    rw [← RingHom.map_det, Matrix.det_smul, Fintype.card_fin, ← pow_mul] at e2
    exact e2.symm
  have hΛ : Fintype.card Λ ≤ s := by omega
  have hι : Fintype.card ι ≤ s := by omega
  have h_step_hyp_45446 : ∀ l', AlgOfSize s yb (algebraMap R K (w l')) := fun l' => hsize (Sum.inl l')
  have log_height_finrank_le_lem_62 := hA.1.1.2.1
  have h_eq_hyp_8208 := hA.2.2.2.1
  have h_card_le_hyp_374 : r + 1 ≤ Fintype.card ι ^ G^[20] s := by
    have hpc : abs_exists_lem_108 (matrixLinearDef_4 K (D i)) y (G^[20] s) =
        Submodule.span (matrixLinearDef_4 K (D i)) (Set.range fun β : Fin (G^[20] s) → ι => prodDef_62 y β) :=
      le_antisymm (submodule_le_lem_130 y _)
        (Submodule.span_le.mpr (by rintro _ ⟨β, rfl⟩; exact matrix_linear_mem_lem_1108 _ y β))
    rw [← hr, hpc]
    exact (finrank_range_le_card (R := matrixLinearDef_4 K (D i)) fun β : Fin (G^[20] s) → ι => prodDef_62 y β).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  set matrixDetDef_12 := G^[30] s * ((G^[10] s)! + s) + (G^[10] s)! ^ G^[30] s +
    (G^[30] s + G^[40] s + Fintype.card (Fin (G^[20] s + 2) → ι)) with h_step_hyp_18892
  have h_step_hyp_42622 : Bounded2 ((G^[10] s)! + s) CombinatoricsGraphNs324 :=
    matrix_linear_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_eq_lem_1406 _ Nat.lt_two_pow_self.le) (hH i)
  have hQb : ∀ β j, Bounded2 matrixDetDef_12 (Q β j) := by
    intro β j
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.mul_le_mul_right _ (Nat.sub_le (G^[30] s) (e j.1 j.2.1 β)))
      (matrix_linear_prop_of_mvpoly_poly_lem_24 h_step_hyp_42622 (G^[30] s - e j.1 j.2.1 β))
    have h2 : Bounded2 ((G^[10] s)! ^ G^[30] s)
        (MvPolynomial.C ((((G^[10] s)! / m' j.1 j.2.1 β : ℕ) : ℤ) ^ e j.1 j.2.1 β) : MvPolynomial Λ ℤ) := by
      have hle : ((G^[10] s)! / m' j.1 j.2.1 β) ^ e j.1 j.2.1 β ≤ 2 ^ ((G^[10] s)! ^ G^[30] s) :=
        ((Nat.pow_le_pow_left (Nat.div_le_self _ _) _).trans
          (Nat.pow_le_pow_right (Nat.factorial_pos _) (he _ _ _))).trans Nat.lt_two_pow_self.le
      have := mvpoly_poly_eq_lem_1406 (σ := Λ) _ hle
      rwa [Nat.cast_pow] at this
    have h3 := card_sum_mem_of_mvpoly_poly_lem_24 Finset.univ (fun γ => MatrixLinearNs730 j.1 j.2.1 β γ * V j.2.2 γ)
      (fun γ _ => matrix_linear_prop_of_mvpoly_poly_lem_318 (hC j.1 j.2.1 β γ) (hVs j.2.2 γ))
    rw [Finset.card_univ] at h3
    exact matrix_linear_prop_of_mvpoly_poly_lem_318 (matrix_linear_prop_of_mvpoly_poly_lem_318 h1 h2) h3
  set matrixLinearDef_1624 := r * (matrixDetDef_12 + r) + s with h_step_hyp_15664
  have h_step_hyp_7836 : ∀ p, Bounded2 matrixLinearDef_1624 (h_mvpoly_poly_hyp_72 p) := fun p => by
    have := det_card_prop_of_mvpoly_poly_lem_2 (Matrix.of fun a b => Q (p.1 b) (p.2 a)) fun a b => hQb _ _
    rw [Fintype.card_fin] at this
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_add_right _ _) this
  let E : ArtinGaloisNs758 := ArtinGaloisNs758.mk K τ yb hind
  have h_le_hyp_3326 : s ≤ matrixLinearDef_1624 := Nat.le_add_left _ _
  have h_step_hyp_9184 : ∀ p, AlgOfSize (G matrixLinearDef_1624) yb (aeval (fun l' => algebraMap R K (w l')) (h_mvpoly_poly_hyp_72 p)) := fun p =>
    (log_height_finrank_le_lem_62 E matrixLinearDef_1624 Λ).1 (fun l' => algebraMap R K (w l')) _ (fun l' => artin_galois_prop_lem_3028 (h_step_hyp_45446 l') h_le_hyp_3326)
      ⟨h_mvpoly_poly_hyp_72 p, 1, h_step_hyp_7836 p, mvpoly_poly_eq_lem_34 matrixLinearDef_1624, by simp, by simp⟩
  have h_step_hyp_10776 : aeval (fun l' => algebraMap R K (w l')) (H i) = algebraMap R K (aeval w (H i)) :=
    (polynomial_rings_eq_of_mvpoly_poly_lem_142 _ _ _).symm
  have h_step_hyp_44148 : AlgOfSize (G s) yb (algebraMap R K (aeval w (H i)))⁻¹ :=
    (log_height_finrank_le_lem_62 E s Λ).1 (fun l' => algebraMap R K (w l')) _ h_step_hyp_45446
      ⟨1, H i, mvpoly_poly_eq_lem_34 s, hH i, by rw [h_step_hyp_10776]; exact hHK, by rw [h_step_hyp_10776, mul_inv_cancel₀ hHK, map_one]⟩
  have h_step_hyp_35018 : AlgOfSize (G s) yb (1 : K) :=
    (log_height_finrank_le_lem_62 E s Λ).1 (fun l' => algebraMap R K (w l')) _ h_step_hyp_45446
      ⟨1, 1, mvpoly_poly_eq_lem_34 s, mvpoly_poly_eq_lem_34 s, by simp, by simp⟩
  set g' := G matrixLinearDef_1624 + G s + Fintype.card h_eq_hyp_122 + s + 1 with hg'
  have h_le_hyp_6126 : s ≤ G s := (Nat.le_add_right s 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 s))
  have h_step_hyp_60172 : algebraMap R K (aeval w CombinatoricsGraphNs324) = ((G^[10] s)! : ℕ) * algebraMap R K (aeval w (H i)) := by
    simp [CombinatoricsGraphNs324]
  have h_step_hyp_59454 : algebraMap R K (aeval w CombinatoricsGraphNs324) ≠ 0 := by
    rw [h_step_hyp_60172]
    exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne') hHK
  have h_step_hyp_7498 : ∀ p, aeval (fun l' => algebraMap R K (w l')) (h_mvpoly_poly_hyp_72 p) =
      algebraMap R K (aeval w CombinatoricsGraphNs324) ^ (G^[30] s * r) * (minor p : K) := by
    intro p
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_142, show algebraMap R K (aeval w (h_mvpoly_poly_hyp_72 p)) =
      ((algebraMap R (matrixLinearDef_4 K (D i)) (aeval w (h_mvpoly_poly_hyp_72 p)) : matrixLinearDef_4 K (D i)) : K) from rfl, ← h_step_hyp_22058 p]
    rfl
  have h_le_hyp_15204 : ∑ p, (c p : K) * (minor p : K) = 1 := by
    have := congrArg (fun z : coreArithmeticDef_690 (matrixLinearDef_4 K (D i)) K => (z : K)) hc1
    simpa using this
  obtain ⟨schemes_curves_prop_lem_1272, a, h_step_hyp_34124, h_le_hyp_10304, -, h_step_hyp_45004⟩ := h_eq_hyp_8208 E g' (Option Λ) h_eq_hyp_122 Unit
    (mvpolyPolySurjDef (K := K) w (aeval w (H i))) (fun q => aeval (fun l' => algebraMap R K (w l')) (h_mvpoly_poly_hyp_72 q.1))
    (fun _ => (1 : K))
    ⟨hτ.trans (by omega), by simp [Fintype.card_option]; omega, fun o => by
      cases o with
      | none => exact artin_galois_prop_lem_3028 h_step_hyp_44148 (by omega)
      | some l' => exact artin_galois_prop_lem_3028 (h_step_hyp_45446 l') (by omega)⟩
    ⟨hτ.trans (by omega), by simp; omega, fun q => artin_galois_prop_lem_3028 (h_step_hyp_9184 q.1) (by omega)⟩
    ⟨hτ.trans (by omega), by simp; omega, fun _ => artin_galois_prop_lem_3028 h_step_hyp_35018 (by omega)⟩ (by omega)
    ⟨fun p => ⟨(c p : K) * (algebraMap R K (aeval w CombinatoricsGraphNs324) ^ (G^[30] s * r))⁻¹,
      mul_mem (matrix_linear_mem_of_mvpoly_poly_lem_46 w _ hw h_ne_zero_hyp_1494 (c p))
        (by rw [← inv_pow]; exact pow_mem (matrix_linear_mem_lem_452 w _ h_step_hyp_60172) _)⟩, fun _ => by
      simp only [h_step_hyp_7498]
      rw [← h_le_hyp_15204]
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp⟩
  have h_step_hyp_24042 : g' ≤ G^[51] s := by
    have L' := fun {i j x : ℕ} (hx : x ≤ G^[i] s) (hij : i ≤ j) => abelian_heights_le_lem_4 hG s hx hij
    have hs0 : s ≤ G^[0] s := le_rfl
    have prop_fld_1538 : (G^[10] s)! ≤ G^[11] s := matrix_linear_le_lem_2432 hG s le_rfl
    have h_mem_hyp_16 : (G^[10] s)! + s ≤ G^[12] s := artin_galois_le_lem_3310 hG s prop_fld_1538 (L' hs0 (by norm_num))
    have hA1 : G^[30] s * ((G^[10] s)! + s) + (G^[10] s)! ^ G^[30] s ≤ G^[32] s :=
      artin_galois_le_lem_3310 hG s (artin_galois_le_lem_1806 hG s le_rfl (L' h_mem_hyp_16 (by norm_num)))
        (matrix_linear_le_lem_1186 hG s (L' prop_fld_1538 (by norm_num)) le_rfl)
    have hn2 : G^[20] s + 2 ≤ G^[21] s := artin_galois_le_lem_3310 hG s le_rfl (matrix_linear_le_lem_1536 hG s (by norm_num))
    have hγ : Fintype.card (Fin (G^[20] s + 2) → ι) ≤ G^[22] s := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact matrix_linear_le_lem_1186 hG s (L' (hι.trans hs0) (by norm_num)) hn2
    have h_le_hyp_2140 : matrixDetDef_12 ≤ G^[43] s :=
      artin_galois_le_lem_3310 hG s (L' hA1 (by norm_num))
        (artin_galois_le_lem_3310 hG s (artin_galois_le_lem_3310 hG s (L' le_rfl (by norm_num)) le_rfl) (L' hγ (by norm_num)))
    have hβ : Fintype.card ι ^ G^[20] s ≤ G^[21] s := matrix_linear_le_lem_1186 hG s (L' (hι.trans hs0) (by norm_num)) le_rfl
    have hr' : r ≤ G^[21] s := by omega
    have h_le_hyp_7624 : matrixLinearDef_1624 ≤ G^[46] s :=
      artin_galois_le_lem_3310 hG s (artin_galois_le_lem_1806 hG s (L' hr' (by norm_num))
        (artin_galois_le_lem_3310 hG s h_le_hyp_2140 (L' hr' (by norm_num)))) (L' hs0 (by norm_num))
    have h_le_hyp_9830 : G matrixLinearDef_1624 ≤ G^[47] s := by
      rw [Function.iterate_succ_apply']
      exact hG.1 h_le_hyp_7624
    have h_le_hyp_8940 : G s ≤ G^[47] s := L' (by rw [Function.iterate_one]) (by norm_num)
    have hMI : Fintype.card h_eq_hyp_122 ≤ G^[44] s := by
      simp only [h_eq_hyp_122, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      have h_step_hyp_54538 : Fintype.card ν ^ g ≤ G^[1] s := matrix_linear_le_lem_1186 hG s (hν.trans hs0) (hgs.trans hs0)
      have h_ideal_mem_hyp_64 : g * L ≤ G^[41] s := artin_galois_le_lem_1806 hG s (L' (hgs.trans hs0) (by norm_num)) h_le_hyp_1048
      have hcol : Fintype.card ν ^ g * (g * L) ≤ G^[42] s := artin_galois_le_lem_1806 hG s (L' h_step_hyp_54538 (by norm_num)) h_ideal_mem_hyp_64
      exact artin_galois_le_lem_1806 hG s (matrix_linear_le_lem_1186 hG s (L' hβ (by norm_num)) (L' hr' (by norm_num)))
        (matrix_linear_le_lem_1186 hG s hcol (L' hr' (by norm_num)))
    exact artin_galois_le_lem_3310 hG s (artin_galois_le_lem_3310 hG s (artin_galois_le_lem_3310 hG s (artin_galois_le_lem_3310 hG s h_le_hyp_9830 h_le_hyp_8940)
      (L' hMI (by norm_num))) (L' hs0 (by norm_num)))
      (L' (i := 1) (one_le_two.trans (matrix_linear_le_lem_1536 hG s le_rfl)) (by norm_num))
  refine ⟨schemes_curves_prop_lem_1272, h_step_hyp_34124, Nat.dvd_factorial h_step_hyp_34124 (h_le_hyp_10304.trans ?_), fun A _ x hx => ?_⟩
  · calc G g' ≤ G (G^[51] s) := hG.1 h_step_hyp_24042
      _ = G^[52] s := (Function.iterate_succ_apply' G 51 s).symm
      _ ≤ G^[60] s := combinatorics_graph_le_lem_1586 hG s (by norm_num)
  by_contra core_arithmetic_eq_lem_7230
  have witt_subspace_eq_zero_lem_174 : ∀ p : h_eq_hyp_122, x (minor p) = 0 := fun p => by
    by_contra hp
    exact core_arithmetic_eq_lem_7230 ⟨p.1, lin_indep_eq_of_matrix_det_lem_2 x val p.1 p.2 hp⟩
  let h_step_hyp_58870 : matrixLinearDef_4 K (D i) := (N : matrixLinearDef_4 K (D i)) *
    ⟨(algebraMap R K (D i))⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let h_step_hyp_51692 : Option Λ → matrixLinearDef_4 K (D i) := fun o => o.elim h_step_hyp_58870 fun l' => algebraMap R (matrixLinearDef_4 K (D i)) (w l')
  have hwB : (fun o => algebraMap (matrixLinearDef_4 K (D i)) K (h_step_hyp_51692 o)) = mvpolyPolySurjDef (K := K) w (aeval w (H i)) := by
    funext o
    cases o with
    | none =>
      change (N : K) * (algebraMap R K (D i))⁻¹ = (algebraMap R K (aeval w (H i)))⁻¹
      rw [h_ne_zero_hyp_1494]
      field_simp
    | some l' => rfl
  have h_sum_eq_hyp_2 : (schemes_curves_prop_lem_1272 : matrixLinearDef_4 K (D i)) = ∑ p : h_eq_hyp_122, aeval h_step_hyp_51692 (a p) *
      (algebraMap R (matrixLinearDef_4 K (D i)) (aeval w CombinatoricsGraphNs324) ^ (G^[30] s * r) * minor p) := by
    apply FaithfulSMul.algebraMap_injective (matrixLinearDef_4 K (D i)) K
    have := h_step_hyp_45004 ()
    rw [mul_one] at this
    rw [map_natCast, map_sum, this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_142, hwB, h_step_hyp_7498 p]
    rfl
  apply hx
  rw [← map_natCast x, h_sum_eq_hyp_2, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_mul, map_mul, witt_subspace_eq_zero_lem_174 p, mul_zero, mul_zero]

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
