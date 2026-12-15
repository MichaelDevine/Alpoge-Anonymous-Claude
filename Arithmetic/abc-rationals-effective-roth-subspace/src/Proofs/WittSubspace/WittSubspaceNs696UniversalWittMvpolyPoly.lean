import Proofs.MatrixLinear.WittSubspaceNs696DefsWittMvpolyPoly
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Universal
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (m : ℕ)

def wittMvpolyPolyDef_42 {N : ℕ} (b : Fin (N - 1)) :
    WittVector p (MvPolynomial (Fin (N - 1) × ℕ) (CoreArithmeticNs16 K fun _ : ι => m + 1)) :=
  WittVector.mk p fun k => X (b, k)

theorem witt_sum_eq_of_mvpoly_poly_lem {N : ℕ} (y : Fin (N - 1) → Fin N → ι) {S : Type} [CommRing S]
    (ψ : MvPolynomial (Fin (N - 1) × ℕ) (CoreArithmeticNs16 K fun _ : ι => m + 1) →+* S) (e : CoreArithmeticNs16 K (fun _ : ι => m +
        1) →+* S)
    (f : Fin (N - 1) × ℕ → S) (hX : ∀ v, ψ (X v) = f v) (hC : ∀ u, ψ (C u) = e u) (i : Fin N) :
    WittVector.map ψ (mvpolyPolyWittDef_10 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyPolyDef_42 p K m) i) =
      ∑ b, WittVector.mk p (fun k => f (b, k)) * WittVector.map e (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y
          b i)) := by
  simp only [mvpolyPolyWittDef_10, map_sum, map_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · ext k
    simp [wittMvpolyPolyDef_42, WittVector.map_coeff, hX]
  · ext k
    simp [WittVector.map_coeff, hC]

theorem coeff_mem_of_witt_submodule_lem [Infinite K] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : CoreArithmeticNs16 K fun _ : Fin N
    => m + 1)
    (PolynomialRingsNs1822 : Submodule K (CoreArithmeticNs16 K fun _ : ι => m + 1))
    (hNN : ∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (wittDef_18 p K m N y a)
        Q ∈ PolynomialRingsNs1822)
    (α : Fin (N - 1) × ℕ →₀ ℕ) :
    (ev K (fun _ : Fin N => m + 1) (mvpolyPolyWittDef_10 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyPolyDef_42 p K m))
        Q).coeff α ∈ PolynomialRingsNs1822 := by
  set G := ev K (fun _ : Fin N => m + 1) (mvpolyPolyWittDef_10 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyPolyDef_42 p K
      m)) Q with hG
  have hspec : ∀ x : Fin (N - 1) × ℕ → K,
      aeval (R := CoreArithmeticNs16 K fun _ : ι => m + 1) (fun v => C (x v)) G =
        ev K (fun _ : Fin N => m + 1) (wittDef_18 p K m N y fun b => WittVector.mk p fun k => x (b,
            k)) Q := by
    intro x
    have h := witt_eq_lem_238 (K := K)
      ((aeval (R := CoreArithmeticNs16 K fun _ : ι => m + 1) fun v => (C (x v) : CoreArithmeticNs16 K fun _ : ι => m +
          1)).restrictScalars K)
      (mvpolyPolyWittDef_10 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyPolyDef_42 p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have matrix_linear_exists_lem_288 : ArtinGaloisNs1088.map (((aeval (R := CoreArithmeticNs16 K fun _ : ι => m + 1) fun v => (C (x v) : CoreArithmeticNs16 K fun _ : ι =>
        m + 1)).restrictScalars
        K : MvPolynomial (Fin (N - 1) × ℕ) (CoreArithmeticNs16 K fun _ : ι => m + 1) →ₐ[K] CoreArithmeticNs16 K fun _ : ι => m + 1) :
          MvPolynomial (Fin (N - 1) × ℕ) (CoreArithmeticNs16 K fun _ : ι => m + 1) →+* CoreArithmeticNs16 K fun _ : ι => m + 1)
        (mvpolyPolyWittDef_10 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyPolyDef_42 p K m)) =
          wittDef_18 p K m N y fun b => WittVector.mk p fun k => x (b, k) := by
      funext i
      rw [ArtinGaloisNs1088.map, witt_sum_eq_of_mvpoly_poly_lem p K m y _ (RingHom.id _) (fun v => C (x v)) (fun v =>
          by simp)
        (fun u => by simp)]
      simp only [wittDef_18]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1 <;> ext k <;> simp [WittVector.map_coeff]
    rw [hG, h, matrix_linear_exists_lem_288]
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff PolynomialRingsNs1822 (G.coeff α)).1 fun φ hφ => ?_
  rw [Submodule.mem_dualAnnihilator] at hφ
  set H : MvPolynomial (Fin (N - 1) × ℕ) K := ∑ d ∈ G.support, monomial d (φ (G.coeff d)) with hH
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ x, eval x H = φ (aeval (R := CoreArithmeticNs16 K fun _ : ι => m + 1) (fun v => C (x v)) G) := by
    intro x
    rw [hH, map_sum, aeval_def, eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have mvpoly_poly_tot_deg_le_lem_206 : (∏ i ∈ d.support, (C (x i) : CoreArithmeticNs16 K fun _ : ι => m + 1) ^ d i) = C (∏ i ∈ d.support,
        x i ^ d i) := by
      simp [map_prod, map_pow]
    rw [eval_monomial, mvpoly_poly_tot_deg_le_lem_206, Algebra.algebraMap_self, RingHom.id_apply, mul_comm (G.coeff d), ←
        smul_eq_C_mul, map_smul,
      smul_eq_mul, mul_comm]
    rfl
  have h_ne_zero_hyp_280 : H = 0 := MvPolynomial.funext fun x => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hspec, map_zero, hφ _ (hNN _)]
  have hcoeff : H.coeff α = φ (G.coeff α) := by
    rw [hH, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  rw [← hcoeff, h_ne_zero_hyp_280]
  simp

theorem witt_subspace_le_of_supp_lem_12 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : CoreArithmeticNs16 K fun _ : Fin N => m + 1) (γ :
    ℝ)
    (hQ : Q ∈ IsSubmoduleAbsLePred p (fun _ : Fin N => m + 1) K 1 γ) (α : Fin (N - 1) × ℕ →₀ ℕ)
    (hα : α ∈ (ev K (fun _ : Fin N => m + 1) (mvpolyPolyWittDef_10 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyPolyDef_42 p
        K m)) Q).support) :
    (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ) ≤ γ * (p : ℝ) ^ m := by
  have hz : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 (CoreArithmeticNs16 K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2
      : ℕ) : ℤ)) 1 m
      (mvpolyPolyWittDef_10 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyPolyDef_42 p K m) i) := by
    intro i
    unfold mvpolyPolyWittDef_10
    refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun b _ => (WittJetPolynomials.LinearRecurrenceNs54.mul (δ := 0) ?_ ?_).core_arithmetic_eq_lem_216 (add_zero 1)
    · intro j _
      simp only [wittMvpolyPolyDef_42, WittVector.coeff_mk]
      convert WittJetPolynomials.polynomial_rings_mem_lem_580 (R := CoreArithmeticNs16 K fun _ : ι => m + 1)
        (fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) : ℤ)) (b, j) using 2
      push_cast
      ring
    · intro j _
      rw [WittVector.map_coeff, zero_mul]
      exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ _
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem := witt_subspace_mem_of_mono_supp_lem (Q := Q) (K := K) (dep := fun _ : Fin N => m + 1)
    (WittJetPolynomials.mvpolyPolyDef_300 (CoreArithmeticNs16 K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) :
        ℤ)) (WittJetPolynomials.mono_mem_lem_14 _)
    (fun c => by rw [MvPolynomial.algebraMap_apply]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ _) (g := fun _ => 1)
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ m⌋) (fun a ha => by
      have h := (supp_iff_lem_50.1 hQ) a ha
      rw [sum_eq_lem_1924] at h
      simp only [one_mul]
      rw [Int.le_floor]
      push_cast
      calc (∑ l, (absDef_436 p a l : ℝ))
          = (∑ l, (1 : Fin N → ℝ) l * ((absDef_436 p a l : ℝ) * p / (p : ℝ) ^ (m + 1))) * (p : ℝ) ^ m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [Pi.one_apply, one_mul]
            field_simp
            ring
        _ ≤ γ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right h (by positivity))
  have h := (WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 hmem) α hα
  rw [WittJetPolynomials.supp_sum_mem_lem_52] at h
  exact_mod_cast Int.le_floor.1 h
end Universal

section IsDiffOnDiffMatrixEventuallyPred
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ)

def mvpolyPolyDef_1146 (σ : Type) : WittJetPolynomials.FilteredRingGrading (MvPolynomial σ (CoreArithmeticNs16 K fun _ : ι => m + 1)) where
  F x :=
    { carrier := {P | ∀ β, P.coeff β ∈ (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hP hR β => by rw [MvPolynomial.coeff_add]; exact add_mem (hP β) (hR β)
      neg_mem' := fun hP β => by rw [MvPolynomial.coeff_neg]; exact neg_mem (hP β) }
  one := by
    classical
    show ∀ β, _
    intro β
    rw [coeff_one]
    split_ifs
    · exact (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
    · exact zero_mem _
  mul := by
    classical
    intro x y P R hP hR
    show ∀ β, _
    intro β
    rw [coeff_mul]
    exact sum_mem fun d _ => (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).mul (hP _) (hR _)

theorem mono_eq_lem_82 (σ : Type) : Monotone (mvpolyPolyDef_1146 p K ι m σ).F :=
  fun _ _ hxy _ hP β => WittJetPolynomials.mono_mem_lem_14 (R := K) _ hxy (hP β)

theorem witt_subspace_mem_of_mvpoly_poly_lem_96 {N : ℕ} (σ : Type) (c : ℕ)
    (f : Fin (N - 1) × ℕ → MvPolynomial σ (CoreArithmeticNs16 K fun _ : ι => m + 1))
    (hf : ∀ v, f v ∈ (mvpolyPolyDef_1146 p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2)) (α : Fin (N - 1) × ℕ →₀
        ℕ) :
    (α.prod fun v e => f v ^ e) ∈
      (mvpolyPolyDef_1146 p K ι m σ).F ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α
          : ℕ)) := by
  have hK : ∀ r : K, algebraMap K (MvPolynomial σ (CoreArithmeticNs16 K fun _ : ι => m + 1)) r ∈ (mvpolyPolyDef_1146 p K ι
      m σ).F 0 := by
    classical
    intro r β
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ _
    · exact zero_mem _
  have h := WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 (R := K) (mvpolyPolyDef_1146 p K ι m σ) (mono_eq_lem_82 p K ι m σ) hK
    (fun v => (c : ℤ) * (p : ℤ) ^ v.2) f ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p
        ^ v.2) α : ℕ))
    (monomial α (1 : K)) (fun v _ => hf v) (fun a ha => by
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finsupp.weight_apply,
          Finsupp.weight_apply,
        Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun v _ => ?_)
      simp only [nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring)
  rwa [aeval_monomial, map_one, one_mul] at h

theorem witt_subspace_mem_lem_562 {P : CoreArithmeticNs16 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) ≤ γ * (p :
        ℝ) ^ m) :
    P ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 γ := by
  refine supp_iff_lem_50.2 fun μ hμ => ?_
  have h1 := (WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 hP) μ hμ
  rw [WittJetPolynomials.supp_sum_mem_lem_52] at h1
  have h2 := witt_subspace_eq_lem_3468 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ μ
  have hind : (wittSubspaceDef_564 (Finset.univ : Finset ι) : ι → ℝ) = 1 := funext fun l => by simp [wittSubspaceDef_564]
  rw [hind] at h2
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h3 : (Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) Finset.univ) μ : ℝ) ≤ γ * (p : ℝ) ^ m :=
    le_trans (by exact_mod_cast h1) hx
  have h4 : deg_ne_lem p 1 μ * (p : ℝ) ^ (m + 1) ≤ γ * (p : ℝ) ^ (m + 1) := by
    rw [← h2, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 hp.le
  exact le_of_mul_le_mul_right h4 (by positivity)
end IsDiffOnDiffMatrixEventuallyPred

theorem mvpoly_poly_eq_lem_2092 : IsWittSubmodulePrimeMemPred := by
  intro p _ K _ _ ι _ _ N m y Q γ PolynomialRingsNs1822 hQ hNN σ c a ha β
  set f : Fin (N - 1) × ℕ → MvPolynomial σ (CoreArithmeticNs16 K fun _ : ι => m + 1) :=
    fun v => if v.2 ≤ m then (a v.1).coeff v.2 else 0 with hf
  have matrix_linear_mem_lem_1702 : ev K (fun _ : Fin N => m + 1) (mvpolyPolyWittDef_10 p K σ m N y a) Q =
      ev K (fun _ : Fin N => m + 1) (mvpolyPolyWittDef_10 p K σ m N y fun b => WittVector.mk p fun k => f
          (b, k)) Q := by
    refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun i => ?_) Q
    simp only [mvpolyPolyWittDef_10, map_sum, map_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine TruncatedWittVector.ext fun k => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_mk]
    simp only [hf, if_pos (Nat.lt_succ_iff.1 k.2)]
  have hφ : ev K (fun _ : Fin N => m + 1) (mvpolyPolyWittDef_10 p K σ m N y fun b => WittVector.mk p fun k
      => f (b, k)) Q =
      aeval (R := CoreArithmeticNs16 K fun _ : ι => m + 1) f
        (ev K (fun _ : Fin N => m + 1) (mvpolyPolyWittDef_10 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyPolyDef_42 p K m))
            Q) := by
    have h := witt_eq_lem_238 (K := K) ((aeval (R := CoreArithmeticNs16 K fun _ : ι => m + 1) f).restrictScalars K)
      (mvpolyPolyWittDef_10 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyPolyDef_42 p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have matrix_linear_exists_lem_288 : ArtinGaloisNs1088.map (((aeval (R := CoreArithmeticNs16 K fun _ : ι => m + 1) f).restrictScalars K :
        MvPolynomial (Fin (N - 1) × ℕ) (CoreArithmeticNs16 K fun _ : ι => m + 1) →ₐ[K] MvPolynomial σ (CoreArithmeticNs16 K fun _ :
            ι => m + 1)) :
          MvPolynomial (Fin (N - 1) × ℕ) (CoreArithmeticNs16 K fun _ : ι => m + 1) →+* MvPolynomial σ (CoreArithmeticNs16 K fun _ :
              ι => m + 1))
        (mvpolyPolyWittDef_10 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyPolyDef_42 p K m)) =
          mvpolyPolyWittDef_10 p K σ m N y fun b => WittVector.mk p fun k => f (b, k) := by
      funext i
      rw [ArtinGaloisNs1088.map, witt_sum_eq_of_mvpoly_poly_lem p K m y _ C f (fun v => by simp) (fun u => by simp)]
      rfl
    rw [h, matrix_linear_exists_lem_288]
  have h_mem_hyp_1680 : ∀ v, f v ∈ (mvpolyPolyDef_1146 p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2) := by
    intro v β
    simp only [hf]
    split_ifs with core_arithmetic_eq_lem_15176
    · exact ha v.1 v.2 core_arithmetic_eq_lem_15176 β
    · rw [MvPolynomial.coeff_zero]; exact zero_mem _
  rw [matrix_linear_mem_lem_1702, hφ, aeval_def, eval₂_eq, coeff_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  rw [MvPolynomial.algebraMap_eq, coeff_C_mul]
  refine Submodule.mul_mem_mul (coeff_mem_of_witt_submodule_lem p K m y Q PolynomialRingsNs1822 hNN α) ?_
  refine witt_subspace_mem_lem_562 p K ι m (witt_subspace_mem_of_mvpoly_poly_lem_96 p K ι m σ c f h_mem_hyp_1680 α β) ?_
  have hw := witt_subspace_le_of_supp_lem_12 p K m y Q γ hQ α hα
  push_cast
  calc (c : ℝ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ)
      ≤ c * (γ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg c)
    _ = c * γ * (p : ℝ) ^ m := by ring

end ExplicitBounds.WittSubspaceNs696
