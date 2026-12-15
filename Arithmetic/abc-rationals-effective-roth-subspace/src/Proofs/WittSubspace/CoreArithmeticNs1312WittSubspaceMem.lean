import Proofs.ArtinGalois.CoreArithmeticNs1312RenamingWittSubspaceEq
import Proofs.WittSubspace.CoreArithmeticNs1312DivisionPolynomialRingsEq
import Proofs.WittSubspace.CoreArithmeticNs1312PointsWittEq70
import Proofs.WittSubspace.CoreArithmeticNs1312PolynomialRingsEq

section

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1312

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ExplicitBounds.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

private theorem witt_subspace_mem_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [Field K] {ω : ι → ℝ} {a : CombinatoricsGraphNs4 dep} {γ : ℝ} (h : deg_ne_lem p ω a ≤ γ) :
    (monomial a (1 : K) : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω γ :=
  supp_iff_lem_50.2 fun b hb => by rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem witt_subspace_eq_of_supp_lem_14 {p : ℕ} {ι : Type} {dep : ι → ℕ} {ω ω' : ι → ℝ} {a : CombinatoricsGraphNs4 dep}
    (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) : deg_ne_lem p ω a = deg_ne_lem p ω' a := by
  simp only [deg_ne_lem, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v core_arithmetic_eq_lem_15176 => by rw [h v core_arithmetic_eq_lem_15176]

private def wittSubspaceDef_690 {r m : ℕ} (w : ConvexMeasureNs106 (matrixLinearDef_1212 r m)) :
    ConvexMeasureNs106 (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 then 1 else 0, w.1.2), w.2⟩

private theorem witt_subspace_eq_lem_1898 (p : ℕ) {r m : ℕ} (A : CombinatoricsGraphNs4 (matrixLinearDef_1212 r m)) :
    deg_ne_lem p 1 (A.mapDomain wittSubspaceDef_690) = deg_ne_lem p 1 A := by
  simp only [deg_ne_lem, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
  rfl

private def IsMvpolyPolyLePred54 (p r m : ℕ) : CombinatoricsGraphNs4 (matrixLinearDef_1212 r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1),
    Finsupp.single (matrixLinearDef_1126 (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u v j)) ((ex r j - 1) * p ^ m)

private theorem witt_subspace_eq_of_prime_lem_100 (p : ℕ) [Fact p.Prime] (r m : ℕ) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) (AlgClosureLoc6 p) (map (Int.castRingHom _) (Arithmetic2.WittSubspaceNs70.wittSubspaceDef_534 r)) =
      monomial (IsMvpolyPolyLePred54 p r m) 1 := by
  simp only [IsMvpolyPolyLePred54, monomial_sum_one, ← X_pow_eq_monomial, Arithmetic2.WittSubspaceNs70.wittSubspaceDef_534, map_prod, map_pow,
      map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [IsPolynomialRingsExistsPred102, aeval_X, threeSiteGhzOrWittVar, WittVector.coeff_mk, matrixLinearDef_1212, Nat.add_sub_cancel,
    Nat.zero_lt_succ, ↓reduceDIte]
  rw [← pow_mul, mul_comm]
  rfl

private theorem witt_subspace_le_lem_578 (p r m G : ℕ) {R : CombinatoricsGraphNs4 (matrixLinearDef_1212 r m)}
    (hR : ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ ex r j →
      (ex r j - 1) * G * p ^ m ≤ R (matrixLinearDef_1126 (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u v j))) :
    G • IsMvpolyPolyLePred54 p r m ≤ R := by
  intro w
  simp only [Finsupp.smul_apply, smul_eq_mul, IsMvpolyPolyLePred54, Finsupp.finsetSum_apply]
  by_cases hw : ∃ v j, matrixLinearDef_1126 (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u v j) = w
  · obtain ⟨v, j, rfl⟩ := hw
    have hinj : ∀ v' j', matrixLinearDef_1126 (m := m) (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u v' j') = matrixLinearDef_1126
        (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u v j) ↔
        v' = v ∧ j' = j := by
      refine fun v' j' => ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
      simpa [matrixLinearDef_1126] using congrArg (fun w : ConvexMeasureNs106 (matrixLinearDef_1212 r m) => w.1.1) h
    simp only [Finsupp.single_apply, hinj]
    rw [Fintype.sum_eq_single v fun v' core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176],
      Fintype.sum_eq_single j fun j' hj => by simp [hj]]
    simp only [and_self, ↓reduceIte]
    rcases lt_or_ge (ex r j) 2 with he | he
    · simp [show ex r j - 1 = 0 by omega]
    · exact (le_of_eq (by ring)).trans (hR v j he)
  · simp only [not_exists] at hw
    simp [hw]

private theorem witt_subspace_eq_of_prime_supp_lem_2 (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (b : CombinatoricsGraphNs4 (matrixLinearDef_1212 r m))
    (hb : ∀ w ∈ b.support, w.1.1 ∉ ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset
        (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r))) :
    matrixLinearDef_332 p (AlgClosureLoc6 p) r m (monomial b 1) = monomial b 1 := by
  rw [aeval_unique (matrixLinearDef_332 p (AlgClosureLoc6 p) r m), aeval_monomial, monomial_eq, map_one, C_1,
    one_mul, one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  have hy := hb _ hw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact congrArg (· ^ b w) (witt_subspace_eq_of_prime_lem_54 p r m w.1.1 w.1.2 w.2 hy.1 hy.2)

private theorem witt_subspace_eq_of_prime_supp_lem (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (A : CombinatoricsGraphNs4 (matrixLinearDef_1212 r m))
    (hA : ∀ w ∈ A.support, w.1.1 ∈ ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset
        (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r))) :
    ev (AlgClosureLoc6 p) (fun _ : Fin 7 => m + 1) (submoduleDef_218 p (AlgClosureLoc6 p) r m)
      (monomial (A.mapDomain wittSubspaceDef_690) 1) = matrixLinearDef_332 p (AlgClosureLoc6 p) r m (monomial A 1) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    fun _ _ _ => pow_add _ _ _, aeval_unique (matrixLinearDef_332 p (AlgClosureLoc6 p) r m), aeval_monomial, map_one,
    one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  obtain ⟨⟨y, j⟩, hj⟩ := w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA _ hw with rfl | rfl
  · exact congrArg (· ^ A _) (coeff_eq_of_prime_lem_14 p r m j hj).symm
  · exact congrArg (· ^ A _) (coeff_eq_of_prime_lem_8 p r m j hj).symm

private theorem witt_subspace_prop_of_prime_lem_58 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hk : matrixLinearDef_686 r s l m ≤ k) (a : CombinatoricsGraphNs4 (matrixLinearDef_1212 r m))
    (h₁ : deg_ne_lem p 1 a ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * ((2 * Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ))
    (h₂ : deg_ne_lem p (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) a ≤ ((2 * Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m *
        (l + s) : ℕ) : ℝ))
    (ha : WittSubspaceNs324 p r s l m a) :
    matrixLinearDef_332 p (AlgClosureLoc6 p) r m (monomial a 1) ∈
      (Submodule.span (AlgClosureLoc6 p) {mvpolyPolyDef_668 p _ r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred ^ (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l
          - (2 * s + 1)))} ⊔
        submoduleDef_166 p (AlgClosureLoc6 p) r m k) *
          IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 (matrixLinearDef_686 r s l m) := by
  classical
  set D : ℝ := ((2 * Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) with hD
  set G := Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l - (2 * s + 1))
  set A := a.filter
      fun w => w.1.1 ∈ ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r))
  set R := a.filter
      fun w => w.1.1 ∉ ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r))
  have hAs : ∀ w ∈ A.support, w.1.1 ∈ ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset
      (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) := fun w hw =>
    by_contra fun h => Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ h)
  have hRs : ∀ w ∈ R.support, w.1.1 ∉ ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset
      (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) := fun w hw h =>
    Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ (not_not.2 h))
  have h_step_hyp_11562 : A + R = a := Finsupp.filter_add_filter_not a _
  have matrix_linear_le_lem_796 : ∀ y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r, (0 : ℝ) ≤ (1 : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ) y := fun _ => zero_le_one
  have hAa : deg_ne_lem p (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) a = deg_ne_lem p 1 A := by
    have h_step_hyp_14068 : deg_ne_lem p (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) R = 0 := by
      rw [witt_subspace_eq_of_supp_lem_14 (ω' := 0) fun w hw => by simp [wittSubspaceDef_564, hRs w hw]]
      simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
    rw [← h_step_hyp_11562, witt_subspace_le_lem_1044, h_step_hyp_14068, add_zero, witt_subspace_eq_of_supp_lem_14 (ω' := 1) fun w hw => by simp [wittSubspaceDef_564, hAs w hw]]
  have hAD : deg_ne_lem p 1 A ≤ D := hAa ▸ h₂
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 A + deg_ne_lem p 1 R ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * D := by rwa [← witt_subspace_le_lem_1044, h_step_hyp_11562]
  have h_ne_zero_hyp_1368 := witt_subspace_le_lem_98 (p := p) matrix_linear_le_lem_796 A
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have h_step_hyp_51420 : (r : ℝ) + 2 ≤ 6 * r ^ 4 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [pow_le_pow_left₀ zero_le_two this 3]
  have h_le_hyp_5516 : (matrixLinearDef_686 r s l m : ℝ) = 18 * r ^ 4 * D := by
    rw [hD, matrixLinearDef_686]; push_cast; ring
  have h_le_hyp_916 : 18 * (r : ℝ) ^ 4 * D ≤ k := h_le_hyp_5516 ▸ (by exact_mod_cast hk)
  have h_eq_hyp_7178 : D ≤ 18 * (r : ℝ) ^ 4 * D := by nlinarith
  have hsplit : matrixLinearDef_332 p (AlgClosureLoc6 p) r m (monomial a 1) =
      matrixLinearDef_332 p (AlgClosureLoc6 p) r m (monomial A 1) * monomial R 1 := by
    rw [← h_step_hyp_11562, ← witt_subspace_eq_of_prime_supp_lem_2 p r m R hRs, ← map_mul, monomial_mul_monomial,
      one_mul]
  have h_mem_hyp_2284 : matrixLinearDef_332 p (AlgClosureLoc6 p) r m (monomial A 1) ∈
      IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) (AlgClosureLoc6 p) 1 (6 * r ^ 4 * deg_ne_lem p 1 A) :=
    witt_subspace_mem_of_prime_lem_10 p r m hr _ _ (witt_subspace_mem_of_prime_lem_2 le_rfl)
  rcases ha with hz | hz
  ·
    have hI : matrixLinearDef_332 p (AlgClosureLoc6 p) r m (monomial A 1) ∈ submoduleDef_166 p (AlgClosureLoc6 p) r m k := by
      rw [← witt_subspace_eq_of_prime_supp_lem p r m A hAs, submoduleDef_166, Arithmetic2.submoduleAbsDef_20]
      refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨supp_iff_lem_72.2 fun b hb => ?_,
        witt_subspace_mem_of_prime_lem_2 ?_⟩)
      · rw [Finset.mem_singleton.1 (support_monomial_subset hb), witt_subspace_eq_lem_1898,
          ← hAa]
        exact hz
      · rw [witt_subspace_eq_lem_1898]
        linarith
    rw [hsplit]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right hI) (witt_subspace_mem_of_prime_lem_2 ?_)
    rw [h_le_hyp_5516]
    nlinarith [mul_nonneg (sub_nonneg.2 h_step_hyp_51420) hD0]
  ·
    set E := IsMvpolyPolyLePred54 p r m
    set ψ := mvpolyPolyDef_668 p (AlgClosureLoc6 p) r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred
    have hle : G • E ≤ R := witt_subspace_le_lem_578 p r m G fun v j he =>
      (hz v j he).trans_eq (Finsupp.filter_apply_pos _ _ (by simp [matrixLinearDef_1126])).symm
    set R' := R - G • E
    have hR' : G • E + R' = R := add_tsub_cancel_of_le hle
    have h_step_hyp_4904 := witt_subspace_le_lem_98 (p := p) matrix_linear_le_lem_796 E
    have h_eq_hyp_4678 : (G : ℝ) * deg_ne_lem p 1 E + deg_ne_lem p 1 R' = deg_ne_lem p 1 R := by
      rw [← hR', witt_subspace_le_lem_1044]
      simp only [deg_ne_lem, map_nsmul, nsmul_eq_mul]
    have schemes_curves_mem_lem_272 : 1 ≤ k := by
      refine le_trans (Nat.pos_of_ne_zero ?_) hk
      unfold matrixLinearDef_686 Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090
      have : 0 < l + s := by omega
      positivity
    have hrel : ψ - monomial E 1 ∈ submoduleDef_166 p (AlgClosureLoc6 p) r m k := by
      have := artin_galois_mem_of_prime_lem_2 p r m k 6 schemes_curves_mem_lem_272
      rw [show Arithmetic2.WittSubspaceNs70.rel r 6 = X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred - Arithmetic2.WittSubspaceNs70.wittSubspaceDef_534 r from rfl, map_sub,
          map_X, map_sub, witt_subspace_eq_of_prime_lem_100] at this
      exact this
    have hψ : ψ ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) (AlgClosureLoc6 p) 1 1 := by
      simpa [ψ, mvpolyPolyDef_668] using witt_subspace_mem_of_mvpoly_poly_lem_120 (p := p) (dep := matrixLinearDef_1212 r m)
        (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (AlgClosureLoc6 p) (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r))
    have h_step_hyp_24088 : (monomial R (1 : AlgClosureLoc6 p)) = monomial E 1 ^ G * monomial R' 1 := by
      rw [monomial_pow, one_pow, monomial_mul_monomial, one_mul, hR']
    set S := ∑ i ∈ Finset.range G, ψ ^ i * monomial E 1 ^ (G - 1 - i)
    have h_eq_hyp_9550 : S * (ψ - monomial E 1) = ψ ^ G - monomial E 1 ^ G := geom_sum₂_mul _ _ _
    have hS : S ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) (AlgClosureLoc6 p) 1 (G + G * deg_ne_lem p 1 E) := by
      refine Submodule.sum_mem _ fun i hi => witt_subspace_mem_lem_182
        (witt_subspace_mem_lem_190 (abs_mem_lem_232 hψ i) (abs_mem_lem_232 (witt_subspace_mem_of_prime_lem_2 le_rfl) _)) ?_
      have h₁ : (i : ℝ) ≤ G := by exact_mod_cast (Finset.mem_range.1 hi).le
      have h₂ : ((G - 1 - i : ℕ) : ℝ) ≤ G := by exact_mod_cast by omega
      nlinarith
    set c := matrixLinearDef_332 p (AlgClosureLoc6 p) r m (monomial A 1) * monomial R' 1
    have hc : c ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) (AlgClosureLoc6 p) 1 (6 * r ^ 4 * deg_ne_lem p 1 A + deg_ne_lem p 1 R') :=
      witt_subspace_mem_lem_190 h_mem_hyp_2284 (witt_subspace_mem_of_prime_lem_2 le_rfl)
    have h_le_hyp_5934 : (G : ℝ) ≤ D := by
      rw [hD]
      exact_mod_cast (Nat.mul_le_mul_left (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m)
          (by omega : l - (2 * s + 1) ≤ 2 * (l + s))).trans
        (by ring_nf; rfl)
    have heq : matrixLinearDef_332 p (AlgClosureLoc6 p) r m (monomial a 1) =
        ψ ^ G * c - (ψ - monomial E 1) * (S * c) := by
      rw [hsplit, h_step_hyp_24088]
      linear_combination c * h_eq_hyp_9550
    rw [heq, h_le_hyp_5516]
    have h_le_hyp_15290 := mul_nonneg (sub_nonneg.2 hAD) (by linarith : (0 : ℝ) ≤ 6 * r ^ 4 - 1)
    have h_finrank_le_hyp_54 := mul_nonneg (sub_nonneg.2 h_step_hyp_51420) hD0
    have hGE := mul_nonneg (Nat.cast_nonneg G) h_step_hyp_4904
    refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) (witt_subspace_mem_lem_182 hc ?_))
      (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hS hc) ?_))
    · nlinarith
    · nlinarith

theorem witt_subspace_prop_of_prime_lem_8 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ)
    (P : CoreArithmeticNs16 (AlgClosureLoc6 p) (primeDef_54 2 (m + 1))) (ArtinGaloisNs1088 : CoreArithmeticNs16 (AlgClosureLoc6 p) (matrixLinearDef_1212 r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : matrixLinearDef_686 r s l m ≤ k)
    (hP : P ∈ TensorLiouvilleNs122 p (AlgClosureLoc6 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s)
    (hE : ev (p := p) (AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (matrixLinearDef_1490 p (AlgClosureLoc6 p) r m) P =
      (mvpolyPolyDef_668 p _ r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * mvpolyPolyDef_668 p _ r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44) ^ matrixLinearDef_1140
          r s l m * ArtinGaloisNs1088) :
    ArtinGaloisNs1088 ∈ (Submodule.span (AlgClosureLoc6 p) {mvpolyPolyDef_668 p _ r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred ^ (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m *
        (l - (2 * s + 1)))} ⊔
        submoduleDef_166 p (AlgClosureLoc6 p) r m k) *
      IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 (matrixLinearDef_686 r s l m) := by
  obtain ⟨h_step_hyp_42750, h_exp_le_hyp_114, h₁, h₂, h₃, h₄, h₅⟩ := witt_subspace_prop_of_prime_lem_70 p r s l m P hr hl hp hP
  obtain rfl := witt_subspace_eq_of_prime_lem_84 p r m _ ArtinGaloisNs1088 h_step_hyp_42750 (hE.symm.trans h_exp_le_hyp_114)
  obtain ⟨hd, h_step_hyp_59926⟩ := witt_subspace_prop_of_prime_lem_46 p r s l m ArtinGaloisNs1088 hr hl h₁ h₂ h₃ h₄ h₅
  obtain ⟨hs, hsab⟩ := witt_subspace_mem_of_prime_lem_34 p r m hr _ _ ArtinGaloisNs1088 (Nat.cast_nonneg _) hd h_step_hyp_59926
  have IsConvexMeasureExistsPred82 := witt_subspace_prop_of_prime_lem_4 p r s l m P ArtinGaloisNs1088 hr hl hp hP hE
  rw [← witt_subspace_eq_of_prime_lem_126 p r m ArtinGaloisNs1088, (core_arithmetic_eq_lem_8322 p (AlgClosureLoc6 p) r m ArtinGaloisNs1088).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [show ∀ c : AlgClosureLoc6 p, monomial a c = c • monomial a 1 from fun c => by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  refine Submodule.smul_mem _ _ (witt_subspace_prop_of_prime_lem_58 p r s l m k hr hl hk a ?_
    (supp_iff_lem_50.1 hsab a ha) (IsConvexMeasureExistsPred82 a ha))
  have := supp_iff_lem_50.1 hs a ha
  push_cast at this ⊢
  linarith

end ExplicitBounds.CoreArithmeticNs1312
