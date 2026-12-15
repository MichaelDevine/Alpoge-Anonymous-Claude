import Proofs.CoreArithmetic.CoreArithmeticInjNsInjCoreArithmetic1706

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticInjNs OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 WittSubspaceNs1120 coreArithmeticDef_2886 MatrixLinearNs120)
variable {g r : ℕ}

lemma matrix_zmod_iff_lem_24 {G N : ℕ} {A B : AbelianHeightsNs14 G ℤ} : TensorLiouvilleNs68 N A B ↔
    (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]; rfl
lemma core_arithmetic_exists_lem_532 {G N : ℕ} {a : AbelianHeightsNs14 G ℤ} (h : TensorLiouvilleNs68 N (aᵀ * J (Fin G) ℤ * a) (J (Fin G) ℤ)) (x y : ArtinGaloisFramesNs G) :
    ∃ n, coreArithmeticDef_62 (a *ᵥ x) (a *ᵥ y) = coreArithmeticDef_62 x y + N * n := by
  obtain ⟨C, hC⟩ := matrix_eq_lem_1104.1 h
  refine ⟨x ⬝ᵥ C *ᵥ y, ?_⟩
  rw [coreArithmeticDef_62, coreArithmeticDef_62, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hC, add_mulVec,
    dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
lemma core_arithmetic_exists_lem_1292 {G N : ℕ} {a : AbelianHeightsNs14 G ℤ} (h : TensorLiouvilleNs68 N (aᵀ * J (Fin G) ℤ * a) (J (Fin G) ℤ)) : ∃ a', TensorLiouvilleNs68 N (a * a') 1 := by
  refine ⟨-(J (Fin G) ℤ * aᵀ * J (Fin G) ℤ), ?_⟩
  rw [matrix_zmod_iff_lem_24, map_mul, map_one, mul_eq_one_comm, ← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul,
    ← mul_assoc aᵀ, matrix_zmod_iff_lem_24.1 h, ← map_mul, J_squared, map_neg, map_one, neg_neg]
lemma core_arithmetic_mem_lem_1090 (a : AbelianHeightsNs14 (g + r) ℤ) (c : ArtinGaloisFramesNs g) : pp (a *ᵥ matrix_det_eq_lem c) = artin_galois_mem_lem_1100 a *ᵥ c := by
  ext i
  change ∑ j, a (matrix_linear_eq_lem_9940 g r (.inl i)) j * matrix_det_eq_lem c j = ∑ j, artin_galois_mem_lem_1100 a i j * c j
  rw [← (matrix_linear_eq_lem_9940 g r).sum_comp, Fintype.sum_sum_type]
  simp only [matrix_det_eq_lem, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases i with i | i <;> rcases j with j | j <;> rfl
lemma finrank_exists_lem_42 {κ : Type} {n : ℤ} {x : κ → ℤ} (h : ∀ i, n ∣ x i) : ∃ z, x = n • z := by
  choose z hz using h
  exact ⟨z, funext hz⟩

section
variable {L : ℕ} {a : AbelianHeightsNs14 (g + r) ℤ}
lemma core_arithmetic_dvd_lem_10 (h : MatrixLinearNs16 L a) (x : ArtinGaloisFramesNs (g + r)) : wt (a *ᵥ x) = wt x := by
  ext j
  change a (.inr (Fin.natAdd g j)) ⬝ᵥ x = x (.inr (Fin.natAdd g j))
  rw [(h.2.2 j).1, single_one_dotProduct]
lemma core_arithmetic_dvd_lem_2 (h : MatrixLinearNs16 L a) (j : Fin r) (i : artinGaloisDef_1040 (g + r)) : ((32 * L ^ 2 : ℕ) : ℤ) ∣ (a *ᵥ low ℤ g j - low ℤ g j) i := by
  obtain ⟨a', ha⟩ := core_arithmetic_exists_lem_1292 h.2.1
  obtain ⟨C, hC⟩ := matrix_eq_lem_1104.1 ha
  refine abs_dvd_lem_10 (fun z => ?_) i
  have e : z = a *ᵥ (a' *ᵥ z) - ((32 * L ^ 2 : ℕ) : ℤ) • C *ᵥ z := by
    rw [mulVec_mulVec, hC, add_mulVec, one_mulVec, smul_mulVec, add_sub_cancel_right]
  obtain ⟨n, hn⟩ := core_arithmetic_exists_lem_532 h.2.1 (a' *ᵥ z) (low ℤ g j)
  have t : coreArithmeticDef_62 (a *ᵥ (a' *ᵥ z)) (low ℤ g j) = coreArithmeticDef_62 (a' *ᵥ z) (low ℤ g j) := by
    simp only [artin_galois_eq_lem_1022, core_arithmetic_dvd_lem_10 h, artin_galois_eq_lem_3868, core_arithmetic_eq_zero_lem_834, matrix_linear_eq_zero_lem_186, dotProduct_zero]
  rw [e, matrix_linear_eq_lem_2928, matrix_linear_eq_zero_lem_1376, hn, t, matrix_linear_eq_lem_5892, add_sub_cancel_left]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
lemma core_arithmetic_dvd_lem_34 (h : MatrixLinearNs16 L a) (x : ArtinGaloisFramesNs (g + r)) (i : artinGaloisDef_1040 g) : (16 : ℤ) ∣ pp (a *ᵥ x - x) i := by
  have : a *ᵥ x - x = (a - 1) *ᵥ x := by rw [sub_mulVec, one_mulVec]
  rw [this]
  change (16 : ℤ) ∣ ∑ j, (a - 1) (matrix_linear_eq_lem_9940 g r (.inl i)) j * x j
  refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left ?_ _
  obtain ⟨j | j | j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  · refine dvd_trans (by norm_num) ((h.1 i j).trans (dvd_of_eq ?_))
    simp only [Matrix.sub_apply, one_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
    rcases i with i | i <;> rcases j with j | j <;> rfl
  · refine dvd_trans ⟨2 * L ^ 2, by push_cast; ring⟩ ((core_arithmetic_dvd_lem_2 h j (matrix_linear_eq_lem_9940 g r (.inl i))).trans (dvd_of_eq ?_))
    simp [matrix_linear_iff_lem_246]
  · rw [Matrix.sub_apply, one_apply_ne (by simp), sub_zero]; exact (h.2.2 j).2 i
lemma abs_iff_lem_212 {x : ArtinGaloisFramesNs (g + r)} : MatrixLinearNs2108 L x ↔ ∃ (o : complexAnalyticDef_96 r) (μ : ℤ), |μ| ≤ L ∧ wt x = (4 * μ) • coeffDef_70 o := by
  constructor
  · rintro ⟨a, ⟨o, μ, h1, h2⟩, h3⟩
    refine ⟨o, μ, h1, funext fun j => (h3 j).trans ?_⟩
    have := h2 j
    rw [← abs_exists_lem_424] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]; congr 1; exact_mod_cast this
  · rintro ⟨o, μ, h1, h2⟩
    have e : ∀ j, primeSpectrumIdealPrimeSpectrumDef_10 g (μ • coeffDef_70 o) (.inr (Fin.natAdd g j)) = μ * coeffDef_70 o j := fun j => congrFun (core_arithmetic_eq_lem_21690 (g := g) (μ • coeffDef_70 o)) j
    exact ⟨primeSpectrumIdealPrimeSpectrumDef_10 g (μ • coeffDef_70 o), ⟨o, μ, h1, fun j => by rw [e, ← abs_exists_lem_424]; push_cast; rfl⟩, fun j => by
      rw [e, ← mul_assoc]; exact congrFun h2 j⟩
lemma core_arithmetic_eq_zero_lem_438 {x y : ArtinGaloisFramesNs (g + r)} (h : MatrixLinearNs2108 L x) (e : wt y = wt x) : MatrixLinearNs2108 L y := abs_iff_lem_212.2 (e ▸ abs_iff_lem_212.1 h)
lemma core_arithmetic_eq_lem_8730 {x : ArtinGaloisFramesNs (g + r)} (e : wt x = 0) : MatrixLinearNs2108 L x := abs_iff_lem_212.2 ⟨none, 0, by simp, by simp [e]⟩
lemma core_arithmetic_eq_lem_1682 {F : Type} [Field F] {ζ : ℤ → F} {u : ArtinGaloisFramesNs (g + r) → F} (S : CoreArithmeticNs3798 (2 * L) ζ u) (h : MatrixLinearNs16 L a) (y : ArtinGaloisFramesNs (g + r))
    (c : ArtinGaloisFramesNs g) : u (a *ᵥ (matrix_det_eq_lem ((L : ℤ) • c) + y)) = ζ (coreArithmeticDef_62 (matrix_det_eq_lem ((L : ℤ) • c)) y) * ArtinGaloisNs1126 ζ u (a *ᵥ y) ((L : ℤ) • c) := by
  obtain ⟨C, hC⟩ := matrix_eq_lem_1104.1 h.1
  obtain ⟨n, hn⟩ := core_arithmetic_exists_lem_532 h.2.1 (matrix_det_eq_lem ((L : ℤ) • c)) y
  have p : pp (a *ᵥ matrix_det_eq_lem ((L : ℤ) • c) - matrix_det_eq_lem ((L : ℤ) • c)) = (4 * (2 * L) : ℤ) • (4 : ℤ) • C *ᵥ c := by
    rw [map_sub, core_arithmetic_mem_lem_1090, core_arithmetic_eq_zero_lem_592, hC, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul]; push_cast; module
  have := S.sum_eq_lem_20 (matrix_det_eq_lem ((L : ℤ) • c) + a *ᵥ y) _ p (by rw [map_sub, core_arithmetic_dvd_lem_10 h, sub_self])
  rw [matrix_linear_eq_lem_2212, core_arithmetic_eq_lem_18960, p, matrix_linear_eq_lem_2928, hn] at this
  rw [mulVec_add, ArtinGaloisNs1126, ← mul_assoc, ← S.pure.core_arithmetic_le_lem_4540, matrix_linear_eq_zero_lem_1124 (matrix_det_eq_lem _) (a *ᵥ y)]
  refine Eq.trans (by congr 1; module) (this.trans ?_)
  congr 1
  refine matrix_linear_eq_lem_12598 S.pure (coreArithmeticDef_62 (C *ᵥ c) c + n) ?_
  rw [matrix_linear_eq_lem_5892, matrix_linear_eq_lem_5892, matrix_linear_eq_lem_10496]; push_cast; ring
end

theorem core_arithmetic_eq_lem_20790 (H : IsArtinGaloisLtPred8) : IsValExistsPred10 := by
  intro g r M L c₀ hM hL T hT κ O a b v1 h_inf_place_eq_hyp G ha hb e
  obtain ⟨h_eq_hyp_8952, zmodDef_206⟩ := artin_galois_le_lem_2382 O.valuation (abs_ne_zero_lem_220 _ M) (abs_ne_zero_lem_220 _ L) v1
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k := dvd_trans (by norm_num) hM
  have linear_recurrence_eq_lem_476 : k ≠ 0 := by rintro rfl; simp [hk] at h_eq_hyp_8952
  have h_eq_hyp_7516 : L ≠ 0 := hL.pos.ne'
  have v2 : O.valuation 2 = 1 := (artin_galois_le_lem_2382 O.valuation (by simpa using abs_ne_zero_lem_220 O.valuation 2) (abs_ne_zero_lem_220 _ (2 * k)) (by
    rw [← h_eq_hyp_8952, hk]; congr 1; push_cast; ring)).1
  obtain ⟨S, -⟩ := core_arithmetic_prop_lem_3806 H h_eq_hyp_7516 hT (core_arithmetic_ne_zero_lem_686 G)
  have ga := val_exists_lem_16 H hT hk linear_recurrence_eq_lem_476 v2 G h_eq_hyp_7516
  have hP := artin_galois_ne_zero_lem_136 h_eq_hyp_7516
  generalize matrix_linear_le_lem_562 L c₀ T = u at e S ga ⊢
  generalize coreArithmeticDef_2886 (2 * L) = ζ at S hP
  generalize O.valuation = v at *
  have z := core_arithmetic_eq_lem_13824 v S.pure (by omega)
  have artinGaloisDef_1328 : IsCoprime (L : ℤ) 2 := by obtain ⟨k, hk⟩ := hL; exact ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have combinatoricsGraphDef_634 : IsCoprime (L : ℤ) 4 := by simpa using artinGaloisDef_1328.pow_right (n := 2)
  have h_step_hyp_22272 : IsCoprime (L : ℤ) 16 := by simpa using artinGaloisDef_1328.pow_right (n := 4)
  have polynomial_rings_lt_lem_158 : ∀ x, wt (a *ᵥ x - b *ᵥ x) = 0 := fun x => by rw [map_sub, core_arithmetic_dvd_lem_10 ha, core_arithmetic_dvd_lem_10 hb, sub_self]
  have s1 : ∀ x, MatrixLinearNs2108 L x → ∀ i, (L : ℤ) ∣ pp (a *ᵥ x - b *ᵥ x) i := fun x hx => by
    let ζ' : ℤ → v.valuationSubring := fun n => ⟨ζ n, (z n).le⟩
    let u' : ArtinGaloisFramesNs (g + r) → v.valuationSubring := fun a => ⟨u a, (ga a).1⟩
    have S' : CoreArithmeticNs3798 (2 * L) ζ' u' := CoreArithmeticNs3798.tensorLiouvilleDef_10 v.valuationSubring.subtype Subtype.val_injective S
    let ρ := IsLocalRing.residue v.valuationSubring
    have S'' := S'.map ρ
    refine core_arithmetic_dvd_lem_148 L hL S'' (fun a => ?_) (fun c => ?_) (fun n hn => hP n ?_) (polynomial_rings_lt_lem_158 x) (κ := ρ ⟨κ, h_inf_place_eq_hyp.le⟩) fun c => ?_
    · obtain ⟨m, hm⟩ := (ga a).2
      exact ⟨m, fun c => ((core_arithmetic_eventually_lem_10 v _).1 c).ne hm⟩
    · have : ρ 2 = 0 := by rw [map_ofNat]; exact c
      exact ((core_arithmetic_eventually_lem_10 v _).1 this).ne v2
    · refine core_arithmetic_ne_zero_lem_206 v zmodDef_206 ?_ ((core_arithmetic_eventually_lem_10 v (ζ' _ - 1)).1 (by rw [map_sub, map_one]; exact sub_eq_zero.2 hn))
      rw [← abs_eq_lem_578 S.pure, ← matrix_linear_eq_lem_7680 S.pure n]; congr 1; ring
    · refine mul_left_cancel₀ (matrix_linear_eq_lem_2342 S''.pure (coreArithmeticDef_62 (matrix_det_eq_lem ((L : ℤ) • c)) x)).ne_zero ?_
      rw [mul_left_comm, ← core_arithmetic_eq_lem_1682 S'' ha, ← core_arithmetic_eq_lem_1682 S'' hb, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact (core_arithmetic_eventually_lem_10 v _).2 (e _ (core_arithmetic_eq_zero_lem_438 hx (by simp)))
  have s2 : ∀ x, MatrixLinearNs2108 L x → ∃ n, pp (a *ᵥ x - b *ᵥ x) = (16 * L : ℤ) • n := fun x hx => finrank_exists_lem_42 fun i =>
    h_step_hyp_22272.symm.mul_dvd (by
      have := dvd_sub (core_arithmetic_dvd_lem_34 ha x i) (core_arithmetic_dvd_lem_34 hb x i)
      rwa [← Pi.sub_apply, ← map_sub, sub_sub_sub_cancel_right] at this) (s1 x hx i)
  have witt_subspace_eq_lem_2272 : ∀ x, MatrixLinearNs2108 L x → u (a *ᵥ x) = ζ (coreArithmeticDef_62 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) * u (b *ᵥ x) := fun x hx => by
    obtain ⟨n, hn⟩ := s2 x hx
    rw [← S.sum_eq_lem_20 (b *ᵥ x) ((2 : ℤ) • n) (by rw [hn]; module) (polynomial_rings_lt_lem_158 x), add_sub_cancel]
  have IsMatrixSumEqPred2 : ∀ x y, ∃ n : ℤ, coreArithmeticDef_62 (a *ᵥ x - b *ᵥ x) (b *ᵥ y) = coreArithmeticDef_62 (a *ᵥ y - b *ᵥ y) (b *ᵥ x) -
      coreArithmeticDef_62 (pp (a *ᵥ x - b *ᵥ x)) (pp (a *ᵥ y - b *ᵥ y)) + 32 * L ^ 2 * n := fun x y => by
    obtain ⟨n, hn⟩ := core_arithmetic_exists_lem_532 ha.2.1 x y
    obtain ⟨n', hn'⟩ := core_arithmetic_exists_lem_532 hb.2.1 x y
    have t := artin_galois_eq_lem_1022 (a *ᵥ x - b *ᵥ x) (a *ᵥ y - b *ᵥ y)
    rw [polynomial_rings_lt_lem_158, polynomial_rings_lt_lem_158, zero_dotProduct, dotProduct_zero, sub_zero, add_zero] at t
    refine ⟨n - n', ?_⟩
    rw [← t]
    simp only [matrix_linear_eq_lem_2928, matrix_linear_eq_zero_lem_1376, matrix_linear_eq_zero_lem_1124 (b *ᵥ x) (a *ᵥ y), matrix_linear_eq_zero_lem_1124 (b *ᵥ x) (b *ᵥ y), hn, hn']
    push_cast; ring
  have pr : ∀ x y, wt y = 0 → coreArithmeticDef_62 (a *ᵥ x - b *ᵥ x) (b *ᵥ y) = coreArithmeticDef_62 (pp (a *ᵥ x - b *ᵥ x)) (pp (b *ᵥ y)) := fun x y hy => by
    rw [artin_galois_eq_lem_1022, polynomial_rings_lt_lem_158, core_arithmetic_dvd_lem_10 hb, hy, zero_dotProduct, dotProduct_zero, sub_zero, add_zero]
  have witt_subspace_eq_lem_3180 : ∀ x, MatrixLinearNs2108 L x → v (ζ (coreArithmeticDef_62 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) - κ) < 1 := fun x hx => by
    obtain ⟨m, hm⟩ := (ga (b *ᵥ x)).2
    have hx' : MatrixLinearNs2108 L (x + (2 * L : ℤ) • matrix_det_eq_lem m) := core_arithmetic_eq_zero_lem_438 hx (by rw [map_add, map_smul, core_arithmetic_eq_zero_lem_704, smul_zero, add_zero])
    have := e _ hx'
    obtain ⟨n, hn⟩ := finrank_exists_lem_42 (core_arithmetic_dvd_lem_34 hb (matrix_det_eq_lem m))
    have u1 : v (u (b *ᵥ (x + (2 * L : ℤ) • matrix_det_eq_lem m))) = 1 := by
      have := S.sum_eq_lem_20 (b *ᵥ x + (2 * L : ℤ) • matrix_det_eq_lem m) (d := (2 * L : ℤ) • (b *ᵥ matrix_det_eq_lem m - matrix_det_eq_lem m)) ((4 : ℤ) • n)
        (by rw [map_smul, hn]; module) (by rw [map_smul, map_sub, core_arithmetic_dvd_lem_10 hb, sub_self, smul_zero])
      rw [mulVec_add, mulVec_smul, show b *ᵥ x + (2 * L : ℤ) • b *ᵥ matrix_det_eq_lem m =
        b *ᵥ x + (2 * L : ℤ) • matrix_det_eq_lem m + (2 * L : ℤ) • (b *ᵥ matrix_det_eq_lem m - matrix_det_eq_lem m) by module, this, map_mul, z, hm, one_mul]
    rw [witt_subspace_eq_lem_2272 _ hx', ← sub_mul, map_mul, u1, mul_one] at this
    obtain ⟨n1, h1⟩ := s2 x hx
    obtain ⟨polynomial_rings_not_lem_24, h2⟩ := s2 (matrix_det_eq_lem m) (core_arithmetic_eq_lem_8730 (core_arithmetic_eq_zero_lem_704 m))
    obtain ⟨convexMeasureDef_106, h3⟩ := IsMatrixSumEqPred2 (matrix_det_eq_lem m) x
    have p1 := pr x (matrix_det_eq_lem m) (core_arithmetic_eq_zero_lem_704 m)
    have p2 := pr (matrix_det_eq_lem m) (matrix_det_eq_lem m) (core_arithmetic_eq_zero_lem_704 m)
    rw [h1, matrix_linear_eq_lem_5892] at p1
    rw [h2, matrix_linear_eq_lem_5892] at p2
    rw [p1, h1, h2, matrix_linear_eq_lem_5892, matrix_linear_eq_lem_10496] at h3
    rwa [matrix_linear_eq_lem_12598 S.pure (b := coreArithmeticDef_62 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) (2 * coreArithmeticDef_62 n1 (pp (b *ᵥ matrix_det_eq_lem m)) - 16 * L * coreArithmeticDef_62 polynomial_rings_not_lem_24 n1 + 2 * L * convexMeasureDef_106 +
      2 * L * coreArithmeticDef_62 polynomial_rings_not_lem_24 (pp (b *ᵥ matrix_det_eq_lem m))) (by
        rw [show a *ᵥ (x + (2 * L : ℤ) • matrix_det_eq_lem m) - b *ᵥ (x + (2 * L : ℤ) • matrix_det_eq_lem m) =
          a *ᵥ x - b *ᵥ x + (2 * L : ℤ) • (a *ᵥ matrix_det_eq_lem m - b *ᵥ matrix_det_eq_lem m) by simp only [mulVec_add, mulVec_smul]; module,
          mulVec_add, mulVec_smul]
        simp only [matrix_linear_eq_lem_7984, matrix_linear_eq_lem_2212, matrix_linear_eq_lem_5892, matrix_linear_eq_lem_10496, p1, p2, h3]; ring)] at this
  have h_mem_hyp_2270 : v (κ - 1) < 1 := by
    have := witt_subspace_eq_lem_3180 0 (core_arithmetic_eq_lem_8730 (map_zero _))
    rwa [mulVec_zero (A := b), matrix_linear_eq_zero_lem_186, S.pure.z0, Valuation.map_sub_swap] at this
  have witt_subspace_le_lem_560 : ∀ x, MatrixLinearNs2108 L x → ζ (coreArithmeticDef_62 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) = 1 := fun x hx =>
    core_arithmetic_ne_zero_lem_206 v (n := 2 ^ 5 * L ^ 2) (by push_cast; rw [show (32 : ℂ) = 2 ^ 5 by norm_num]; simp [v2, zmodDef_206])
      (by rw [← abs_eq_lem_578 S.pure, ← matrix_linear_eq_lem_7680 S.pure (coreArithmeticDef_62 (a *ᵥ x - b *ᵥ x) (b *ᵥ x))]; congr 1; push_cast; ring)
      (by rw [← sub_add_sub_cancel _ κ]; exact v.map_add_lt (witt_subspace_eq_lem_3180 x hx) h_mem_hyp_2270)
  refine ⟨?_, fun ⟨n, hn⟩ x hx => ?_⟩
  swap
  · rw [core_arithmetic_ne_zero_lem_206 v (n := (M * L) ^ n) (by push_cast; rw [map_pow, v1, one_pow]) hn h_mem_hyp_2270, witt_subspace_eq_lem_2272 x hx, witt_subspace_le_lem_560 x hx]
  have L1 : |(1 : ℤ)| ≤ L := by rw [abs_one]; omega
  have t1 : ∀ o x, wt x = coeffDef_70 o → ∃ n, pp (a *ᵥ x - b *ᵥ x) = (L : ℤ) • n := fun o x hx => finrank_exists_lem_42 fun i => by
    have := s1 ((4 : ℤ) • x) (abs_iff_lem_212.2 ⟨o, 1, L1, by rw [map_smul, hx, mul_one]⟩) i
    rw [mulVec_smul, mulVec_smul, ← smul_sub, map_smul, Pi.smul_apply, smul_eq_mul] at this
    exact combinatoricsGraphDef_634.dvd_of_dvd_mul_left this
  have t2 : ∀ o x, wt x = coeffDef_70 o → (L : ℤ) ∣ coreArithmeticDef_62 (a *ᵥ x - b *ᵥ x) (b *ᵥ x) := fun o x hx => hP _ (by
    have := witt_subspace_le_lem_560 ((4 : ℤ) • x) (abs_iff_lem_212.2 ⟨o, 1, L1, by rw [map_smul, hx, mul_one]⟩)
    rw [mulVec_smul, mulVec_smul, ← smul_sub, matrix_linear_eq_lem_5892, matrix_linear_eq_lem_10496] at this
    rw [← abs_eq_lem_82 S.pure this (2 * L)]; congr 1; ring)
  have bas : ∀ p : artinGaloisDef_1040 (g + r), wt (Pi.single p 1) = 0 ∨ ∃ j, p = matrix_linear_eq_lem_9940 g r (.inr (.inr j)) ∧
      wt (Pi.single p 1) = Pi.single j 1 := fun p => by
    obtain ⟨p | p | p, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective p
    · exact .inl (by ext j; simp [wt])
    · exact .inl (by ext j; simp [wt])
    · exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
  intro i p
  have col : (a - b) i p = (a *ᵥ Pi.single p 1 - b *ᵥ Pi.single p 1) i := by simp
  rw [col]
  obtain ⟨o, ho⟩ : ∃ o, wt (Pi.single p 1 : ArtinGaloisFramesNs (g + r)) = coeffDef_70 o := by
    rcases bas p with h | ⟨j, -, h⟩
    · exact ⟨none, h⟩
    · obtain ⟨o, e⟩ := core_arithmetic_exists_lem_848 j; exact ⟨o, h.trans e.symm⟩
  obtain ⟨n, hn⟩ := t1 o _ ho
  obtain ⟨i | j | j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  · exact ⟨n i, congrFun hn i⟩
  swap
  · exact ⟨0, (congrFun (polynomial_rings_lt_lem_158 _) j).trans (mul_zero _).symm⟩
  obtain ⟨o', ho'⟩ := core_arithmetic_exists_lem_848 j
  have wittSubspaceDef_1018 : wt (primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o')) = coeffDef_70 o' := core_arithmetic_eq_lem_21690 _
  have lo : (L : ℤ) ∣ coreArithmeticDef_62 (a *ᵥ Pi.single p 1 - b *ᵥ Pi.single p 1) (b *ᵥ primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o')) := by
    by_cases c : wt (Pi.single p 1 : ArtinGaloisFramesNs (g + r)) = coeffDef_70 o'
    · have := t2 o' _ c
      rw [artin_galois_eq_lem_1022, polynomial_rings_lt_lem_158, core_arithmetic_dvd_lem_10 hb, hn, matrix_linear_eq_lem_5892, zero_dotProduct] at this ⊢
      rw [c] at this; rw [wittSubspaceDef_1018]
      exact dvd_add (dvd_mul_right _ _) ((dvd_add_right (dvd_mul_right _ _)).1 this)
    obtain ⟨h_step_hyp_44458, h''⟩ : ∃ h_step_hyp_44458, wt (Pi.single p 1 + primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o')) = coeffDef_70 h_step_hyp_44458 := by
      rw [map_add, wittSubspaceDef_1018]
      rcases bas p with h | ⟨j', -, h⟩
      · exact ⟨o', by rw [h, zero_add]⟩
      · obtain ⟨o, e⟩ := core_arithmetic_exists_lem_406 (i := j') (i' := j) (by rintro rfl; exact c (h.trans ho'.symm))
        exact ⟨o, by rw [h, ho', e]⟩
    obtain ⟨witt_subspace_eq_lem_336, h1⟩ := t2 _ _ h''
    obtain ⟨core_arithmetic_exists_lem_182, h2⟩ := t2 _ _ ho
    obtain ⟨matrix_linear_ne_zero_lem_334, h3⟩ := t2 _ _ wittSubspaceDef_1018
    obtain ⟨core_arithmetic_exists_lem_1208, h4⟩ := IsMatrixSumEqPred2 (primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o')) (Pi.single p 1)
    rw [hn, matrix_linear_eq_lem_10496] at h4
    rw [mulVec_add, mulVec_add, add_sub_add_comm, matrix_linear_eq_lem_7984, matrix_linear_eq_lem_2212, matrix_linear_eq_lem_2212, h2, h3, h4] at h1
    exact artinGaloisDef_1328.dvd_of_dvd_mul_left ⟨witt_subspace_eq_lem_336 - core_arithmetic_exists_lem_182 - matrix_linear_ne_zero_lem_334 + coreArithmeticDef_62 (pp (a *ᵥ primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o') - b *ᵥ primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o'))) n - 32 * L * core_arithmetic_exists_lem_1208,
      by linear_combination h1⟩
  rw [artin_galois_eq_lem_1022, polynomial_rings_lt_lem_158, core_arithmetic_dvd_lem_10 hb, hn, matrix_linear_eq_lem_5892, zero_dotProduct, wittSubspaceDef_1018, ho', dotProduct_single_one, zero_sub] at lo
  exact dvd_neg.1 ((dvd_add_right (dvd_mul_right _ _)).1 lo)

end OptimalSubvarieties.CoreArithmeticInjNs
