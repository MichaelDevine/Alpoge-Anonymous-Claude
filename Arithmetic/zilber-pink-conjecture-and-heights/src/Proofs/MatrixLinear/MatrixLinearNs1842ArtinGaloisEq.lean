import Proofs.MatrixLinear.MatrixLinearNs1842MatrixEq460
import Proofs.ArtinGalois.MatrixLinearNs1842ArtinGalois2656

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372 NumberField
variable {g r : ℕ}

lemma artin_galois_eq_lem_1958 {κ : Type} {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) : IsMvpolyPolyCoeffNeZeroPred y = IsMvpolyPolyCoeffNeZeroPred x := by
  obtain ⟨s, s0, rfl⟩ := h
  ext k; simp [IsMvpolyPolyCoeffNeZeroPred, mul_div_mul_left _ _ s0]
lemma artin_galois_iff_lem_850 {κ : Type} {x y : κ → ℂ} (hx : x ≠ 0) (h : IsMvpolyPolyCoeffNeZeroPred y = IsMvpolyPolyCoeffNeZeroPred x) : ConvexMeasureNs1122 x y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have hj : x j ≠ 0 := hj
  have yj : y j ≠ 0 := fun c => by simpa [IsMvpolyPolyCoeffNeZeroPred, c, hj] using congrFun h (j, j)
  refine ⟨y j / x j, div_ne_zero yj hj, funext fun i => ?_⟩
  have : y i / y j = x i / x j := congrFun h (i, j)
  rw [div_eq_iff yj] at this
  rw [Pi.smul_apply, smul_eq_mul, this]; ring
lemma matrix_linear_eq_lem_8806 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ} {p p' : A} (h : F.ArtinGaloisNs4 X θ σ p p') :
    IsMvpolyPolyCoeffNeZeroPred (θ p') = fun i => σ (IsMvpolyPolyCoeffNeZeroPred (θ p) i) := by
  rw [artin_galois_eq_lem_1958 h.2.2]; ext i; simp [IsMvpolyPolyCoeffNeZeroPred]
lemma matrix_linear_prop_lem_1206 {M : ℕ} {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) {σ : ℂ ≃+* ℂ} {T T' : ArtinGaloisNs1088 (g + r)}
    (h : F.ArtinGaloisNs4 (absDef_574 g r) (OptimalSubvarieties.co M) σ T T') : F.ArtinGaloisNs4 (absDef_574 g r) D.θ σ T T' := by
  obtain ⟨h1, h2, s, s0, e⟩ := h
  obtain ⟨j, -⟩ := Function.ne_iff.1 (D.matrix_linear_ne_zero_of_matrix_lem_2 h1)
  refine ⟨h1, h2, s ^ (D.α j).degree, pow_ne_zero _ s0, funext fun i => ?_⟩
  rw [(D.hom j i).1]
  simp only [TensorLiouvilleNs16.θ, prod_eq_lem_2, e, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_prod, map_pow, Finsupp.degree_apply]
lemma matrix_linear_ne_zero_lem_36 {M : ℕ} (h : 0 < M) : ex (1 / (2 * M ^ 2)) = MatrixLinearNs1842.hasDerivDef_8 M ^ (4 : ℤ) := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [MatrixLinearNs1842.hasDerivDef_8, ← MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_ne_zero_lem_124]; congr 1; push_cast; field_simp; norm_num

def mvpoly_poly_tot_deg_eq_lem_16 (S : ArtinGaloisNs1088 r) (o : complexAnalyticDef_96 r) : ℂ := (fun j => (suppCoeffDef o j : ℂ)) ⬝ᵥ S *ᵥ fun j => (suppCoeffDef o j : ℂ)
lemma matrix_linear_eq_lem_5078 (S : MatrixLinearNs1734 r ℚ) (m : CombinatoricsGraphNs978 r) : mvpoly_poly_tot_deg_eq_lem_16 (S.map (Rat.cast : ℚ → ℂ)) (some m) = injDef_100 S m := by
  simp only [mvpoly_poly_tot_deg_eq_lem_16, injDef_100, suppCoeffDef, Option.elim, dotProduct, mulVec, map_apply]; push_cast; rfl
lemma matrix_linear_eq_lem_4482 (S S' : ArtinGaloisNs1088 r) (o : complexAnalyticDef_96 r) : mvpoly_poly_tot_deg_eq_lem_16 (S + S') o = mvpoly_poly_tot_deg_eq_lem_16 S o + mvpoly_poly_tot_deg_eq_lem_16 S' o := by simp [mvpoly_poly_tot_deg_eq_lem_16, add_mulVec]
lemma matrix_linear_eq_zero_lem_1112 (c : ℂ) (S : ArtinGaloisNs1088 r) (o : complexAnalyticDef_96 r) : mvpoly_poly_tot_deg_eq_lem_16 (c • S) o = c * mvpoly_poly_tot_deg_eq_lem_16 S o := by simp [mvpoly_poly_tot_deg_eq_lem_16, smul_mulVec]
lemma matrix_linear_eq_zero_lem_480 (S : ArtinGaloisNs1088 r) : mvpoly_poly_tot_deg_eq_lem_16 S none = 0 := by simp [mvpoly_poly_tot_deg_eq_lem_16, suppCoeffDef, dotProduct]
lemma matrix_linear_eq_lem_11548 (l : coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (M : ℕ) {𝔲 : Sub r} (hu : PolynomialRingsNs2078 𝔲) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {S : ArtinGaloisNs1088 r}
    (hS : S ∈ submoduleMatrixSubmoduleDef ℂ 𝔲) (k : tensorLiouvilleDef_74 g r M) : OptimalSubvarieties.co M (T + IsMatrixCoeffMatrixEqZeroPred g S) k = OptimalSubvarieties.co M T k * ex (mvpoly_poly_tot_deg_eq_lem_16 S k.1 / 2) := by
  have IsMatrixSumEqPred2 : S.IsSymm := by
    induction hS using Submodule.span_induction with
    | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (hu A hA).map _
    | zero => exact isSymm_zero
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.smul c
  obtain ⟨-, s, -, e⟩ := (l.val_fld_1226 g r).1 T hT
  obtain ⟨m, e1, e2, matrix_linear_eq_lem_9940, -⟩ := (l.val_fld_1226 g r).2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T) _ (s.add IsMatrixSumEqPred2)
  rw [e S, (((mvpoly_poly_eq_lem_1986 g r).1 _ m).2.2.2 M k).1, (((mvpoly_poly_eq_lem_1986 g r).1 _ hT).2.2.2 M k).1, e1, e2, matrix_linear_eq_lem_9940, mul_assoc, ← MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_10166]
  congr 2
  rw [← add_div]; exact congrArg (· / 2) (matrix_linear_eq_lem_4482 _ _ _)
lemma inj_tot_deg_eq_lem {S : MatrixLinearNs1734 r ℚ} (h : S.IsSymm) (z : ∀ m, injDef_100 S m = 0) : S = 0 := by
  have d : ∀ i, S i i = 0 := fun i => by
    have := z ⟨(i, i), le_rfl⟩
    simpa [injDef_100, dotProduct, mulVec] using this
  have o : ∀ i j, i < j → S i j = 0 := fun i j mvpolyPolyAbsDef_78 => by
    have := z ⟨(i, j), mvpolyPolyAbsDef_78.le⟩
    have e : (fun k => if k = i ∨ k = j then (1 : ℚ) else 0) = Pi.single i 1 + Pi.single j 1 := by
      ext k
      by_cases a : k = i
      · subst a; simp [Pi.single_apply, mvpolyPolyAbsDef_78.ne]
      · by_cases b : k = j
        · subst b; simp [Pi.single_apply, a]
        · simp [Pi.single_apply, a, b]
    simp only [injDef_100, e, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, col_apply, d,
      Pi.add_apply, h.apply i j] at this
    linarith
  ext i j
  rcases lt_trichotomy i j with c | rfl | c
  exacts [o i j c, d i, (h.apply j i).trans (o j i c)]
lemma bij_eq_lem_32 {𝔲 : Sub r} (hu : PolynomialRingsNs2078 𝔲) : ∃ s : Finset (CombinatoricsGraphNs978 r), Function.Bijective fun (S : 𝔲) (m : s) => injDef_100 S.1 m.1 := by
  classical
  let f : CombinatoricsGraphNs978 r → Module.Dual ℚ 𝔲 := fun m =>
    { toFun := fun S => injDef_100 S.1 m
      map_add' := fun a b => by simp [injDef_100, add_mulVec]
      map_smul' := fun c a => by simp [injDef_100, smul_mulVec] }
  obtain ⟨κ, a, polynomial_rings_eq_lem_3548, sp, li⟩ := exists_linearIndependent' ℚ f
  have : Fintype κ := Fintype.ofInjective a polynomial_rings_eq_lem_3548
  let s := Finset.univ.image a
  let Φ : 𝔲 →ₗ[ℚ] s → ℚ := LinearMap.pi fun m => f m.1
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun S h => Subtype.ext (inj_tot_deg_eq_lem (hu _ S.2) fun m => by
    have : Submodule.span ℚ (Set.range (f ∘ a)) ≤ LinearMap.ker (Module.Dual.eval ℚ 𝔲 S) := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩; exact congrFun h ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    rw [sp] at this
    exact this (Submodule.subset_span (Set.mem_range_self m)))
  refine ⟨s, inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ)
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) ?_)).1 inj⟩
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_image_of_injective _ polynomial_rings_eq_lem_3548, ← Subspace.dual_finrank_eq]
  exact li.fintype_card_le_finrank

theorem artin_galois_exists_lem_154 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hg : CoreArithmeticNs3170 g M c 𝒯)
    {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) : ∃ n : ℕ, ∀ p ∈ absDef_574 g r, ∃ T ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p, MatrixLinearNs1586 M 𝔲 T ∧
      ∀ (k : AlgClosureLoc10) [NumberField k], MatrixLinearNs1842.hasDerivDef_8 M ∈ k → (∀ i, IsMvpolyPolyCoeffNeZeroPred (D.θ T) i ∈ k) →
        (∀ i, IsAlgebraic ℚ (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) i)) ∧ (CoreArithmeticNs3204 k (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T))).ncard ≤ n := by
  classical
  have hu : PolynomialRingsNs2078 𝔲 := D.symm
  have coreArithmeticDef_2492 := b.val_fld_5832 g r M c 𝒯 hg
  obtain ⟨s, hs⟩ := bij_eq_lem_32 hu
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  have exp : ∀ S ∈ submoduleMatrixSubmoduleDef ℂ 𝔲, ∀ m', mvpoly_poly_tot_deg_eq_lem_16 S (some m') = ∑ m : s, mvpoly_poly_tot_deg_eq_lem_16 S (some m.1) * injDef_100 (e m).1 m' := fun S hS m' => by
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have lin : ∀ m', injDef_100 (∑ m : s, injDef_100 A m.1 • e m).1 m' = ∑ m : s, injDef_100 A m.1 * injDef_100 (e m).1 m' := fun m' => by
        simp [injDef_100, sum_mulVec, dotProduct_sum, smul_mulVec]
      have : (⟨A, hA⟩ : 𝔲) = ∑ m : s, injDef_100 A m.1 • e m := hs.1 (funext fun m => by
        simp only [lin, show ∀ a : s, injDef_100 (e a).1 m.1 = (Pi.single a 1 : s → ℚ) m from fun a => congrFun (he a) m]
        simp [Pi.single_apply])
      simp only [matrix_linear_eq_lem_5078]
      rw [← this] at lin
      exact_mod_cast lin m'
    | zero => simp [mvpoly_poly_tot_deg_eq_lem_16]
    | add x y _ _ a b => simp only [matrix_linear_eq_lem_4482, add_mul, Finset.sum_add_distrib, ← a, ← b]
    | smul c x _ a => simp only [matrix_linear_eq_zero_lem_1112, mul_assoc, ← Finset.mul_sum, ← a]
  let q : ℕ := ∏ x : s × CombinatoricsGraphNs978 r, (injDef_100 (e x.1).1 x.2).den
  have q0 : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  let Ω := Fintype.piFinset fun _ : complexAnalyticDef_96 r => Polynomial.nthRootsFinset q (1 : ℂ)
  refine ⟨Ω.card, fun p hp => ?_⟩
  choose cc hc using (coreArithmeticDef_2492.off p hp).2
  let t : s → ℂ := fun m => Complex.log (OptimalSubvarieties.co M p (none, cc none) / OptimalSubvarieties.co M p (some m.1, cc (some m.1))) / (Real.pi * I)
  let S : ArtinGaloisNs1088 r := ∑ m : s, t m • (e m).1.map (Rat.cast : ℚ → ℂ)
  have hS : S ∈ submoduleMatrixSubmoduleDef ℂ 𝔲 := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e m).2, rfl⟩)
  have W : ∀ T ∈ absDef_574 g r, OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T = _ := fun T h => (((l.val_fld_3830 g r).2.2 T h).2.2.2.2.2 𝔲 hu).2.2.2
  have matrix_linear_ne_zero_lem_350 : p + IsMatrixCoeffMatrixEqZeroPred g S ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p := W p hp ▸ ⟨S, hS, rfl⟩
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have artin_galois_iff_lem_64 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have n0 : OptimalSubvarieties.co M (p + IsMatrixCoeffMatrixEqZeroPred g S) (none, cc none) ≠ 0 := by
    rw [matrix_linear_eq_lem_11548 l b.hB1 M hu hp hS, matrix_linear_eq_zero_lem_480, x0, mul_one]; exact hc none
  have n1 : ∀ m ∈ s, OptimalSubvarieties.co M (p + IsMatrixCoeffMatrixEqZeroPred g S) (some m, cc (some m)) = OptimalSubvarieties.co M (p + IsMatrixCoeffMatrixEqZeroPred g S) (none, cc none) := fun m hm => by
    have : mvpoly_poly_tot_deg_eq_lem_16 S (some m) = t ⟨m, hm⟩ := by
      have : mvpoly_poly_tot_deg_eq_lem_16 S (some m) = ∑ a : s, t a * mvpoly_poly_tot_deg_eq_lem_16 ((e a).1.map (Rat.cast : ℚ → ℂ)) (some m) := by
        simp [S, mvpoly_poly_tot_deg_eq_lem_16, sum_mulVec, dotProduct_sum, smul_mulVec]
      simp only [this, matrix_linear_eq_lem_5078, show ∀ a : s, injDef_100 (e a).1 m = (Pi.single a 1 : s → ℚ) ⟨m, hm⟩ from fun a => congrFun (he a) ⟨m, hm⟩]
      simp [Pi.single_apply, apply_ite]
    rw [matrix_linear_eq_lem_11548 l b.hB1 M hu hp hS, matrix_linear_eq_lem_11548 l b.hB1 M hu hp hS, matrix_linear_eq_zero_lem_480, x0, mul_one, this, ex,
      show 2 * Real.pi * I * (t ⟨m, hm⟩ / 2) = t ⟨m, hm⟩ * (Real.pi * I) by ring, div_mul_cancel₀ _ artin_galois_iff_lem_64,
      Complex.exp_log (div_ne_zero (hc _) (hc _)), mul_div_cancel₀ _ (hc _)]
  refine ⟨_, matrix_linear_ne_zero_lem_350, ⟨s, cc, hs, n0, n1⟩, fun k _ hz hk => ?_⟩
  have hT := matrix_linear_ne_zero_lem_350.1
  generalize p + IsMatrixCoeffMatrixEqZeroPred g S = T at n0 n1 hk hT ⊢
  have sub : CoreArithmeticNs3204 k (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) ⊆ (fun ω : complexAnalyticDef_96 r → ℂ => IsMvpolyPolyCoeffNeZeroPred fun i : tensorLiouvilleDef_74 g r M => OptimalSubvarieties.co M T i * ω i.1) '' Ω := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨T', -, -, val_lt_lem_128⟩ := b.val_fld_656 g r M hg.polynomial_rings_prop_lem_952.1 hg.galois_mem_lem_4 σ (hσ _ (by rw [MatrixLinearNs2372.hasDerivDef_8, matrix_linear_ne_zero_lem_36 hg.polynomial_rings_prop_lem_952.1]; exact zpow_mem hz _)) T hT
    obtain ⟨γ, hγ, T₁, h1, e1⟩ := (D.sep T hT T' val_lt_lem_128.2.1).1 (artin_galois_iff_lem_850 (D.matrix_linear_ne_zero_of_matrix_lem_2 hT)
      ((matrix_linear_eq_lem_8806 (matrix_linear_prop_lem_1206 D val_lt_lem_128)).trans (funext fun i => hσ _ (hk i))))
    have e2 := matrix_linear_eq_lem_8806 val_lt_lem_128
    rw [e1, artin_galois_eq_lem_1958 (((coreArithmeticDef_2492.mem γ).1 hγ).2 T₁ h1.1)] at e2
    obtain ⟨S', hS', rfl⟩ := W T hT ▸ h1
    rw [funext (matrix_linear_eq_lem_11548 l b.hB1 M hu hT hS')] at e2
    refine ⟨fun o => ex (mvpoly_poly_tot_deg_eq_lem_16 S' o / 2), Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => ?_), e2⟩
    rw [Polynomial.mem_nthRootsFinset q0]
    rcases o with _ | m'
    · rw [matrix_linear_eq_zero_lem_480, x0, one_pow]
    have : ∀ m : s, ∃ z : ℤ, q * (mvpoly_poly_tot_deg_eq_lem_16 S' (some m.1) * injDef_100 (e m).1 m') = 2 * z := fun m => by
      have h := congrFun e2 ((some m.1, cc (some m.1)), (none, cc none))
      simp only [IsMvpolyPolyCoeffNeZeroPred, n1 _ m.2, matrix_linear_eq_zero_lem_480, x0, mul_one, div_self n0, map_one, mul_div_cancel_left₀ _ n0] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      obtain ⟨w, hw⟩ : (injDef_100 (e m).1 m').den ∣ q := Finset.dvd_prod_of_mem (fun x : s × CombinatoricsGraphNs978 r => (injDef_100 (e x.1).1 x.2).den)
        (Finset.mem_univ (m, m'))
      have a : mvpoly_poly_tot_deg_eq_lem_16 S' (some m.1) = 2 * n := mul_left_cancel₀ artin_galois_iff_lem_64 (by linear_combination hn)
      have d : ((injDef_100 (e m).1 m' : ℚ) : ℂ) * (injDef_100 (e m).1 m').den = (injDef_100 (e m).1 m').num := by
        exact_mod_cast Rat.mul_den_eq_num (injDef_100 (e m).1 m')
      exact ⟨n * w * (injDef_100 (e m).1 m').num, by rw [a, hw]; push_cast; linear_combination 2 * n * w * d⟩
    choose z hz using this
    rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨∑ m, z m, ?_⟩
    have : q * mvpoly_poly_tot_deg_eq_lem_16 S' (some m') = 2 * ∑ m, (z m : ℂ) := by
      rw [exp S' hS', Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hz m
    push_cast
    linear_combination Real.pi * I * this
  have fin := (Ω.finite_toSet.image _).subset sub
  refine ⟨fun i => ?_, (Set.ncard_le_ncard sub (Ω.finite_toSet.image _)).trans
    ((Set.ncard_image_le Ω.finite_toSet).trans_eq (Set.ncard_coe_finset _))⟩
  have : IsAlgebraic k (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) i) := (G.f.val_fld_6430 k.toSubfield (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_1080 _ fun a h => MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_exists_lem_354 k h)).2.1 _
    ((fin.image fun x => x i).countable.mono (by rintro _ ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, rfl⟩))
  exact this.restrictScalars ℚ
end OptimalSubvarieties.MatrixLinearNs1842
