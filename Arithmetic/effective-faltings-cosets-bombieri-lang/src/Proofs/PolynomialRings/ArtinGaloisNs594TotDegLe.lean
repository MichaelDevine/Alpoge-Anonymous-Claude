module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.ArtinGalois.LogCotangentMatrixLinear1436
public import Proofs.ArtinGalois.ArtinGaloisNs1294PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs594
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem tot_deg_le_of_mvpoly_poly_lem_46 {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have mvpoly_poly_tot_deg_le_lem_206 : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans (Finset.sum_mul _ _ _).symm.le)
  have := le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact mvpoly_poly_tot_deg_le_lem_206.trans (Nat.mul_le_mul_right D this)

private theorem mvpoly_poly_eq_lem_2568 {k E T : Type} [Field k] [Field E] [Algebra k E] [CommRing T] [Algebra k T]
    [Algebra E T] [IsScalarTower k E T] {r : ℕ} (c : Fin (r + 1) → E) (t : Fin (r + 1) → T)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => algebraMap E T (c m)) p := by
  have := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have h_eq_hyp_9734 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => algebraMap E T (c m) := by
    funext s
    cases s <;> simp
  rw [h_eq_hyp_9734, AlgHom.restrictScalars_apply] at this
  exact this.symm

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_40 (S : MatrixLinearNs708) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] {b : Fin (S.r + 1)} {v : Fin (S.r + 1) → L} (core_arithmetic_eq_lem_15176 : S.ω.IsAbelianHeightsEqZeroPred8 b v)
    (R : MvPolynomial (Fin (S.r + 1)) S.E) (hR : aeval v R ≠ 0) :
    ∃ c : Fin (S.r + 1) → S.E, S.ω.IsAbelianHeightsEqZeroPred8 b c ∧ aeval c R ≠ 0 ∧ PolynomialRingsNs808 S.E v c := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let A := (aeval v : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let vA : Fin (S.r + 1) → A := fun l => ⟨v l, X l, aeval_X v l⟩
  have h_step_hyp_16050 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.E, ((aeval vA p : A) : L) = aeval v p := fun p =>
    (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 A.val vA p).symm
  haveI : Algebra.FiniteType S.E A := Algebra.FiniteType.of_surjective
    (aeval v : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).rangeRestrict (AlgHom.rangeRestrict_surjective _)
  have hRA : aeval vA R ≠ 0 := fun h0 => hR (by rw [← h_step_hyp_16050, h0]; rfl)
  obtain ⟨φ, hφ⟩ := ArtinGaloisNs2386.artin_galois_ne_zero_lem_766 (E := S.E) hRA
  have mvpoly_poly_submodule_exists_lem_6 : PolynomialRingsNs808 S.E v fun l => φ (vA l) := by
    intro p hp
    have h1 : aeval vA p = 0 := Subtype.val_injective (by rw [h_step_hyp_16050, hp]; rfl)
    rw [MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 φ vA p, h1, map_zero]
  refine ⟨fun l => φ (vA l), ⟨core_arithmetic_eq_lem_15176.1, ?_, fun i => ?_⟩, by rwa [MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32], mvpoly_poly_submodule_exists_lem_6⟩
  · have : vA b = 1 := Subtype.ext core_arithmetic_eq_lem_15176.2.1
    simp [this]
  · have h := mvpoly_poly_submodule_exists_lem_6 (map (algebraMap S.k S.E) (S.ρ i)) (by rw [aeval_map_algebraMap]; exact core_arithmetic_eq_lem_15176.2.2 i)
    rwa [aeval_map_algebraMap] at h

private theorem polynomial_rings_prop_lem_248 (S : MatrixLinearNs708) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.CoreArithmeticNs62 K₀} (hloc : S.abelianHeightsDef_224 Z = Set.univ) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (δ : S.G.CoreArithmeticNs62 L) : Z.Specialises S.E δ := by
  intro Q e hQ h0
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨b, v, core_arithmetic_eq_lem_15176, h_le_hyp_8316⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous δ
  obtain ⟨c, hc, h_eq_hyp_6320, -⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_40 S core_arithmetic_eq_lem_15176 Q
    (ArtinGaloisNs2386.artin_galois_ne_zero_of_mvpoly_poly_lem_4 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 δ) h_le_hyp_8316 hQ coeff_ne_zero_of_val_lem)
  obtain ⟨p, hp⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous hc.2.2
    ⟨b, hc.1, by rw [hc.2.1]; exact one_ne_zero⟩
  have h_step_hyp_16092 : Z.Specialises S.E p := by
    have : p ∈ S.abelianHeightsDef_224 Z := hloc ▸ Set.mem_univ p
    exact this
  exact ArtinGaloisNs2386.artin_galois_ne_zero_of_mvpoly_poly_lem_4 hp (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p) hQ h_eq_hyp_6320 (h_step_hyp_16092 Q e hQ h0)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_856 (S : MatrixLinearNs708) {g : ℕ} {θ : S.k} (hS : S.PolynomialRingsNs1340 g θ) {K₀ : Type} [Field K₀]
    [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.CoreArithmeticNs62 K₀} {h_eq_hyp_7248 : Fin (S.r + 1)}
    {ζ : Fin (S.r + 1) → K₀} (hζ : S.ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 ζ) (h_step_hyp_9294 : Z.ConvexMeasureNs74 ζ) (hloc : S.abelianHeightsDef_224 Z = Set.univ)
    {q : MvPolynomial (Fin (S.r + 1)) ℤ} (hq : Bounded2 g q) (h_ne_zero_hyp_50 : aeval ζ q ≠ 0) {M : Type} [Field M]
    [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (Y : S.G.CoreArithmeticNs62 M) :
    ∃ P : MvPolynomial (Fin (S.r + 1)) S.E, P.totalDegree ≤ (g + 1) * (g + 1) ∧ aeval ζ P ≠ 0 ∧
      ∀ (s : S.G.CoreArithmeticNs62 S.E) (y : Fin (S.r + 1) → S.E), s.ConvexMeasureNs74 y → y h_eq_hyp_7248 = 1 → aeval y P ≠ 0 →
        ∃ x, (Y - S.const M s).ConvexMeasureNs74 x ∧ x h_eq_hyp_7248 = 1 ∧ aeval x q ≠ 0 := by
  classical
  obtain ⟨_, -, h_eq_hyp_9320⟩ := hS
  set h_step_hyp_49130 : MvPolynomial (Fin (S.r + 1)) S.E := map (algebraMap ℤ S.E) q with h_ne_zero_hyp_1862
  have h_step_hyp_10146 : ∀ {R : Type} [CommRing R] [Algebra S.E R] (y : Fin (S.r + 1) → R), aeval y h_step_hyp_49130 = aeval y q :=
    fun y => aeval_map_algebraMap _ _ _
  have h_nat_deg_hyp_38 : h_step_hyp_49130.totalDegree ≤ g := (Finset.sup_mono (support_map_subset _ q)).trans hq.1
  obtain ⟨coeff_sum_mem_lem_80, h_le_hyp_5456, h_step_hyp_61622⟩ := mvpoly_poly_eq_lem_2184 h_step_hyp_49130 h_eq_hyp_7248 h_step_hyp_49130.totalDegree le_rfl
  set Q : MvPolynomial (Fin (S.r + 1)) S.E := X h_eq_hyp_7248 * coeff_sum_mem_lem_80 with h_step_hyp_55996
  have hQ : Q.IsHomogeneous (1 + h_step_hyp_49130.totalDegree) := (isHomogeneous_X S.E h_eq_hyp_7248).mul h_le_hyp_5456
  have h_step_hyp_9322 : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y h_eq_hyp_7248 = 1 → aeval y Q = aeval y q := by
    intro R _ _ y hy
    rw [h_step_hyp_55996, map_mul, aeval_X, hy, one_mul, h_step_hyp_61622 R y hy, h_step_hyp_10146]
  have h_ne_zero_hyp_604 : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y h_eq_hyp_7248 = 0 → aeval y Q = 0 := by
    intro R _ _ y hy
    rw [h_step_hyp_55996, map_mul, aeval_X, hy, zero_mul]
  have hQs : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y h_eq_hyp_7248 ≠ 0 →
      aeval y Q = y h_eq_hyp_7248 ^ (1 + h_step_hyp_49130.totalDegree) * aeval ((y h_eq_hyp_7248)⁻¹ • y) q := by
    intro R _ _ y hy
    rw [← h_step_hyp_9322 _ (by simp [hy]), MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hQ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, one_mul]
  obtain ⟨o, x, hxc, h_step_hyp_31624⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous Y
  obtain ⟨x₀, h_cont_hyp_186, -, hxx₀⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_40 S hxc 1 (by simp)
  obtain ⟨X₀, h_step_hyp_40824⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous h_cont_hyp_186.2.2
    ⟨o, h_cont_hyp_186.1, by rw [h_cont_hyp_186.2.1]; exact one_ne_zero⟩
  set W : S.G.CoreArithmeticNs62 K₀ := S.const K₀ X₀ - Z with hW
  have hZW : Z.Specialises S.E W := polynomial_rings_prop_lem_248 S hloc W
  obtain ⟨b, v, hvc, h_step_hyp_8462⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous W
  have h_mem_hyp_2364 : ζ b ≠ 0 := hZW.matrix_linear_ne_zero_lem_18 h_step_hyp_9294 h_step_hyp_8462 (by rw [hvc.2.1]; exact one_ne_zero)
  have h_step_hyp_110 : Z.ConvexMeasureNs74 ((ζ b)⁻¹ • ζ) := h_step_hyp_9294.smul (inv_ne_zero h_mem_hyp_2364)
  have h_eq_hyp_1806 : ((ζ b)⁻¹ • ζ) b = 1 := by simp [h_mem_hyp_2364]
  have hsub : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) X₀ - W).ConvexMeasureNs74 ((ζ b)⁻¹ • ζ) := by
    change (S.const K₀ X₀ - (S.const K₀ X₀ - Z)).ConvexMeasureNs74 _
    rw [sub_sub_cancel]
    exact h_step_hyp_110
  have val_fld_454 : W.Specialises S.E Z := hZW.artin_galois_prop_lem_134 h_step_hyp_110 h_step_hyp_8462 h_eq_hyp_1806 hvc.2.1
    (ArtinGaloisNs2386.artin_galois_le_lem_1848 S.G S.homogeneous h_step_hyp_8462 X₀ hsub h_eq_hyp_1806)
  have h_eq_hyp_6798 : aeval Z.1.rep Q ≠ 0 := ArtinGaloisNs2386.artin_galois_ne_zero_of_mvpoly_poly_lem_4 h_step_hyp_9294 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Z) hQ
    (by rw [h_step_hyp_9322 ζ hζ.2.1]; exact h_ne_zero_hyp_50)
  have hQW : aeval W.1.rep Q ≠ 0 := fun h0 => h_eq_hyp_6798 (val_fld_454 Q _ hQ h0)
  have h_eq_hyp_7256 : (S.const K₀ X₀).ConvexMeasureNs74 fun l => algebraMap S.E K₀ (x₀ l) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) h_step_hyp_40824
  obtain ⟨j, convexMeasureDef_642, hjl⟩ := S.G.complete K₀ (S.const K₀ X₀) Z _ _ h_eq_hyp_7256 h_step_hyp_9294
  have artin_galois_eq_lem_3870 := S.G.sound K₀ (S.const K₀ X₀) Z _ _ h_eq_hyp_7256 h_step_hyp_9294 j convexMeasureDef_642 hjl
  have hT : aeval (fun l => aeval (Sum.elim (fun m => algebraMap S.E K₀ (x₀ m)) ζ) (S.G.law j l)) Q ≠ 0 :=
    ArtinGaloisNs2386.artin_galois_ne_zero_of_mvpoly_poly_lem_4 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 W) artin_galois_eq_lem_3870 hQ hQW
  let MatrixLinearNs1090 : MvPolynomial (Fin (S.r + 1)) S.E :=
    bind₁ (fun l => (aeval (Sum.elim (fun m => C (x₀ m)) X) (S.G.law j l) : MvPolynomial (Fin (S.r + 1)) S.E)) Q
  have h_step_hyp_26376 : ∀ {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (t : Fin (S.r + 1) → R),
      aeval t MatrixLinearNs1090 = aeval (fun l => aeval (Sum.elim (fun m => algebraMap S.E R (x₀ m)) t) (S.G.law j l)) Q := by
    intro R _ _ _ _ t
    simp only [MatrixLinearNs1090, aeval_bind₁, ArtinGaloisNs2386.mvpoly_poly_eq_lem_1906]
  obtain ⟨y₀, h_step_hyp_17598, h_mem_hyp_3898, h_step_hyp_1644⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_40 S hζ MatrixLinearNs1090 (by rw [h_step_hyp_26376]; exact hT)
  rw [h_step_hyp_26376] at h_mem_hyp_3898
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h_mem_hyp_3898
  let PolynomialRingsNs1248 : MvPolynomial (Fin (S.r + 1)) S.E :=
    bind₁ (fun l => (aeval (Sum.elim X fun m => C (y₀ m)) (S.G.law j l) : MvPolynomial (Fin (S.r + 1)) S.E)) Q
  have h_eq_hyp_1778 : ∀ {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (t : Fin (S.r + 1) → R),
      aeval t PolynomialRingsNs1248 = aeval (fun l => aeval (Sum.elim t fun m => algebraMap S.E R (y₀ m)) (S.G.law j l)) Q := by
    intro R _ _ _ _ t
    simp only [PolynomialRingsNs1248, aeval_bind₁, mvpoly_poly_eq_lem_2568]
  have h_ne_zero_hyp_1710 : aeval x PolynomialRingsNs1248 ≠ 0 := by
    intro h0
    have h1 := hxx₀ PolynomialRingsNs1248 h0
    rw [h_eq_hyp_1778] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h_mem_hyp_3898 h1
  let f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) M := fun l =>
    aeval (Sum.elim (fun m => C (x m)) X) (S.G.law j l)
  let F : MvPolynomial (Fin (S.r + 1)) M := aeval f Q
  have hF : ∀ t : Fin (S.r + 1) → M, aeval t F = aeval (fun l => aeval (Sum.elim x t) (S.G.law j l)) Q := by
    intro t
    have h1 := congrArg (fun φ => φ Q) (comp_aeval (R := S.E) (f := f)
      ((aeval t : MvPolynomial (Fin (S.r + 1)) M →ₐ[M] M).restrictScalars S.E))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h1
    rw [h1]
    congr 2
    funext l
    simp only [f, ArtinGaloisNs2386.mvpoly_poly_eq_lem_1906, Algebra.algebraMap_self, RingHom.id_apply]
  have h_step_hyp_33268 : aeval (fun l => algebraMap S.E M (y₀ l)) F ≠ 0 := by
    rw [hF]; rw [h_eq_hyp_1778] at h_ne_zero_hyp_1710; exact h_ne_zero_hyp_1710
  obtain ⟨lam, val_fld_4140⟩ : ∃ lam : Module.Dual S.E M, lam (aeval (fun l => algebraMap S.E M (y₀ l)) F) ≠ 0 := by
    by_contra! h
    exact h_step_hyp_33268 ((Module.forall_dual_apply_eq_zero_iff S.E _).1 h)
  let P : MvPolynomial (Fin (S.r + 1)) S.E := ∑ d ∈ F.support, monomial d (lam (F.coeff d))
  have hP : ∀ y : Fin (S.r + 1) → S.E, aeval y P = lam (aeval (fun l => algebraMap S.E M (y l)) F) := by
    intro y
    conv_rhs => rw [F.as_sum]
    simp only [P, map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    have mvpoly_poly_tot_deg_le_lem_206 : (d.prod fun i k => algebraMap S.E M (y i) ^ k) = algebraMap S.E M (d.prod fun i k => y i ^ k) := by
      simp only [Finsupp.prod, map_prod, map_pow]
    rw [mvpoly_poly_tot_deg_le_lem_206, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]
    exact mul_comm _ _
  have hPdeg : P.totalDegree ≤ F.totalDegree := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)
  have h_step_hyp_10824 : ∀ l, (S.G.law j l).totalDegree ≤ g := by
    intro l
    obtain ⟨ql, h_step_hyp_20832, h_step_hyp_53216⟩ := h_eq_hyp_9320 j l
    rw [← h_step_hyp_53216]
    refine (tot_deg_le_of_mvpoly_poly_lem_46 (D := 1) _ (fun o => ?_) ql).trans (by simpa using h_step_hyp_20832.1)
    rcases o with _ | i
    · simp
    · simp [totalDegree_X]
  have h_step_hyp_35008 : ∀ l, (f l).totalDegree ≤ g := by
    intro l
    refine (tot_deg_le_of_mvpoly_poly_lem_46 (D := 1) _ (fun i => ?_) _).trans (by simpa using h_step_hyp_10824 l)
    rcases i with i | i
    · simp
    · simp [totalDegree_X]
  have h_le_hyp_9360 : F.totalDegree ≤ (g + 1) * (g + 1) := by
    refine (tot_deg_le_of_mvpoly_poly_lem_46 f h_step_hyp_35008 Q).trans ?_
    have h_step_hyp_19510 := hQ.totalDegree_le
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨P, hPdeg.trans h_le_hyp_9360, fun h0 => val_fld_4140 (by rw [← hP]; exact h_step_hyp_1644 P h0), ?_⟩
  intro s y hs hy1 h_step_hyp_38010
  rw [hP, hF] at h_step_hyp_38010
  set polynomial_rings_eq_lem_2610 : Fin (S.r + 1) → M := fun l => aeval (Sum.elim x fun m => algebraMap S.E M (y m)) (S.G.law j l) with h_eq_hyp_9068
  have h_eq_hyp_7032 : aeval polynomial_rings_eq_lem_2610 Q ≠ 0 := fun h0 => h_step_hyp_38010 (by rw [h0, map_zero])
  have abs_sum_le_lem_246 : polynomial_rings_eq_lem_2610 h_eq_hyp_7248 ≠ 0 := fun h0 => h_eq_hyp_7032 (h_ne_zero_hyp_604 polynomial_rings_eq_lem_2610 h0)
  have h_step_hyp_40234 : (S.const M s).ConvexMeasureNs74 fun l => algebraMap S.E M (y l) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E M) hs
  have hXs : (Y - S.const M s).ConvexMeasureNs74 polynomial_rings_eq_lem_2610 := S.G.sound M Y (S.const M s) _ _ h_step_hyp_31624 h_step_hyp_40234 j h_eq_hyp_7248 abs_sum_le_lem_246
  refine ⟨(polynomial_rings_eq_lem_2610 h_eq_hyp_7248)⁻¹ • polynomial_rings_eq_lem_2610, hXs.smul (inv_ne_zero abs_sum_le_lem_246), by simp [abs_sum_le_lem_246], ?_⟩
  rw [hQs polynomial_rings_eq_lem_2610 abs_sum_le_lem_246] at h_eq_hyp_7032
  exact right_ne_zero_of_mul h_eq_hyp_7032

end Corollaries.LogCotangent.ArtinGaloisNs594
