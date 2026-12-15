import Proofs.WittSubspace.WittSubspaceWeightsNs12EvaluationPrime202
import Proofs.WittSubspace.WittSubspaceWeightsNs12WittSubspacePrime

noncomputable section

namespace ExplicitBounds.WittSubspaceWeightsNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open WittSubspaceNs940 (WittMvpolyPolyStruct12 IsWittMvpolyPolyEqPred)

section weights
variable {p : ℕ} [Fact p.Prime]

private theorem witt_subspace_eq_lem_3412 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, mul_left_comm]

theorem polynomial_rings_le_lem_922 {ι : Type} {n : ℕ} (hn : 0 < n) {a : CombinatoricsGraphNs4 fun _ : ι => n}
    {c : ℕ} (h : deg_ne_lem p 1 a ≤ c) : Finsupp.weight (primeDef_202 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  exact_mod_cast (witt_subspace_iff_lem_6 hn a c).1 h

theorem polynomial_rings_le_lem_1220 {ι : Type} {n : ℕ} (hn : 0 < n) {a : CombinatoricsGraphNs4 fun _ : ι => n}
    {c : ℕ} (h : Finsupp.weight (primeDef_202 p) a ≤ c * (p : ℤ) ^ (n - 1)) : deg_ne_lem p 1 a ≤ c :=
  (witt_subspace_iff_lem_6 hn a c).2 (by exact_mod_cast h)

end weights

section affine
variable {p : ℕ} {K : Type} [Field K] {s n : ℕ}

variable (K s n) in
private abbrev WittSubspaceStruct182 : Type := CoreArithmeticNs16 (WittMvpolyPolyStruct12 K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
private abbrev wittSubspaceDef_732 : WittJetPolynomials.FilteredRingGrading (WittSubspaceStruct182 K s n) :=
  WittJetPolynomials.mvpolyPolyDef_300 _ fun v => -primeDef_202 p v

variable (p s n) in
private def mvpolyPolyWeightedHomogDef_4 (v : ConvexMeasureNs106 fun _ : Option (Fin s) => n) : ℤ :=
  if v.1.1 = none then 0 else primeDef_202 p v

variable (p K s n) in
private abbrev mvpolyPolyDef_1178 : WittJetPolynomials.FilteredRingGrading (WittSubspaceStruct182 K s n) :=
  mvpolyPolyDef_1098 (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_202 p)) (-Finsupp.weight (mvpolyPolyWeightedHomogDef_4 p s n))

variable (K s) in
def mvpolyPolyDef_462 : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K :=
  aeval fun o => o.elim 1 X

private theorem witt_subspace_le_of_supp_lem_2 {f : WittSubspaceStruct182 K s n} {x : ℤ}
    (hf : f ∈ (wittSubspaceDef_732 p K s n).F x) {a : CombinatoricsGraphNs4 fun _ : Option (Fin s) => n}
    (ha : a ∈ f.support) : -x ≤ Finsupp.weight (primeDef_202 p) a := by
  have h := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 hf a ha
  have := witt_subspace_eq_lem_3412 (-1) (primeDef_202 p) a
  simp only [neg_one_mul] at this
  rw [this] at h
  linarith

private theorem witt_subspace_mem_lem_372 (c : K) :
    algebraMap K (WittSubspaceStruct182 K s n) c ∈ (wittSubspaceDef_732 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ _

private theorem witt_subspace_mem_lem_144 (c : K) :
    algebraMap K (WittSubspaceStruct182 K s n) c ∈ (mvpolyPolyDef_1178 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact combinatorics_graph_mem_lem_356 _ (WittJetPolynomials.polynomial_rings_mem_lem_514 _ _)

private theorem witt_subspace_le_lem_1030 (a : CombinatoricsGraphNs4 fun _ : Option (Fin s) => n) :
    0 ≤ Finsupp.weight (mvpolyPolyWeightedHomogDef_4 p s n) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  unfold mvpolyPolyWeightedHomogDef_4 primeDef_202
  split_ifs <;> positivity

variable [Fact p.Prime]

variable (p K s n) in
def mvpolyPolyDef_382 : ArtinGaloisNs1088 p (Option (Fin s)) (WittMvpolyPolyStruct12 K n (Fin s)) :=
    fun o => o.elim 1 (threeSiteGhzOrWittVar p _ K)

omit [Fact p.Prime] in
private theorem witt_subspace_mem_lem_212 (f : WittSubspaceStruct182 K s n) :
    f ∈ (wittSubspaceDef_732 p K s n).F 0 := by
  refine WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.2 fun a _ => ?_
  have := witt_subspace_eq_lem_3412 (-1) (primeDef_202 p) a
  simp only [neg_one_mul] at this
  rw [this]
  linarith [polynomial_rings_le_lem_840 (p := p) a]

omit [Fact p.Prime] in
private theorem witt_subspace_prop_lem_622 (o : Option (Fin s)) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_732 p K s n) (-1) m (threeSiteGhzOrWittVar p _ (WittMvpolyPolyStruct12 K n (Fin s)) o) :=
  witt_subspace_eq_lem_2724 _ o m fun v _ => by
    rw [neg_one_mul]
    exact WittJetPolynomials.polynomial_rings_mem_lem_580 _ v

omit [Fact p.Prime] in
private theorem witt_subspace_prop_lem_576 (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1178 p K s n) 0 m (threeSiteGhzOrWittVar p _ (WittMvpolyPolyStruct12 K n (Fin s)) none) :=
  witt_subspace_eq_lem_2724 _ none m fun v core_arithmetic_eq_lem_15176 => combinatorics_graph_mem_lem_132 v (by simp [Finsupp.weight_single, mvpolyPolyWeightedHomogDef_4, core_arithmetic_eq_lem_15176])

omit [Fact p.Prime] in
private theorem witt_subspace_prop_lem_596 (l : Fin s) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1178 p K s n) 1 m (threeSiteGhzOrWittVar p _ (WittMvpolyPolyStruct12 K n (Fin s)) (some l)) :=
  witt_subspace_eq_lem_2724 _ (some l) m fun v core_arithmetic_eq_lem_15176 => combinatorics_graph_mem_lem_132 v
    (by simp [Finsupp.weight_single, mvpolyPolyWeightedHomogDef_4, core_arithmetic_eq_lem_15176, primeDef_202])

private theorem witt_eq_lem_8 (w : WittVector p (WittMvpolyPolyStruct12 K n (Fin s))) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_732 p K s n) 0 m
      (WittVector.map (C : WittMvpolyPolyStruct12 K n (Fin s) →+* WittSubspaceStruct182 K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ _

private theorem witt_prop_lem (l : Fin s) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1178 p K s n) 1 m
      (WittVector.map (C : WittMvpolyPolyStruct12 K n (Fin s) →+* WittSubspaceStruct182 K s n) (threeSiteGhzOrWittVar p _ K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine combinatorics_graph_mem_lem_356 _ ?_
  by_cases hj : j < n
  · have hc : (threeSiteGhzOrWittVar p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [threeSiteGhzOrWittVar, hj]
    rw [hc]
    exact WittJetPolynomials.polynomial_rings_mem_lem_580 (primeDef_202 p) _
  · have hc : (threeSiteGhzOrWittVar p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [threeSiteGhzOrWittVar, hj]
    rw [hc]
    exact zero_mem _

theorem witt_subspace_mem_lem_400 (hn : 0 < n) {A : WittMvpolyPolyStruct12 K n (Option (Fin s))} {c : ℕ}
    (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 c) : ev K _ (mvpolyPolyDef_382 p K s n) A ∈ IsSubmoduleAbsLePred p _ K 1 c := by
  refine polynomial_rings_mem_lem_290 hn ?_ le_rfl
  unfold ev
  refine WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 _ (WittJetPolynomials.mono_mem_lem_14 _) (fun a => ?_) (primeDef_202 p) _ _ A (fun v _ => ?_)
    fun a ha => polynomial_rings_le_lem_922 hn (supp_iff_lem_50.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      change (1 : WittVector p (WittMvpolyPolyStruct12 K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact WittJetPolynomials.mono_mem_lem_14 _ (by simp [primeDef_202]) (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_202 p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      change (threeSiteGhzOrWittVar p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (threeSiteGhzOrWittVar p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [threeSiteGhzOrWittVar, hj]
      rw [hc]
      exact WittJetPolynomials.polynomial_rings_mem_lem_580 (primeDef_202 p) _

theorem witt_subspace_eq_of_mvpoly_poly_lem_368 (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (mvpolyPolyDef_382 p K s n) (IsPolynomialRingsExistsPred102 p (fun _ : Option (Fin s) => n) K f) =
      IsPolynomialRingsExistsPred102 p (fun _ : Fin s => n) K (mvpolyPolyDef_462 K s f) := by
  have h : (ev K _ (mvpolyPolyDef_382 p K s n)).comp (IsPolynomialRingsExistsPred102 p (fun _ : Option (Fin s) => n) K) =
      (IsPolynomialRingsExistsPred102 p (fun _ : Fin s => n) K).comp (mvpolyPolyDef_462 K s) := by
    refine algHom_ext fun o => ?_
    have core_arithmetic_eq_lem_15176 : (threeSiteGhzOrWittVar p (fun _ : Option (Fin s) => n) K o).coeff 0 =
        X (PolynomialRingsNs1992.IsWittSubspaceLePred2 (fun _ => hn) o) :=
      PolynomialRingsNs1992.witt_coeff_le_lem_6 (p := p) (A := K) (PolynomialRingsNs1992.IsWittSubspaceLePred2 (fun _ => hn) o)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, IsPolynomialRingsExistsPred102, aeval_X, map_pow, core_arithmetic_eq_lem_15176, ideal_eq_lem_354]
    cases o <;> simp [PolynomialRingsNs1992.IsWittSubspaceLePred2, mvpolyPolyDef_382, mvpolyPolyDef_462, IsPolynomialRingsExistsPred102]
  exact DFunLike.congr_fun h f

private theorem mvpoly_poly_eq_lem_1756 (f : MvPolynomial (Option (Fin s)) K) :
    mvpolyPolyDef_462 K s f =
      Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : mvpolyPolyDef_462 K s =
      ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars
        K).comp (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [mvpolyPolyDef_462, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

private theorem supp_coeff_mem_of_mvpoly_poly_lem_60 (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (mvpolyPolyDef_462 K s f).coeff m =
      ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [mvpoly_poly_eq_lem_1756, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

private theorem witt_subspace_eq_lem_2140 (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fintype.sum_option, Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem witt_subspace_ne_zero_of_mvpoly_poly_lem_6 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) : mvpolyPolyDef_462 K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (mvpolyPolyDef_462 K s f).coeff a.some = 0 := by simp [hz]
  rw [supp_coeff_mem_of_mvpoly_poly_lem_60, Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra coeff_ne_zero_of_val_lem
    have h1 := hf coeff_ne_zero_of_val_lem
    have h2 := hf ha
    rw [← hae, witt_subspace_eq_lem_2140] at h2
    rw [witt_subspace_eq_lem_2140] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot]
    simp

theorem tot_deg_le_of_mvpoly_poly_lem_122 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : (mvpolyPolyDef_462 K s f).totalDegree ≤ δ := by
  classical
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (supp_coeff_mem_of_mvpoly_poly_lem_60 f m ▸ mem_support_iff.1 hm)
  have h1 := hf hi
  rw [witt_subspace_eq_lem_2140] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

theorem witt_subspace_exists_of_witt_coeff_lem {k : ℕ} {Q : WittMvpolyPolyStruct12 K n (Fin s)}
    {Qs : WittMvpolyPolyStruct12 K n (Option (Fin s))}
    (polynomial_rings_eq_lem_148 : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : ArtinGaloisNs1088 p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs =
        (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : CombinatoricsGraphNs4 fun _ : Option (Fin s) => n) :
    ∃ (t : Finset (CombinatoricsGraphNs4 fun _ : Fin s => n))
      (c : (CombinatoricsGraphNs4 fun _ : Fin s => n) → WittMvpolyPolyStruct12 K n (Fin s)),
      ev K _ (mvpolyPolyDef_382 p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (primeDef_202 p) J ≤ Finsupp.weight (primeDef_202 p) I ∧
        c J ∈ (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_202 p)).F (Finsupp.weight (primeDef_202 p) J) := by
  classical
  obtain ⟨M, hI⟩ : ∃ M : ℕ, Finsupp.weight (primeDef_202 p) I < M + 1 :=
    ⟨(Finsupp.weight (primeDef_202 p) I).toNat, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : ArtinGaloisNs1088 p (Option (Fin s)) (WittSubspaceStruct182 K s n), e = threeSiteGhzOrWittVar p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ArtinGaloisNs1088 p (Fin s) (WittSubspaceStruct182 K s n), z = ArtinGaloisNs1088.map C (threeSiteGhzOrWittVar p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (WittSubspaceStruct182 K s n),
      u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (WittSubspaceStruct182 K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ArtinGaloisNs1088 p (Fin s) (WittSubspaceStruct182 K s n),
      y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, matrix_linear_exists_lem_288⟩ : ∃ pt : ArtinGaloisNs1088 p (Option (Fin s)) (WittSubspaceStruct182 K s n),
      pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (wittSubspaceDef_732 p K s n).F := WittJetPolynomials.mono_mem_lem_14 _
  have he1 (o) : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_732 p K s n) (-1) (n - 1) (e o) := he ▸ witt_subspace_prop_lem_622 o _
  have h_step_hyp_21172 (j) : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_732 p K s n) 0 (n - 1) (z j) := hz ▸ witt_eq_lem_8 _ _
  have h_step_hyp_59726 : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1178 p K s n) 0 (n - 1) (e none) := he ▸ witt_subspace_prop_lem_576 _
  have h_step_hyp_2564 (j) : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1178 p K s n) 1 (n - 1) (e (some j)) :=
    he ▸ witt_subspace_prop_lem_596 j _
  have hzJ (j) : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1178 p K s n) 1 (n - 1) (z j) := hz ▸ witt_prop_lem j _
  have hu1 : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_732 p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun i _ => WittJetPolynomials.LinearRecurrenceNs54.mono m1 ((he1 none).mvpoly_poly_eq_lem_14.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_732 p K s n) 0 (n - 1) u := by
    have h := (WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem (Φ := wittSubspaceDef_732 p K s n) (m := n - 1)).add
      (hu1.mono m1 (by norm_num))
    rwa [add_sub_cancel] at h
  have h_mem_hyp_2420 : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1178 p K s n) 0 (n - 1) u := by
    rw [hu]
    exact WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun i _ => (h_step_hyp_59726.mvpoly_poly_eq_lem_14.pow i).core_arithmetic_eq_lem_216 (mul_zero _)
  have hxJ : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1178 p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem (Φ := mvpolyPolyDef_1178 p K s n) (m := n - 1)).add h_step_hyp_59726
  have h_le_hyp_6070 (j) : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_732 p K s n) (-1) (n - 1) ((y - z) j) := by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((h_step_hyp_21172 j).mul hu1).core_arithmetic_eq_lem_216 (by norm_num)).add
      (((he1 (some j)).mul hu0).core_arithmetic_eq_lem_216 (by norm_num))
  have h_step_hyp_60698 (j) : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1178 p K s n) 1 (n - 1) ((y - z) j) := by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (h_step_hyp_2564 j)).mul h_mem_hyp_2420).core_arithmetic_eq_lem_216 (add_zero _)).add (hzJ j).mvpoly_poly_eq_lem_14
  have h_eq_hyp_9550 : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx, ← sub_neg_eq_add 1 (e none)]
    exact geom_sum_mul_neg (-e none) (M + 1)
  obtain ⟨d, hd⟩ : ∃ d : ArtinGaloisNs1088 p (Option (Fin s)) (WittSubspaceStruct182 K s n),
      d = ArtinGaloisNs1088.map C (mvpolyPolyDef_382 p K s n) + e - pt := ⟨_, rfl⟩
  have h_step_hyp_5394 (o) : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_732 p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, matrix_linear_exists_lem_288, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, ArtinGaloisNs1088.map,
          mvpolyPolyDef_382, map_one]
        ring
      rw [h0]
      exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
    | some j =>
      have h_step_hyp_364 : ArtinGaloisNs1088.map C (mvpolyPolyDef_382 p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, matrix_linear_exists_lem_288, Pi.sub_apply, Pi.add_apply, Option.elim_some, h_step_hyp_364, hy]
        linear_combination (-(z j + e (some j))) * h_eq_hyp_9550
      rw [h0]
      exact (((h_step_hyp_21172 j).add ((he1 (some j)).mono m1 (by norm_num))).mul
        ((he1 none).mvpoly_poly_eq_lem_14.pow (M + 1))).core_arithmetic_eq_lem_216 (by push_cast; ring)
  have h1 : ev K _ (mvpolyPolyDef_382 p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = ArtinGaloisNs1088.map C (mvpolyPolyDef_382 p K s n) + e := by rw [hd]; abel
    rw [hs, he, coeff_eq_lem_798]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have h_step_hyp_48100 : ev K _ d (monomial (0 : CombinatoricsGraphNs4 fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev]
    rw [deriv_sum_eq_of_mvpoly_poly_lem_4 pt d Qs (Finset.subset_insert 0 _),
      ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), witt_subspace_eq_lem_1384,
      Module.End.one_apply, h_step_hyp_48100, mul_one]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_eq_left]
    have hmem : (∑ J ∈ (insert 0 (core_arithmetic_eq_of_prime_lem_4 p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈
          (wittSubspaceDef_732 p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J matrix_eq_zero_lem_168 => ?_
      have hm := matrix_linear_mem_of_coeff_lem_12 _ m1 witt_subspace_mem_lem_372 h_step_hyp_5394 J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (primeDef_202 p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := polynomial_rings_le_lem_228 (p := p) (Finset.ne_of_mem_erase matrix_eq_zero_lem_168)
        nlinarith
      simpa using (wittSubspaceDef_732 p K s n).mul
        (witt_subspace_mem_lem_212 (ev K _ pt (D p K J Qs))) (m1 hle hm)
    by_contra coeff_ne_zero_of_val_lem
    have := witt_subspace_le_of_supp_lem_2 hmem (mem_support_iff.2 coeff_ne_zero_of_val_lem)
    push_cast at this hI
    omega
  have h4 : ev K _ y Q =
      ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    conv_lhs => rw [← add_sub_cancel z y]
    rw [deriv_sum_eq_of_mvpoly_poly_lem_4 z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, mvpoly_poly_eq_lem_2270, witt_subspace_eq_lem_1172]
  refine ⟨(core_arithmetic_eq_of_prime_lem_4 p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, matrix_linear_exists_lem_288, polynomial_rings_eq_lem_148, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have h_le_hyp_6646 : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (mvpolyPolyDef_1178 p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (mvpolyPolyDef_1178 p K s n).F 0 := by simpa using hxJ 0 (Nat.zero_le _)
      simpa using WittJetPolynomials.FilteredRingGrading.pow _ (WittJetPolynomials.FilteredRingGrading.pow _ h0 (p ^ (n - 1))) (n * k)
    have h_le_hyp_12090 := matrix_linear_mem_of_coeff_lem_12 _ (mono_prop_lem_14 (WittJetPolynomials.mono_mem_lem_14 _) _)
      witt_subspace_mem_lem_144 h_step_hyp_60698 J
    have h_eq_hyp_6382 := matrix_linear_mem_of_coeff_lem_12 _ m1 witt_subspace_mem_lem_372 h_le_hyp_6070 J
    have h_step_hyp_2348 := (mvpolyPolyDef_1178 p K s n).mul h_le_hyp_6646 h_le_hyp_12090
    have h_coeff_eq_hyp_42 := (wittSubspaceDef_732 p K s n).mul
      (witt_subspace_mem_lem_212 ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) h_eq_hyp_6382
    refine ⟨by linarith [witt_subspace_le_of_supp_lem_2 h_coeff_eq_hyp_42 (mem_support_iff.2 hc)], ?_⟩
    refine WittJetPolynomials.mono_mem_lem_14 _ ?_ (coeff_iff_of_mvpoly_poly_lem.1 h_step_hyp_2348 I)
    have := witt_subspace_le_lem_1030 (p := p) I
    simp only [AddMonoidHom.neg_apply]
    linarith

end affine

theorem mvpoly_poly_card_ne_zero_lem_4 (core_arithmetic_eq_lem_14920 : IsWittMvpolyPolyEqPred) (s n k : ℕ) (hn : 0 < n) :
    ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : WittMvpolyPolyStruct12 K n (Fin s)), Q ≠ 0 →
        Q ∈ IsSubmoduleAbsLePred p _ K 1 k →
        ∃ (m : ℕ) (J : Fin m → CombinatoricsGraphNs4 fun _ : Fin s => n) (A : Fin m → WittMvpolyPolyStruct12 K n (Fin s))
          (h : MvPolynomial (Fin s) K), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          IsPolynomialRingsExistsPred102 p _ K h = ∑ i, A i * D p K (J i) Q ∧
          ∀ i, deg_ne_lem p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ IsSubmoduleAbsLePred p _ K 1 e := by
  obtain ⟨κ, hκ⟩ := mvpoly_poly_prime_exists_lem_6 ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q h_ne_zero_hyp_604 h_coeff_mem_hyp_6 => ?_⟩
  classical
  obtain ⟨Qs, h_step_hyp_28270, polynomial_rings_eq_lem_148⟩ := wittSubspaceDef_112 core_arithmetic_eq_lem_14920 p K (Fin s) n k Q hn h_coeff_mem_hyp_6
  have h_step_hyp_57380 : ev K _ (mvpolyPolyDef_382 p K s n) Qs = Q := by
    have h := polynomial_rings_eq_lem_148 (WittMvpolyPolyStruct12 K n (Fin s)) 1 (threeSiteGhzOrWittVar p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, witt_subspace_eq_lem_1172] at h
    exact h
  have h_ne_zero_hyp_1212 : Qs ≠ 0 := fun h => h_ne_zero_hyp_604 (by rw [← h_step_hyp_57380, h, map_zero])
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hhom, h_step_hyp_25952, h_eq_hyp_4562⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K
    (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) h_ne_zero_hyp_1212 h_step_hyp_28270 le_rfl
  have h_mem_hyp_2074 := submodule_abs_exists_lem_22 h_step_hyp_28270 (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => hn) hhom) h_eq_hyp_4562
  set G : Set (WittMvpolyPolyStruct12 K n (Fin s)) := {x | ∃ J : CombinatoricsGraphNs4 fun _ : Fin s => n,
      deg_ne_lem p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ IsSubmoduleAbsLePred p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q}
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le n 1)
  have key (I : CombinatoricsGraphNs4 fun _ : Option (Fin s) => n)
      (hI : deg_ne_lem p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ)) (A)
      (hA : A ∈ IsSubmoduleAbsLePred p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ)) :
      ev K _ (mvpolyPolyDef_382 p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    have hw := polynomial_rings_le_lem_922 (p := p) (c := 2 * ((s + 1) * (n - 1))) hn (by exact_mod_cast hI)
    obtain ⟨t, c, matrix_linear_eq_lem_5150, hc⟩ := witt_subspace_exists_of_witt_coeff_lem (k := k) polynomial_rings_eq_lem_148 I
    rw [map_mul, matrix_linear_eq_lem_5150, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_step_hyp_17692 : c J = 0
    · simp [h_step_hyp_17692]
    obtain ⟨hJI, hcF⟩ := hc J h_step_hyp_17692
    have hA' : A ∈ IsSubmoduleAbsLePred p _ K 1 (κ : ℝ) :=
      supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hA a ha).trans (by exact_mod_cast h_step_hyp_25952)
    have h2 := witt_subspace_mem_lem_190 (polynomial_rings_mem_lem_290 hn hcF (hJI.trans hw)) (witt_subspace_mem_lem_400 hn hA')
    refine Submodule.subset_span ⟨J, (polynomial_rings_le_lem_1220 hn (hJI.trans hw)).trans
      (by exact_mod_cast hc0), c J * ev K _ (mvpolyPolyDef_382 p K s n) A,
      supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : IsPolynomialRingsExistsPred102 p (fun _ : Fin s => n) K (mvpolyPolyDef_462 K s h) ∈ Submodule.span K G := by
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_368 hn]
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (mvpolyPolyDef_382 p K s n)).toLinearMap)).2 ?_ h_mem_hyp_2074
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  choose J matrix_eq_zero_lem_168 A hA hgA using fun i => (g i).2
  refine ⟨m, J, fun i => f i • A i, mvpolyPolyDef_462 K s h, witt_subspace_ne_zero_of_mvpoly_poly_lem_6 hhom infPlaceFinPlaceDiscrDef,
    (tot_deg_le_of_mvpoly_poly_lem_122 hhom).trans (h_step_hyp_25952.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨matrix_eq_zero_lem_168 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  exact Finset.sum_congr rfl fun i _ => by rw [hgA i, smul_mul_assoc]

end ExplicitBounds.WittSubspaceWeightsNs12
