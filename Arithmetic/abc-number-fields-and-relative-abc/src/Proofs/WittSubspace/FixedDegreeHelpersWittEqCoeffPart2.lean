import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodulePart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem witt_eq_of_coeff_lem_26 {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R}
    (h : ∀ j < n, a.coeff j = b.coeff j) :
    WittVector.truncate n a = WittVector.truncate n b := by
  ext i
  simp only [WittVector.coeff_truncate]
  exact h i i.2

omit [Fact p.Prime] in
private theorem coeff_eq_lem_622 {S ι : Type} [CommRing S] (l : ι) {j : ℕ} (hj : j < m + 1) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) S l).coeff j = X (⟨(l, j), hj⟩ : ConvexMeasureNs106 fun _ : ι => m + 1) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem matrix_linear_eq_lem_2896 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : ArtinGaloisNs1088 p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  simp [ev]

private theorem witt_subspace_prop_of_witt_matrix_lem_4 {K S S' ι κ : Type} [Field K] [CommRing S] [Algebra K S]
    [CommRing S'] [Algebra K S'] [Fintype κ]
    (F : (CoreArithmeticNs16 S fun _ : κ => m + 1) →ₐ[K] CoreArithmeticNs16 S' fun _ : κ => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v)
    {x : ArtinGaloisNs1088 p ι S} {ν : Matrix ι κ (WittVector p S)} {x' : ArtinGaloisNs1088 p ι S'}
    {ν' : Matrix ι κ (WittVector p S')}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j)
    (hν : ∀ l k, ∀ j < m + 1, f ((ν l k).coeff j) = (ν' l k).coeff j) (Q : MatrixLinearNs166 K (m + 1) ι) :
    F (mvpolyPolyDerivDef_50 p m x ν Q) = mvpolyPolyDerivDef_50 p m x' ν' Q := by
  unfold mvpolyPolyDerivDef_50
  rw [witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q
  simp only [ArtinGaloisNs1088.map, map_add, map_sum, map_mul]
  congr 1
  · exact witt_eq_of_coeff_lem_26 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · exact witt_eq_of_coeff_lem_26 fun j hj => by simp [WittVector.map_coeff, hC, hν l k j hj]
    · exact witt_eq_of_coeff_lem_26 fun j hj => by
        rw [WittVector.map_coeff, coeff_eq_lem_622 _ hj, coeff_eq_lem_622 _ hj]; exact hX _

private theorem witt_subspace_eq_of_coeff_lem_6 {K S S' ι : Type} [Field K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (F : (CoreArithmeticNs16 S fun _ : ι => m + 1) →ₐ[K] CoreArithmeticNs16 S' fun _ : ι => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v) {x : ArtinGaloisNs1088 p ι S} {x' : ArtinGaloisNs1088 p ι S'}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j) (Q : MatrixLinearNs166 K (m + 1) ι) :
    F (shift p m x Q) = shift p m x' Q := by
  unfold shift
  rw [witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q
  simp only [ArtinGaloisNs1088.map, Pi.add_apply, map_add]
  congr 1
  · exact witt_eq_of_coeff_lem_26 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · exact witt_eq_of_coeff_lem_26 fun j hj => by
      rw [WittVector.map_coeff, coeff_eq_lem_622 _ hj, coeff_eq_lem_622 _ hj]; exact hX _

private theorem matrix_linear_eq_lem_4510 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p ι S)
    (Q : MatrixLinearNs166 K (m + 1) ι) (I : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  have h := witt_subspace_eq_of_coeff_lem_6 (mapAlgHom (ev K (fun _ : ι => m + 1) x)) (ev K _ x)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply])
    (x := threeSiteGhzOrWittVar p _ K) (x' := x) (fun l j hj => by rw [coeff_eq_lem_622 _ hj]; exact ideal_eq_lem_354 (K := K) x _) Q
  rw [← h, coeff_eq_lem_280, mapAlgHom_apply, coeff_map]
  rfl

omit [Fact p.Prime] in
private theorem sum_eq_lem_1752 {ι : Type} [Fintype ι] [DecidableEq ι] (a : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    ∑ l, absDef_436 p a l = Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) a := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

private theorem convex_measure_eq_lem_3452 {ι : Type} (a : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    deg_ne_lem p (1 : ι → ℝ) a =
      (Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, val_iff_lem_160, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end Helpers

section WittSubspaceNs788
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι κ : Type} [DecidableEq κ] (k : κ)

private def wittSubspaceDef_324 (v : ConvexMeasureNs106 fun _ : ι × κ => m + 1) : ConvexMeasureNs106 fun _ : ι => m + 1 :=
  ⟨(v.1.1.1, v.1.2), v.2⟩

private def wittSubspaceDef_280 (b : CombinatoricsGraphNs4 fun _ : ι × κ => m + 1) : CombinatoricsGraphNs4 fun _ : ι => m + 1 :=
  Finsupp.mapDomain wittSubspaceDef_324 (b.filter fun v => v.1.1.2 = k)

private def zmodDef_142 (b : CombinatoricsGraphNs4 fun _ : ι × κ => m + 1) : CombinatoricsGraphNs4 fun _ : ι × κ => m + 1 :=
  b.filter fun v => ¬ v.1.1.2 = k

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_1388 (w : ℕ → ℕ) (b : CombinatoricsGraphNs4 fun _ : ι × κ => m + 1) :
    Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => w v.1.2) (wittSubspaceDef_280 k b) +
      Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι × κ => m + 1 => w v.1.2) (zmodDef_142 k b) =
    Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι × κ => m + 1 => w v.1.2) b := by
  have h1 : Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => w v.1.2) (wittSubspaceDef_280 k b) =
      Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι × κ => m + 1 => w v.1.2)
        (b.filter fun v => v.1.1.2 = k) := by
    simp only [wittSubspaceDef_280, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    rfl
  rw [h1, zmodDef_142, ← map_add, Finsupp.filter_add_filter_not]

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_218 (v : ConvexMeasureNs106 fun _ : ι × κ => m + 1) (n : ℕ) :
    wittSubspaceDef_280 k (Finsupp.single v n) =
      if v.1.1.2 = k then Finsupp.single (wittSubspaceDef_324 v) n else 0 := by
  split_ifs with h
  · rw [wittSubspaceDef_280, Finsupp.filter_single_of_pos
      (p := fun v : ConvexMeasureNs106 fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_single]
  · rw [wittSubspaceDef_280, Finsupp.filter_single_of_neg
      (p := fun v : ConvexMeasureNs106 fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_zero]

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_1768 (v : ConvexMeasureNs106 fun _ : ι × κ => m + 1) (n : ℕ) :
    zmodDef_142 k (Finsupp.single v n) = if v.1.1.2 = k then 0 else Finsupp.single v n := by
  split_ifs with h
  · exact Finsupp.filter_single_of_neg
      (p := fun v : ConvexMeasureNs106 fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) (not_not.2 h)
  · exact Finsupp.filter_single_of_pos
      (p := fun v : ConvexMeasureNs106 fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) h

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_990 (b b' : CombinatoricsGraphNs4 fun _ : ι × κ => m + 1) :
    wittSubspaceDef_280 k (b + b') = wittSubspaceDef_280 k b + wittSubspaceDef_280 k b' := by
  rw [wittSubspaceDef_280, wittSubspaceDef_280, wittSubspaceDef_280, Finsupp.filter_add, Finsupp.mapDomain_add]

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_2450 (b b' : CombinatoricsGraphNs4 fun _ : ι × κ => m + 1) :
    zmodDef_142 k (b + b') = zmodDef_142 k b + zmodDef_142 k b' :=
  Finsupp.filter_add

private theorem mvpoly_poly_supp_mem_lem_108 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (z : ArtinGaloisNs1088 p (ι × κ) (CoreArithmeticNs16 (CoreArithmeticNs16 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1))
    (hz : ∀ v : ConvexMeasureNs106 fun _ : ι × κ => m + 1, (z v.1.1).coeff v.1.2 =
      if v.1.1.2 = k then X (wittSubspaceDef_324 v) else C (X v))
    (b : CombinatoricsGraphNs4 fun _ : ι × κ => m + 1) (c : K) :
    ev K _ z (monomial b c) =
      monomial (wittSubspaceDef_280 k b) (monomial (zmodDef_142 k b) (algebraMap K S c)) := by
  have mvpoly_poly_tot_deg_le_lem_206 : b.prod (fun v n => ((z v.1.1).coeff v.1.2) ^ n) =
      monomial (wittSubspaceDef_280 k b) (monomial (zmodDef_142 k b) (1 : S)) := by
    induction b using Finsupp.induction with
    | zero =>
      simp only [Finsupp.prod_zero_index, wittSubspaceDef_280, zmodDef_142, Finsupp.filter_zero,
        Finsupp.mapDomain_zero, ← C_apply, map_one]
    | single_add v n b core_arithmetic_eq_lem_15176 hn ih =>
      rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
        Finsupp.prod_single_index (by simp), ih, hz, witt_subspace_eq_lem_990, witt_subspace_eq_lem_2450,
        witt_subspace_eq_lem_218, witt_subspace_eq_lem_1768]
      by_cases h : v.1.1.2 = k
      · simp only [h, ↓reduceIte]
        rw [X_pow_eq_monomial, monomial_mul_monomial, zero_add,
          one_mul]
      · simp only [h, ↓reduceIte]
        rw [← C_pow, X_pow_eq_monomial, C_mul_monomial,
          monomial_mul_monomial, zero_add, one_mul]
  simp only [ev, aeval_monomial]
  rw [mvpoly_poly_tot_deg_le_lem_206, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, C_mul_monomial,
    C_mul_monomial, mul_one]

end WittSubspaceNs788

section IsDiffOnDiffMatrixEventuallyPred
variable {S σ τ α β : Type} [CommRing S]

omit [CommRing S] in
private theorem coeff_iff_of_mvpoly_poly_lem_8 {K : Type} [Field K] [CommRing S] [Algebra K S] {𝔅 : Submodule K S}
    {f : MvPolynomial σ S} : f ∈ mvpolyPolySubmoduleDef_6 𝔅 ↔ ∀ b, f.coeff b ∈ 𝔅 :=
  Iff.rfl

private theorem polynomial_rings_exists_of_coeff_lem_4 (T : Finset α) (U : α → Finset β)
    (g : α → β → σ →₀ ℕ) (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ} {b : τ →₀ ℕ}
    (coeff_ne_zero_of_val_lem : ((∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a).coeff b ≠ 0) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ h i j = b ∧ r i j ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply coeff_ne_zero_of_val_lem
  simp only [coeff_sum]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1 h2
    · rfl
  · simp

private theorem witt_subspace_exists_of_mvpoly_poly_lem_8 {K : Type} [Field K] [Algebra K S]
    (𝔅 : Submodule K S) (T : Finset α) (U : α → Finset β) (g : α → β → σ →₀ ℕ)
    (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ}
    (hn : (∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a ∉ mvpolyPolySubmoduleDef_6 𝔅) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ r i j ∉ 𝔅 := by
  by_contra hc
  push_neg at hc
  apply hn
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [coeff_iff_of_mvpoly_poly_lem_8]
  intro b
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1
    · exact 𝔅.zero_mem
  · simpa using 𝔅.zero_mem

end IsDiffOnDiffMatrixEventuallyPred

section ArtinGaloisNs1996
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem witt_subspace_le_of_coeff_lem_2 {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
    [Fintype ι] {d : ℕ} {Q : MatrixLinearNs166 K (m + 1) ι} (hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 d) (x : ArtinGaloisNs1088 p ι S)
    {I : CombinatoricsGraphNs4 fun _ : ι => m + 1} (h : (shift p m x Q).coeff I ≠ 0) :
    Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) I ≤ d * p ^ m := by
  classical
  rw [matrix_linear_eq_lem_4510] at h
  have hD : D p K I Q ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  obtain ⟨a, ha⟩ := ne_zero_iff.1 hD
  obtain ⟨b, hb, h_step_hyp_57022⟩ := supp_exists_lem_6 (mem_support_iff.2 ha)
  have IsPolyCoeffNatDegLePred6 := supp_iff_lem_50.1 hQ b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [convex_measure_eq_lem_3452, div_le_iff₀ hp] at IsPolyCoeffNatDegLePred6
  have h1 : Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) I ≤
      Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) b := by
    rw [← sum_eq_lem_1752, ← sum_eq_lem_1752, h_step_hyp_57022]
    exact Finset.sum_le_sum fun l _ => by rw [Pi.add_apply]; exact Nat.le_add_left _ _
  have h2 : Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m := by
    exact_mod_cast IsPolyCoeffNatDegLePred6
  exact h1.trans h2

variable {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ]

private theorem coeff_eq_of_witt_matrix_lem {R : Type} [CommRing R] (k : κ)
    (ν : Matrix ι κ (WittVector p R)) (l : ι) {j : ℕ} (hj : j < m + 1) :
    (wittMatrixWittDef_4 p m 0 k ν l k).coeff j = X (⟨(l, j), hj⟩ : ConvexMeasureNs106 fun _ : ι => m + 1) := by
  simp only [wittMatrixWittDef_4, ↓reduceIte, Pi.zero_apply, Nat.cast_zero, zero_add]
  exact coeff_eq_lem_622 l hj

private theorem coeff_eq_of_witt_matrix_lem_6 (Q : MatrixLinearNs166 K (m + 1) ι) (x : ArtinGaloisNs1088 p ι S) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1)
    (k : κ) (ν : Matrix ι κ (WittVector p S)) :
    (mvpolyPolyDerivDef_50 p m x ν Q).coeff I = ev S _ (fun l => ν l k)
      (((mvpolyPolyDerivDef_50 p m (ArtinGaloisNs1088.map C (ArtinGaloisNs1088.map C x)) (wittMatrixWittDef_4 p m 0 k (wittMatrixDef_26 p m S ι κ))
        Q).coeff I).map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) := by
  set φ := ev S (fun _ : ι × κ => m + 1) (fun q : ι × κ => ν q.1 q.2) with hφ
  set ψ := ev S (fun _ : ι => m + 1) (fun l => ν l k) with hψ
  set ν₁ : Matrix ι κ (WittVector p (CoreArithmeticNs16 S fun _ : ι => m + 1)) :=
    fun l k' => if k' = k then threeSiteGhzOrWittVar p _ S l else WittVector.map C (ν l k') with hν₁
  have hx1 : ∀ l, ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((ArtinGaloisNs1088.map (C : (CoreArithmeticNs16 S fun _ : ι × κ => m + 1) →+*
          CoreArithmeticNs16 (CoreArithmeticNs16 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)
        (ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S fun _ : ι × κ => m + 1) x) l).coeff j) =
      (ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S fun _ : ι => m + 1) x l).coeff j := by
    intro l j hj
    simp [ArtinGaloisNs1088.map, WittVector.map_coeff, mapAlgHom_apply, hφ, matrix_linear_eq_lem_2896]
  have h_le_hyp_8874 : ∀ l k', ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((wittMatrixWittDef_4 p m 0 k (wittMatrixDef_26 p m S ι κ) l k').coeff j) = (ν₁ l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      have e : ν₁ l k' = threeSiteGhzOrWittVar p _ S l := by simp [hν₁]
      rw [coeff_eq_of_witt_matrix_lem _ _ l hj, e, coeff_eq_lem_622 _ hj]
      exact MvPolynomial.map_X _ _
    · simp only [wittMatrixWittDef_4, wittMatrixDef_26, hν₁, h, ↓reduceIte, WittVector.map_coeff,
        coeff_eq_lem_622 _ hj]
      refine (MvPolynomial.map_C _ _).trans (congrArg C ?_)
      exact ideal_eq_lem_354 (K := S) (fun q : ι × κ => ν q.1 q.2) _
  have h1 := witt_subspace_prop_of_witt_matrix_lem_4 (mapAlgHom (mapAlgHom (φ.restrictScalars K)))
    (mapAlgHom (φ.restrictScalars K)) (fun s => by simp [mapAlgHom_apply])
    (fun v => by simp [mapAlgHom_apply]) hx1 h_le_hyp_8874 Q
  have hx2 : ∀ l, ∀ j < m + 1, (ψ.restrictScalars K) ((ArtinGaloisNs1088.map C x l).coeff j) = (x l).coeff j := by
    intro l j hj
    simp [ArtinGaloisNs1088.map, WittVector.map_coeff, hψ, matrix_linear_eq_lem_2896]
  have h_le_hyp_10708 : ∀ l k', ∀ j < m + 1, (ψ.restrictScalars K) ((ν₁ l k').coeff j) = (ν l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      simp only [hν₁, ↓reduceIte, coeff_eq_lem_622 _ hj, AlgHom.coe_restrictScalars', hψ]
      exact ideal_eq_lem_354 (K := S) (fun l => ν l k') _
    · simp [hν₁, h, WittVector.map_coeff, hψ, matrix_linear_eq_lem_2896]
  have h2 := witt_subspace_prop_of_witt_matrix_lem_4 (mapAlgHom (ψ.restrictScalars K)) (ψ.restrictScalars K)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx2 h_le_hyp_10708 Q
  have e1 : ((mvpolyPolyDerivDef_50 p m (ArtinGaloisNs1088.map C (ArtinGaloisNs1088.map C x)) (wittMatrixWittDef_4 p m 0 k (wittMatrixDef_26 p m S ι κ))
      Q).coeff I).map φ.toRingHom = (mvpolyPolyDerivDef_50 p m (ArtinGaloisNs1088.map C x) ν₁ Q).coeff I := by
    rw [← h1, mapAlgHom_apply, coeff_map]
    rfl
  have e2 : ψ ((mvpolyPolyDerivDef_50 p m (ArtinGaloisNs1088.map C x) ν₁ Q).coeff I) = (mvpolyPolyDerivDef_50 p m x ν Q).coeff I := by
    rw [← h2, mapAlgHom_apply, coeff_map]
    rfl
  rw [e1, e2]

end ArtinGaloisNs1996

section Top
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem witt_subspace_eq_of_sum_lem_24 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {b : CombinatoricsGraphNs4 fun _ : ι × κ => m + 1} {I' : CombinatoricsGraphNs4 fun _ : ι => m + 1}
    (h : ∀ i, ∑ k, absDef_436 p b (i, k) = absDef_436 p I' i) :
    Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι × κ => m + 1 => p ^ v.1.2) b =
      Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) I' := by
  rw [← sum_eq_lem_1752, ← sum_eq_lem_1752, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => h i

theorem witt_subspace_eq_lem_1040 : IsSubmoduleMatrixPrimeExistsPred2 := by
  intro h_ne_zero_hyp_538 p _ m Γ θ d K S ι κ _ _ _ _ _ _ _ Q x 𝔅 I k hΓ hQ h_le_hyp_4390 hI
  classical
  set x' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (CoreArithmeticNs16 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1) :=
    ArtinGaloisNs1088.map C (ArtinGaloisNs1088.map C x) with hx'
  refine ⟨(mvpolyPolyDerivDef_50 p m x' (wittMatrixWittDef_4 p m 0 k (wittMatrixDef_26 p m S ι κ)) Q).coeff I,
    fun ν => coeff_eq_of_witt_matrix_lem_6 Q x I k ν, fun b => ?_, ?_⟩
  · set f := ev (CoreArithmeticNs16 S fun _ : ι × κ => m + 1) (fun _ : ι => m + 1) (fun l =>
      ((b l : ℕ) : WittVector p (CoreArithmeticNs16 (CoreArithmeticNs16 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
        threeSiteGhzOrWittVar p _ _ l) with hf
    have hx : ∀ l, ∀ j < m + 1, (f.restrictScalars K) ((x' l).coeff j) = (x' l).coeff j := by
      intro l j hj
      simp [hx', ArtinGaloisNs1088.map, WittVector.map_coeff, hf, matrix_linear_eq_lem_2896]
    have hν : ∀ l k', ∀ j < m + 1,
        (f.restrictScalars K) ((wittMatrixWittDef_4 p m 0 k (wittMatrixDef_26 p m S ι κ) l k').coeff j) =
          (wittMatrixWittDef_4 p m b k (wittMatrixDef_26 p m S ι κ) l k').coeff j := by
      intro l k' j hj
      by_cases h : k' = k
      · subst h
        rw [coeff_eq_of_witt_matrix_lem _ _ l hj, AlgHom.coe_restrictScalars', hf]
        refine (MvPolynomial.aeval_X _ _).trans ?_
        simp [wittMatrixWittDef_4]
      · simp [wittMatrixWittDef_4, h, WittVector.map_coeff, hf, matrix_linear_eq_lem_2896]
    have h := witt_subspace_prop_of_witt_matrix_lem_4 (mapAlgHom (f.restrictScalars K)) (f.restrictScalars K)
      (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx hν Q
    rw [← h, mapAlgHom_apply, coeff_map]
    rfl
  obtain ⟨M, hM, h_step_hyp_32458⟩ := h_ne_zero_hyp_538 p m Γ K ι κ hΓ
  have hsum : (mvpolyPolyDerivDef_50 p m x' (wittMatrixWittDef_4 p m 0 k (wittMatrixDef_26 p m S ι κ)) Q).coeff I =
      ∑ I' ∈ (shift p m x' Q).support, ∑ b ∈ (M I' I).support,
        monomial (wittSubspaceDef_280 k b) (monomial (zmodDef_142 k b)
          ((shift p m x Q).coeff I' * algebraMap K S ((M I' I).coeff b))) := by
    have h_coeff_eq_hyp_48 : ∀ I', (shift p m x' Q).coeff I' = C (C ((shift p m x Q).coeff I')) := by
      intro I'
      have h := witt_subspace_eq_of_coeff_lem_6 (mapAlgHom (IsScalarTower.toAlgHom K S
          (CoreArithmeticNs16 (CoreArithmeticNs16 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)))
        (IsScalarTower.toAlgHom K S _) (fun s => by simp [mapAlgHom_apply])
        (fun v => by simp [mapAlgHom_apply]) (x := x) (x' := x')
        (fun l j hj => by simp [hx', ArtinGaloisNs1088.map, WittVector.map_coeff, MvPolynomial.algebraMap_apply]) Q
      rw [← h, mapAlgHom_apply, coeff_map]
      simp [MvPolynomial.algebraMap_apply]
    have hz : ∀ v : ConvexMeasureNs106 fun _ : ι × κ => m + 1,
        ((fun q : ι × κ => wittMatrixWittDef_4 p m 0 k (wittMatrixDef_26 p m S ι κ) q.1 q.2) v.1.1).coeff
          v.1.2 = if v.1.1.2 = k then X (wittSubspaceDef_324 v) else C (X v) := by
      intro v
      by_cases h : v.1.1.2 = k
      · rw [if_pos h]
        dsimp only
        rw [h, coeff_eq_of_witt_matrix_lem _ _ _ v.2]
        rfl
      · rw [if_neg h]
        simp only [wittMatrixWittDef_4, h, ↓reduceIte, wittMatrixDef_26, WittVector.map_coeff, coeff_eq_lem_622 _ v.2]
        rfl
    rw [(h_step_hyp_32458 _ (wittMatrixWittDef_4 p m 0 k (wittMatrixDef_26 p m S ι κ)) I).2 x' Q]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [h_coeff_eq_hyp_48 I']
    conv_lhs => rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mvpoly_poly_supp_mem_lem_108 k _ hz b, C_mul_monomial, C_mul_monomial]
  refine ⟨fun γ hγ => ?_, fun γ β coeff_ne_zero_of_val_lem => ?_⟩
  · rw [hsum] at hγ
    obtain ⟨I', -, b, hb, rfl, hr⟩ := witt_subspace_exists_of_mvpoly_poly_lem_8 𝔅 _ _ _ _ _ hγ
    have hs : (shift p m x Q).coeff I' ∉ 𝔅 := fun h => hr (by
      rw [mul_comm, ← Algebra.smul_def]; exact 𝔅.smul_mem _ h)
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := fun h => hs (h ▸ 𝔅.zero_mem)
    have hidx : θ * p ^ m ≤ index p m Γ I' := by
      by_contra hlt; exact hs (h_le_hyp_4390 I' (not_le.1 hlt))
    obtain ⟨artin_galois_le_lem_3434, -, h_eq_hyp_6850⟩ := hM I' I b hb
    have h1 := witt_subspace_eq_lem_1388 k (fun j => j * p ^ j) b
    have h2 := witt_subspace_eq_lem_1388 k (fun j => p ^ j) b
    have h3 := witt_subspace_eq_of_sum_lem_24 artin_galois_le_lem_3434
    have h4 := witt_subspace_le_of_coeff_lem_2 hQ x hs0
    beta_reduce at h1 h2
    constructor
    · have : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
      omega
    · omega
  · rw [hsum] at coeff_ne_zero_of_val_lem
    obtain ⟨I', -, b, hb, rfl, rfl, hr⟩ := polynomial_rings_exists_of_coeff_lem_4 _ _ _ _ _ coeff_ne_zero_of_val_lem
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := left_ne_zero_of_mul hr
    obtain ⟨artin_galois_le_lem_3434, -, -⟩ := hM I' I b hb
    have h2 := witt_subspace_eq_lem_1388 k (fun j => p ^ j) b
    have h3 := witt_subspace_eq_of_sum_lem_24 artin_galois_le_lem_3434
    have h4 := witt_subspace_le_of_coeff_lem_2 hQ x hs0
    beta_reduce at h2
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    rw [convex_measure_eq_lem_3452, convex_measure_eq_lem_3452, ← add_div, div_le_iff₀ hp]
    exact_mod_cast (h2.trans h3).le.trans h4

end Top

end Arithmetic2.FixedDegree
