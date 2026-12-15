module
public import Proofs.PolynomialRings.AbelianHeightsPrimeStruct106
public import Proofs.PolynomialRings.AbelianHeightsWittSubspaceNs72
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
public import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
public import Proofs.MatrixLinear.MatrixLinearTaylorNsTaylorAbs358
public import Proofs.WittSubspace.MatrixLinearTaylorNsWittSubspaceLt

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2 Arithmetic2.AbelianHeights.MatrixLinearTaylorNs

section SurjValStruct2

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (V : WittSubspaceNs72 ι)

private def matrixLinearDef_482 (i : V.dependent) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2) :=
  sumDef_406 p (wittSubspaceDef_1016 p V i) (mvpolyPolyDef_1260 p V.Δ) ((V.primePrimeDef p i).coeff 0) F

private def matrixLinearDef_1550 (L : List V.dependent) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2) :=
  L.foldr (matrixLinearDef_482 p V) F

private def degreeBound : ℕ :=
  ((Finset.univ : Finset V.dependent).sup fun i => (V.eqn i).totalDegree) + V.Δ.totalDegree +
    (Finset.univ : Finset (V.dependent × V.dependent)).sup fun li =>
      (mvpolyPolyDerivDef_22 V li.1 li.2).totalDegree

private theorem tot_deg_le_lem_2 (i : V.dependent) : (V.eqn i).totalDegree ≤ degreeBound V := by
  have := Finset.le_sup (f := fun i : V.dependent => (V.eqn i).totalDegree) (Finset.mem_univ i)
  unfold degreeBound
  omega

private theorem tot_deg_le_lem_144 : V.Δ.totalDegree ≤ degreeBound V := by
  unfold degreeBound
  omega

private theorem tot_deg_le_lem_88 (l i : V.dependent) :
    (mvpolyPolyDerivDef_22 V l i).totalDegree ≤ degreeBound V := by
  have := Finset.le_sup (f := fun li : V.dependent × V.dependent =>
    (mvpolyPolyDerivDef_22 V li.1 li.2).totalDegree) (Finset.mem_univ (l, i))
  unfold degreeBound
  simp only at this
  omega

omit [DecidableEq ι] in
private theorem matrix_linear_le_lem_754 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω γ ≤ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω γ' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

private theorem matrix_linear_eq_zero_lem_600 (i : V.dependent) (s : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) :
    wittSubspaceDef_1016 p V i (s ^ p) = 0 := by
  rw [Derivation.leibniz_pow]
  simp

private theorem coeff_mem_lem_66 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent) :
    (∀ a x, x ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω a →
      wittSubspaceDef_1016 p V i x ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω
        (a + (degreeBound V : ℝ) / p)) ∧
    mvpolyPolyDef_1260 p V.Δ ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω ((degreeBound V : ℝ) / p) ∧
    (V.primePrimeDef p i).coeff 0 ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω
      ((degreeBound V : ℝ) / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun a x hx => witt_subspace_mem_of_tot_deg_lem_6 p V hω i
    (fun l => tot_deg_le_lem_88 V l i) hx, ?_, ?_⟩
  · exact matrix_linear_le_lem_754 p
      (div_le_div_of_nonneg_right (by exact_mod_cast tot_deg_le_lem_144 V) hp.le)
      (tot_deg_mem_of_mvpoly_poly_lem_6 p hω V.Δ)
  · rw [coeff_eq_lem_920]
    exact matrix_linear_le_lem_754 p
      (div_le_div_of_nonneg_right (by exact_mod_cast tot_deg_le_lem_2 V i) hp.le)
      (tot_deg_mem_of_mvpoly_poly_lem_6 p hω (V.eqn i))

private theorem submodule_le_of_witt_mvpoly_lem (d D : ℝ) (hD : 0 ≤ D) :
    d + ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) ≤ d + 4 * D ∧
      d + ((p - 1 : ℕ) : ℝ) * (D / p + D / p) ≤ d + 4 * D := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((p - 1 : ℕ) : ℝ) / p ≤ 1 := (div_le_one hp).2 (by exact_mod_cast Nat.sub_le p 1)
  have h0 : 0 ≤ ((p - 1 : ℕ) : ℝ) / p := by positivity
  have e1 : ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) = ((p - 1 : ℕ) : ℝ) / p * (4 * D) := by
    ring
  have e2 : ((p - 1 : ℕ) : ℝ) * (D / p + D / p) = ((p - 1 : ℕ) : ℝ) / p * (2 * D) := by ring
  rw [e1, e2]
  constructor <;> nlinarith

private theorem matrix_linear_mem_lem_1392 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent)
    {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω d) :
    matrixLinearDef_482 p V i F ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω (d + 4 * degreeBound V) := by
  obtain ⟨hE, hδ, hρ⟩ := coeff_mem_lem_66 p V hω i
  have hD : (0 : ℝ) ≤ (degreeBound V : ℝ) / p := by positivity
  exact matrix_linear_le_lem_754 p (submodule_le_of_witt_mvpoly_lem p d _ (Nat.cast_nonneg _)).1
    (matrix_linear_mem_lem_2562 (p := p) (E := wittSubspaceDef_1016 p V i) (δ₀ := mvpolyPolyDef_1260 p V.Δ)
      (ρ := (V.primePrimeDef p i).coeff 0) (FilteredRingGrading := fun γ => IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω γ)
      (fun _ _ _ _ hx hy => witt_subspace_mem_lem_190 hx hy) (fun _ _ h => matrix_linear_le_lem_754 p h) hD hD hD hδ hρ hE hF)

private theorem matrix_linear_mem_lem_1928 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (L : List V.dependent)
    {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω d) :
    matrixLinearDef_1550 p V L F ∈
      IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω (d + L.length * (4 * degreeBound V)) := by
  induction L with
  | nil => simpa [matrixLinearDef_1550] using hF
  | cons i L ih =>
    refine matrix_linear_le_lem_754 p (le_of_eq ?_) (matrix_linear_mem_lem_1392 p V hω i ih)
    simp only [List.length_cons]
    push_cast
    ring

private theorem matrix_linear_eq_lem_1424 (L : List V.dependent) (F G : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) :
    matrixLinearDef_1550 p V L (F + G) = matrixLinearDef_1550 p V L F + matrixLinearDef_1550 p V L G := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [matrixLinearDef_1550, List.foldr_cons] at ih ⊢
    rw [ih]
    exact matrix_linear_eq_lem_13586 _ _ _ _ _ _

private theorem matrix_linear_eq_lem_12048 (L : List V.dependent) {s : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)}
    (hs : ∀ i, wittSubspaceDef_1016 p V i s = 0) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) :
    matrixLinearDef_1550 p V L (s * F) = s * matrixLinearDef_1550 p V L F := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [matrixLinearDef_1550, List.foldr_cons] at ih ⊢
    rw [ih]
    exact matrix_linear_eq_lem_12908 _ _ _ _ (hs i) _

private theorem matrix_linear_eq_lem_306 (z : ι → ℤ) (hz : ∀ i, eval z (V.eqn i) = 0)
    (L : List V.dependent) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) (matrixLinearDef_1550 p V L F) =
      (eval z V.Δ : MatrixLinearNs370.AlgClosureLoc6 p) ^ (2 * (p - 1) * L.length) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) F := by
  induction L with
  | nil => simp [matrixLinearDef_1550]
  | cons i L ih =>
    simp only [matrixLinearDef_1550, List.foldr_cons] at ih ⊢
    rw [matrixLinearDef_482, matrix_linear_eq_lem_2010 p _ _ _ (Fact.out : p.Prime).pos, ih, witt_subspace_eq_of_mvpoly_poly_lem_406]
    · rw [List.length_cons]
      ring
    · rw [coeff_eq_lem_920, witt_subspace_eq_of_mvpoly_poly_lem_406, hz, Int.cast_zero]

private def IsMatrixLinearPropPred24 (L : List V.dependent) (d : ℝ) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) :
    Prop :=
  ∃ A B C : V.dependent → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2),
    (∀ i, A i ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 d ∧
      B i ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 d ∧
        C i ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 d) ∧
    (∀ i ∈ L, A i = 0) ∧
    F = ∑ i, ((V.primePrimeDef p i).coeff 0 * A i +
      ((V.primePrimeDef p i).coeff 1 * B i + (V.primePrimeDef p i).coeff 0 ^ p * C i))

private theorem coeff_eq_zero_lem_200 (i : V.dependent) : matrixLinearDef_482 p V i 0 = 0 := by
  unfold matrixLinearDef_482
  simpa using matrix_linear_eq_lem_12908 p (wittSubspaceDef_1016 p V i) (mvpolyPolyDef_1260 p V.Δ)
    ((V.primePrimeDef p i).coeff 0) (s := 0) (map_zero _) 0

private theorem matrix_linear_prop_lem_2430 (i : V.dependent) {L : List V.dependent} {d : ℝ}
    {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)} (h : IsMatrixLinearPropPred24 p V L d F) :
    IsMatrixLinearPropPred24 p V (i :: L) (d + 4 * degreeBound V) (matrixLinearDef_482 p V i F) := by
  obtain ⟨A, B, C, IsPolyCoeffNatDegLePred6, hL, rfl⟩ := h
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  obtain ⟨hE, hδ, hρ⟩ := coeff_mem_lem_66 p V h1 i
  have hD : (0 : ℝ) ≤ (degreeBound V : ℝ) / p := by positivity
  have h_eq_hyp_126 := submodule_le_of_witt_mvpoly_lem p d _ (Nat.cast_nonneg (degreeBound V))
  have hmul : ∀ a b x y, x ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 a →
      y ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 b →
        x * y ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (a + b) := fun _ _ _ _ hx hy => witt_subspace_mem_lem_190 hx hy
  have h_step_hyp_31890 : wittSubspaceDef_1016 p V i ((V.primePrimeDef p i).coeff 0) = mvpolyPolyDef_1260 p V.Δ := by
    simp [coeff_eq_lem_198]
  have h_step_hyp_28048 : wittSubspaceDef_1016 p V i ((V.primePrimeDef p i).coeff 1) =
      -((V.primePrimeDef p i).coeff 0 ^ (p - 1) * mvpolyPolyDef_1260 p V.Δ) := by
    simp [coeff_eq_lem_610]
  obtain ⟨Y, hY, h_step_hyp_6808⟩ := matrix_linear_exists_lem_404 (p := p) (E := wittSubspaceDef_1016 p V i)
    (δ₀ := mvpolyPolyDef_1260 p V.Δ) (ρ := (V.primePrimeDef p i).coeff 0) (ρ₁ := (V.primePrimeDef p i).coeff 1)
    (FilteredRingGrading := fun γ => IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ) h_step_hyp_31890 h_step_hyp_28048
    hmul (fun _ _ h => matrix_linear_le_lem_754 p h) hD hD hD hδ hρ hE (IsPolyCoeffNatDegLePred6 i).2.1
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2), Z = -((((p - 1).factorial :
      MatrixLinearNs370.AlgClosureLoc6 p)⁻¹) •
    ((-1) ^ p * absDef_358 (wittSubspaceDef_1016 p V i) (mvpolyPolyDef_1260 p V.Δ) (p - 1) (A i))) := ⟨_, rfl⟩
  have h_mem_hyp_1044 : Z ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (d + 4 * degreeBound V) := by
    have hc := witt_subspace_mem_of_supp_lem (E := wittSubspaceDef_1016 p V i) (δ₀ := mvpolyPolyDef_1260 p V.Δ)
      (FilteredRingGrading := fun γ => IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ) hmul
      (fun _ _ h => matrix_linear_le_lem_754 p h) hδ hE (IsPolyCoeffNatDegLePred6 i).1 (p - 1)
    have hc' := matrix_linear_le_lem_754 p h_eq_hyp_126.2 hc
    rw [IsConvexMeasureExistsPred82]
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
    rcases neg_one_pow_eq_or (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) p with h | h <;> rw [h]
    · rwa [one_mul]
    · rw [neg_one_mul]
      exact Submodule.neg_mem _ hc'
  refine ⟨fun j => if j = i then 0 else matrixLinearDef_482 p V i (A j), fun j => matrixLinearDef_482 p V i (B j),
    fun j => matrixLinearDef_482 p V i (C j) + if j = i then Z + Y else 0, fun j => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Submodule.zero_mem _
    · exact matrix_linear_mem_lem_1392 p V h1 i (IsPolyCoeffNatDegLePred6 j).1
  · exact matrix_linear_mem_lem_1392 p V h1 i (IsPolyCoeffNatDegLePred6 j).2.1
  · refine Submodule.add_mem _ (matrix_linear_mem_lem_1392 p V h1 i (IsPolyCoeffNatDegLePred6 j).2.2) ?_
    split_ifs
    · exact Submodule.add_mem _ h_mem_hyp_1044 (matrix_linear_le_lem_754 p h_eq_hyp_126.1 hY)
    · exact Submodule.zero_mem _
  · intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · simp
    · simp only [hL j hj, ite_eq_left_iff]
      intro _
      exact coeff_eq_zero_lem_200 p V i
  · unfold matrixLinearDef_482
    rw [sum_mem_lem_2136]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [matrix_linear_eq_lem_13586, matrix_linear_eq_lem_13586, matrix_linear_eq_lem_12908 _ _ _ _ (matrix_linear_eq_zero_lem_600 p V i _)]
    by_cases hji : j = i
    · subst hji
      rw [matrix_linear_eq_of_prime_lem_44 p _ _ _ (Fact.out : p.Prime) h_step_hyp_31890, h_step_hyp_6808]
      simp only [↓reduceIte]
      rw [← IsConvexMeasureExistsPred82]
      ring
    · have h0 : wittSubspaceDef_1016 p V i ((V.primePrimeDef p j).coeff 0) = 0 := by
        simp [coeff_eq_lem_198, Ne.symm hji]
      have h_eq_hyp_8490 : wittSubspaceDef_1016 p V i ((V.primePrimeDef p j).coeff 1) = 0 := by
        simp [coeff_eq_lem_610, Ne.symm hji]
      rw [matrix_linear_eq_lem_12908 _ _ _ _ h0, matrix_linear_eq_lem_12908 _ _ _ _ h_eq_hyp_8490]
      simp only [hji, ↓reduceIte, add_zero]

private theorem matrix_linear_prop_lem_792 (L L' : List V.dependent) {d : ℝ}
    {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)} (h : IsMatrixLinearPropPred24 p V L' d F) :
    IsMatrixLinearPropPred24 p V (L ++ L') (d + L.length * (4 * degreeBound V)) (matrixLinearDef_1550 p V L F) := by
  induction L with
  | nil => simpa [matrixLinearDef_1550] using h
  | cons i L ih =>
    have := matrix_linear_prop_lem_2430 p V i ih
    simp only [matrixLinearDef_1550, List.foldr_cons, List.cons_append, List.length_cons] at this ⊢
    rw [show d + ((L.length + 1 : ℕ) : ℝ) * (4 * (degreeBound V : ℝ)) =
      d + L.length * (4 * degreeBound V) + 4 * degreeBound V by push_cast; ring]
    exact this

end SurjValStruct2

private theorem witt_subspace_mem_lem_518 {ι : Type} (p : ℕ) [Fact p.Prime] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω 1 := by
  classical
  rw [witt_subspace_eq_lem_2702]
  simpa using witt_subspace_mem_lem_376 p hω u 1

private theorem coeff_mem_of_prime_lem_2 {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (V : WittSubspaceNs72 ι) {k' : ℕ} (hk : 1 ≤ k') (i : V.dependent) :
    (V.primePrimeDef p i).coeff 1 ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) 2 k' (V.primePrimeDef p) ∧
      (V.primePrimeDef p i).coeff 0 ^ p ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) 2 k' (V.primePrimeDef p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_nat_deg_hyp_56 : deg_ne_lem p 1 (Finsupp.single (IsMvpolyPolyWeightedHomogEqPred2 i) 1) = 1 := by
    simp [deg_ne_lem, Finsupp.weight_single, witt_subspace_ne_zero_lem_108]
  have h_step_hyp_53686 : deg_ne_lem p 1 (Finsupp.single (IsWittSubspaceLtPred i) p) = 1 := by
    simp [deg_ne_lem, Finsupp.weight_single, matrix_linear_eq_of_prime_lem_94, hp0]
  have hk' : (1 : ℝ) ≤ k' := by exact_mod_cast hk
  refine ⟨Submodule.mem_map.2 ⟨X (IsMvpolyPolyWeightedHomogEqPred2 i), Submodule.mem_inf.2 ⟨supp_iff_lem_72.2 ?_, supp_iff_lem_50.2 ?_⟩, ?_⟩,
    Submodule.mem_map.2 ⟨X (IsWittSubspaceLtPred i) ^ p, Submodule.mem_inf.2 ⟨supp_iff_lem_72.2 ?_, supp_iff_lem_50.2 ?_⟩, ?_⟩⟩
  · intro a ha
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, h_nat_deg_hyp_56]
  · intro a ha
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, h_nat_deg_hyp_56]
    exact hk'
  · change ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : V.dependent => 2) (V.primePrimeDef p) (X (IsMvpolyPolyWeightedHomogEqPred2 i)) = _
    unfold ev
    rw [aeval_X]
    rfl
  · intro a ha
    rw [support_X_pow, Finset.mem_singleton] at ha
    rw [ha, h_step_hyp_53686]
  · intro a ha
    rw [support_X_pow, Finset.mem_singleton] at ha
    rw [ha, h_step_hyp_53686]
    exact hk'
  · change ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : V.dependent => 2) (V.primePrimeDef p)
      (X (IsWittSubspaceLtPred i) ^ p) = _
    unfold ev
    rw [map_pow, aeval_X]
    rfl

private theorem matrix_linear_prop_of_prime_lem_32 {ι : Type} [DecidableEq ι] (V : WittSubspaceNs72 ι)
    (k T k₁ a p : ℕ) [Fact p.Prime] (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (u : ι) (γ : ℝ)
    (P R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2))
    (B : V.dependent → Fin 2 → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2))
    (h_mem_hyp_1110 : P ∈ IsSubmoduleAbsLePred p _ _ 1 k) (h_mem_hyp_4110 : R ∈ IsSubmoduleAbsLePred p _ _ 1 k) (h_mem_hyp_1184 : P ∈ IsSubmoduleAbsLePred p _ _ τ γ)
    (hB : ∀ i j, B i j ∈ IsSubmoduleAbsLePred p _ _ 1 k₁)
    (hrel : V.primeDef_178 p ^ T * (P - IsPolynomialRingsExistsPred102 p _ _ (X u) * R) =
      ∑ i, ∑ j, B i j * (V.primePrimeDef p i).coeff j)
    (z : ι → ℤ) (hz : ∀ i, eval z (V.eqn i) = 0) (h_not_hyp_102 : ¬ (p : ℤ) ∣ eval z V.Δ)
    (hPz : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) P ≠ 0) :
    ∃ P' ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) 2 (T * degreeBound V + a * (k + 1) + k₁ +
        Fintype.card V.dependent * (4 * degreeBound V) + 1) (V.primePrimeDef p) τ
        (fun _ => a * γ +
          ((T * degreeBound V + Fintype.card V.dependent * (4 * degreeBound V) : ℕ) : ℝ))
        (fun _ (_ : Unit) => IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) ^ a) 1,
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) P' ≠ 0 := by
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨L, h_log_abs_hyp_20⟩ : ∃ L : List V.dependent, L = (Finset.univ : Finset V.dependent).toList :=
    ⟨_, rfl⟩
  have h_card_eq_hyp_76 : (L.length : ℝ) = Fintype.card V.dependent := by
    rw [h_log_abs_hyp_20, Finset.length_toList]
    rfl
  have h_step_hyp_30862 : ∀ {ω : ι → ℝ}, (∀ l, 0 ≤ ω l ∧ ω l ≤ 1) →
      V.primeDef_178 p ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω (degreeBound V) := by
    intro ω hω
    rw [witt_subspace_eq_lem_1400]
    refine matrix_linear_le_lem_754 p ?_ (abs_mem_lem_232 (tot_deg_mem_of_mvpoly_poly_lem_6 p hω V.Δ) p)
    have e : (p : ℝ) * ((V.Δ.totalDegree : ℝ) / p) = V.Δ.totalDegree := by field_simp
    rw [e]
    exact_mod_cast tot_deg_le_lem_144 V
  have h_step_hyp_14332 : ∀ i, wittSubspaceDef_1016 p V i (IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) ^ a) = 0 := by
    intro i
    rw [witt_subspace_eq_lem_2702, ← pow_mul, mul_comm, pow_mul]
    exact matrix_linear_eq_zero_lem_600 p V i _
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ m ∈ Finset.range a,
      P ^ m * (IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) * R) ^ (a - 1 - m) := ⟨_, rfl⟩
  have h_step_hyp_17550 : V.primeDef_178 p ^ T * P ^ a =
      IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) ^ a * (V.primeDef_178 p ^ T * R ^ a) +
        S * ∑ i, ∑ j, B i j * (V.primePrimeDef p i).coeff j := by
    have hg := geom_sum₂_mul P (IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) * R) a
    rw [← hS] at hg
    rw [← hrel]
    linear_combination (-(V.primeDef_178 p ^ T)) * hg
  have h_mem_hyp_2830 : S ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (a * (k + 1)) := by
    rw [hS]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm' : m < a := Finset.mem_range.1 hm
    have hP1 : P ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k + 1) :=
      matrix_linear_le_lem_754 p (by linarith) h_mem_hyp_1110
    have hxR : IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) * R ∈
        IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k + 1) :=
      matrix_linear_le_lem_754 p (by linarith) (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_518 p h1 u) h_mem_hyp_4110)
    refine matrix_linear_le_lem_754 p ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 hP1 m) (abs_mem_lem_232 hxR (a - 1 - m)))
    have hsum : ((m : ℕ) : ℝ) + ((a - 1 - m : ℕ) : ℝ) ≤ a := by
      exact_mod_cast (by omega : m + (a - 1 - m) ≤ a)
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsum hk]
  have hstart : IsMatrixLinearPropPred24 p V [] (a * (k + 1) + k₁) (S * ∑ i, ∑ j, B i j * (V.primePrimeDef p i).coeff j) := by
    refine ⟨fun i => S * B i 0, fun i => S * B i 1, fun _ => 0,
      fun i => ⟨witt_subspace_mem_lem_190 h_mem_hyp_2830 (hB i 0), witt_subspace_mem_lem_190 h_mem_hyp_2830 (hB i 1), Submodule.zero_mem _⟩,
      fun i hi => by simp at hi, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    have e0 : ((0 : Fin 2) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 2) : ℕ) = 1 := rfl
    rw [e0, e1]
    ring
  obtain ⟨A', B', C', IsPolyCoeffNatDegLePred6, h_ne_zero_hyp_1368, hfin⟩ := matrix_linear_prop_lem_792 p V L [] hstart
  have hA : ∀ i, A' i = 0 := fun i => h_ne_zero_hyp_1368 i (by simp [h_log_abs_hyp_20])
  have h_step_hyp_62026 : matrixLinearDef_1550 p V L (V.primeDef_178 p ^ T * P ^ a) =
      IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) ^ a * matrixLinearDef_1550 p V L (V.primeDef_178 p ^ T * R ^ a) +
        ∑ i, ((V.primePrimeDef p i).coeff 1 * B' i + (V.primePrimeDef p i).coeff 0 ^ p * C' i) := by
    rw [h_step_hyp_17550, matrix_linear_eq_lem_1424, matrix_linear_eq_lem_12048 p V L h_step_hyp_14332, hfin]
    simp [hA]
  have hk : 1 ≤ T * degreeBound V + a * (k + 1) + k₁ +
      Fintype.card V.dependent * (4 * degreeBound V) + 1 := by omega
  have hbound : ∀ x : ℝ, x ≤ a * (k + 1) + k₁ + T * degreeBound V →
      x + L.length * (4 * degreeBound V) ≤ ((T * degreeBound V + a * (k + 1) + k₁ +
        Fintype.card V.dependent * (4 * degreeBound V) + 1 : ℕ) : ℝ) := by
    intro x hx
    rw [h_card_eq_hyp_76]
    push_cast
    linarith
  have hak : (a : ℝ) * k ≤ a * (k + 1) := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have h_le_hyp_3840 : (0 : ℝ) ≤ T * degreeBound V := by positivity
  have hk₁ : (0 : ℝ) ≤ k₁ := by positivity
  have h_eq_hyp_6742 := matrix_linear_mem_lem_1928 p V h1 L (witt_subspace_mem_lem_190 (abs_mem_lem_232 (h_step_hyp_30862 h1) T) (abs_mem_lem_232 h_mem_hyp_1110 a))
  have h_eq_hyp_3948 := matrix_linear_mem_lem_1928 p V h1 L (witt_subspace_mem_lem_190 (abs_mem_lem_232 (h_step_hyp_30862 h1) T) (abs_mem_lem_232 h_mem_hyp_4110 a))
  have hwt := matrix_linear_mem_lem_1928 p V hτ L (witt_subspace_mem_lem_190 (abs_mem_lem_232 (h_step_hyp_30862 hτ) T) (abs_mem_lem_232 h_mem_hyp_1184 a))
  refine ⟨matrixLinearDef_1550 p V L (V.primeDef_178 p ^ T * P ^ a), ?_, ?_⟩
  · refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
      ⟨matrix_linear_le_lem_754 p (hbound _ (by linarith)) h_eq_hyp_6742, matrix_linear_le_lem_754 p (le_of_eq ?_) hwt⟩,
      Submodule.mem_iInf _ |>.2 fun _ => ?_⟩)
    · rw [h_card_eq_hyp_76]
      push_cast
      ring
    · rw [h_step_hyp_62026]
      refine Submodule.add_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (matrix_linear_le_lem_754 p (hbound _ (by linarith)) h_eq_hyp_3948)) (Submodule.sum_mem _ fun i _ => ?_)
      refine Submodule.add_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (coeff_mem_of_prime_lem_2 p V hk i).1))
        (matrix_linear_le_lem_754 p (hbound _ (by linarith)) (IsPolyCoeffNatDegLePred6 i).2.1))
        (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (coeff_mem_of_prime_lem_2 p V hk i).2))
        (matrix_linear_le_lem_754 p (hbound _ (by linarith)) (IsPolyCoeffNatDegLePred6 i).2.2))
  · rw [matrix_linear_eq_lem_306 p V z hz, map_mul, map_pow, map_pow, witt_subspace_eq_lem_1400, map_pow, witt_subspace_eq_of_mvpoly_poly_lem_406]
    have h_le_hyp_10234 : (eval z V.Δ : MatrixLinearNs370.AlgClosureLoc6 p) ≠ 0 := by
      rw [Ne, CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p]
      exact h_not_hyp_102
    exact mul_ne_zero (pow_ne_zero _ h_le_hyp_10234)
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h_le_hyp_10234)) (pow_ne_zero _ hPz))


private theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

private theorem det_card_le_of_mvpoly_poly_lem_14 {n σ : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℤ)) {d : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ i, (M (π i) i).totalDegree ≤ ∑ _i : n, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = Fintype.card n * d := by simp

private def matrixLinearDef_826 (N : ℕ) : ℕ := 3 * N + N * N

private def matrixLinearDef_804 (N : ℕ) : ℕ := N * matrixLinearDef_826 N + N * (4 * matrixLinearDef_826 N)

private def IsCardLePred76 (N a : ℕ) : ℕ := a * (N + 1) + (matrixLinearDef_804 N + N + 1)

section Size

variable {ι : Type} [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι)

private theorem card_le_lem_28 {N : ℕ} (hV : V.AbelianHeightsNs38 N) :
    Fintype.card V.dependent ≤ N := by
  rw [Fintype.card_coe]
  exact (Finset.card_le_univ _).trans hV.1

private theorem tot_deg_le_lem_122 {N : ℕ} (hV : V.AbelianHeightsNs38 N) (hΔ : V.Δ ≠ 0)
    (l i : V.dependent) : (mvpolyPolyDerivDef_22 V l i).totalDegree ≤ N + N * N := by
  have hc : V.Δ = (matrixDetDerivDef V).det * mvpolyPolyDef_178 V := Classical.choose_spec V.matrix_det_dvd_fld
  have diff_det_eq_of_matrix_lem_6 : (matrixDetDerivDef V).det ≠ 0 := fun h => hΔ (by rw [hc, h, zero_mul])
  have h_eq_hyp_4600 : mvpolyPolyDef_178 V ≠ 0 := fun h => hΔ (by rw [hc, h, mul_zero])
  have h1 : (mvpolyPolyDef_178 V).totalDegree ≤ N := by
    have e := totalDegree_mul_of_isDomain diff_det_eq_of_matrix_lem_6 h_eq_hyp_4600
    rw [← hc] at e
    have := hV.2.2.1
    omega
  have h2 : ((matrixDetDerivDef V).adjugate l i).totalDegree ≤ N * N := by
    rw [Matrix.adjugate_apply]
    refine (det_card_le_of_mvpoly_poly_lem_14 _ (d := N) fun r c => ?_).trans
      (Nat.mul_le_mul_right N (card_le_lem_28 V hV))
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact (deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ _).trans (hV.2.1 r).1
  exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)

private theorem matrix_linear_le_lem_1610 {N : ℕ} (hV : V.AbelianHeightsNs38 N) (hΔ : V.Δ ≠ 0) :
    degreeBound V ≤ matrixLinearDef_826 N := by
  have h1 : ((Finset.univ : Finset V.dependent).sup fun i => (V.eqn i).totalDegree) ≤ N :=
    Finset.sup_le fun i _ => (hV.2.1 i).1
  have h3 : ((Finset.univ : Finset (V.dependent × V.dependent)).sup fun li =>
      (mvpolyPolyDerivDef_22 V li.1 li.2).totalDegree) ≤ N + N * N :=
    Finset.sup_le fun li _ => tot_deg_le_lem_122 V hV hΔ li.1 li.2
  have h2 := hV.2.2.1
  unfold degreeBound matrixLinearDef_826
  omega

end Size

private theorem matrix_linear_le_of_prime_lem_36 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hle : ∀ {ω : ι → ℝ} {c c' : ℝ}, c ≤ c' →
        IsSubmoduleAbsLePred p (fun _ : ι => n) K ω c ≤ IsSubmoduleAbsLePred p (fun _ : ι => n) K ω c' :=
      fun h _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h
    have hk' : IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k ≤ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k' :=
      hle (by exact_mod_cast hk)
    have h0 : submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r := by
      unfold submoduleAbsDef_20
      exact Submodule.map_mono (inf_le_inf_left _
        fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans (by exact_mod_cast hk))
    have ih := matrix_linear_le_of_prime_lem_36 p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (hle (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem matrix_linear_eq_lem_10160 : Primrec matrixLinearDef_826 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.nat_mul.comp Primrec.id Primrec.id)

private theorem matrix_linear_eq_lem_11868 : Primrec matrixLinearDef_804 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id matrix_linear_eq_lem_10160)
    (Primrec.nat_mul.comp Primrec.id
      (Primrec.nat_mul.comp (Primrec.const 4) matrix_linear_eq_lem_10160))

private theorem matrix_linear_eq_lem_6556 : Primrec₂ IsCardLePred76 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.succ.comp Primrec.fst))
    (Primrec.succ.comp (Primrec.nat_add.comp (matrix_linear_eq_lem_11868.comp Primrec.fst) Primrec.fst))

theorem computable_ne_zero_lem_6 : IsComputableExistsPred120 := by
  refine ⟨matrixLinearDef_804, fun _ => 0, IsCardLePred76, matrix_linear_eq_lem_11868.to_comp, Computable.const 0,
    matrix_linear_eq_lem_6556.to_comp, ?_⟩
  intro ι _ _ V N k T k₁ hV hk hT hk₁ a _ p _ _ τ hτ u γ P R B h_mem_hyp_1110 h_mem_hyp_4110 h_mem_hyp_1184 hB hrel z hz h_not_hyp_102 hPz
  have hΔ : V.Δ ≠ 0 := fun h => h_not_hyp_102 (by simp [h])
  have hD := matrix_linear_le_lem_1610 V hV hΔ
  have hcard := card_le_lem_28 V hV
  have h1 := Nat.mul_le_mul hT hD
  have h2 := Nat.mul_le_mul hcard (Nat.mul_le_mul_left 4 hD)
  have h3 := Nat.mul_le_mul_left a (Nat.add_le_add_right hk 1)
  obtain ⟨P', hP', coeff_ne_zero_of_val_lem⟩ :=
    matrix_linear_prop_of_prime_lem_32 V k T k₁ a p τ hτ u γ P R B h_mem_hyp_1110 h_mem_hyp_4110 h_mem_hyp_1184 hB hrel z hz h_not_hyp_102 hPz
  refine ⟨P', matrix_linear_le_of_prime_lem_36 p (MatrixLinearNs370.AlgClosureLoc6 p) 2 ?_ (V.primePrimeDef p) τ ?_ _ 1 hP', coeff_ne_zero_of_val_lem⟩
  · unfold IsCardLePred76 matrixLinearDef_804
    omega
  · intro _
    have hC : T * degreeBound V + Fintype.card V.dependent * (4 * degreeBound V) ≤
        matrixLinearDef_804 N := by
      unfold matrixLinearDef_804
      omega
    have hC' : ((T * degreeBound V + Fintype.card V.dependent * (4 * degreeBound V) : ℕ) : ℝ) ≤
        matrixLinearDef_804 N := by exact_mod_cast hC
    linarith

end Arithmetic2.AbelianHeights
