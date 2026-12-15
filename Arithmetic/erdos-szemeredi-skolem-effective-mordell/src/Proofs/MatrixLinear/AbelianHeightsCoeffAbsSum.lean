module
public import Proofs.WittSubspace.AbelianHeightsPoly94

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

namespace MatrixLinearNs2460

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι)

def IsCoeffAbsSumExistsPred (γ : ℝ) : Set (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) :=
  {F | ∃ B : V.dependent → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2),
    (∀ i, B i ∈ IsSubmoduleAbsLePred p _ _ 1 γ) ∧ F = ∑ i, B i * (V.primePrimeDef p i).coeff 1}

omit [Fintype ι] in
theorem submodule_mem_lem_154 (γ : ℝ) : 0 ∈ IsCoeffAbsSumExistsPred p V γ :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

omit [Fintype ι] in
theorem matrix_linear_mem_lem_2202 {γ : ℝ} {F G : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)}
    (hF : F ∈ IsCoeffAbsSumExistsPred p V γ) (hG : G ∈ IsCoeffAbsSumExistsPred p V γ) :
    F + G ∈ IsCoeffAbsSumExistsPred p V γ := by
  obtain ⟨B, hB, rfl⟩ := hF
  obtain ⟨B', hB', rfl⟩ := hG
  exact ⟨B + B', fun i => Submodule.add_mem _ (hB i) (hB' i),
    by simp [add_mul, Finset.sum_add_distrib]⟩

omit [Fintype ι] in
theorem matrix_linear_mem_lem_1132 {γ γ' : ℝ} (h : γ ≤ γ') {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)}
    (hF : F ∈ IsCoeffAbsSumExistsPred p V γ) : F ∈ IsCoeffAbsSumExistsPred p V γ' := by
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨B, fun i => witt_subspace_mem_lem_182 (hB i) h, rfl⟩

omit [Fintype ι] in
theorem matrix_linear_mem_lem_2526 {γ γ' : ℝ} {G F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)}
    (hG : G ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ') (hF : F ∈ IsCoeffAbsSumExistsPred p V γ) :
    G * F ∈ IsCoeffAbsSumExistsPred p V (γ' + γ) := by
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨fun i => G * B i, fun i => witt_subspace_mem_lem_190 hG (hB i), by simp [Finset.mul_sum, mul_assoc]⟩

def MatrixLinearNs102 (s N : ℕ) (Q : MvPolynomial ι (MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p))) : Prop :=
  ∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ s ∧ (Q.coeff m).totalDegree ≤ N

omit [Fintype ι] in
theorem MatrixLinearNs102.mono {s s' N N' : ℕ}
    {Q : MvPolynomial ι (MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p))}
    (h : MatrixLinearNs102 p V s N Q) (hs : s ≤ s') (hN : N ≤ N') : MatrixLinearNs102 p V s' N' Q :=
  fun m hm => ⟨(h m hm).1, (h m hm).2.1.trans hs, (h m hm).2.2.trans hN⟩

omit [Fintype ι] in
theorem MatrixLinearNs102.add {s N : ℕ} {Q Q' : MvPolynomial ι (MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p))}
    (h : MatrixLinearNs102 p V s N Q) (h' : MatrixLinearNs102 p V s N Q') : MatrixLinearNs102 p V s N (Q + Q') := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rcases Finset.mem_union.1 (support_add hm) with hm | hm
  · by_cases hm' : m ∈ Q'.support
    · exact ⟨(h m hm).1, (h m hm).2.1,
        (totalDegree_add _ _).trans (max_le (h m hm).2.2 (h' m hm').2.2)⟩
    · rw [notMem_support_iff.1 hm', add_zero]
      exact h m hm
  · by_cases hm' : m ∈ Q.support
    · exact ⟨(h' m hm).1, (h' m hm).2.1,
        (totalDegree_add _ _).trans (max_le (h m hm').2.2 (h' m hm).2.2)⟩
    · rw [notMem_support_iff.1 hm', zero_add]
      exact h' m hm

omit [Fintype ι] in
theorem MatrixLinearNs102.mul {s s' N N' : ℕ}
    {Q Q' : MvPolynomial ι (MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p))}
    (h : MatrixLinearNs102 p V s N Q) (h' : MatrixLinearNs102 p V s' N' Q') :
    MatrixLinearNs102 p V (s + s') (N + N') (Q * Q') := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul Q Q' hm)
  refine ⟨fun j hj => by simp [(h a ha).1 j hj, (h' b hb).1 j hj], ?_, ?_⟩
  · rw [map_add]
    exact Nat.add_le_add (h a ha).2.1 (h' b hb).2.1
  · rw [coeff_mul]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
    by_cases hx1 : x.1 ∈ Q.support
    · by_cases hx2 : x.2 ∈ Q'.support
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (h _ hx1).2.2 (h' _ hx2).2.2)
      · rw [notMem_support_iff.1 hx2, mul_zero, totalDegree_zero]
        exact Nat.zero_le _
    · rw [notMem_support_iff.1 hx1, zero_mul, totalDegree_zero]
      exact Nat.zero_le _

omit [Fintype ι] in
theorem tot_deg_prop_of_mvpoly_poly_lem_8 (g : MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p)) :
    MatrixLinearNs102 p V 0 g.totalDegree (C g) := by
  intro m hm
  obtain rfl : m = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact mem_support_iff.1 hm (by simp [coeff_C, Ne.symm coeff_ne_zero_of_val_lem])
  exact ⟨fun _ _ => rfl, by simp, by simp [coeff_C]⟩

omit [Fintype ι] in
theorem mvpoly_poly_prop_lem_352 {l : ι} (hl : l ∉ V.dependent) :
    MatrixLinearNs102 p V 1 0 (X l : MvPolynomial ι (MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p))) := by
  intro m hm
  rw [support_X, Finset.mem_singleton] at hm
  subst hm
  refine ⟨fun j hj => ?_, by simp, ?_⟩
  · have hlj : l ≠ j := fun h => hl (h ▸ hj)
    simp [hlj]
  · simp

omit [Fintype ι] in
theorem matrix_linear_mem_of_mvpoly_poly_lem_214 {s N : ℕ} {Q : MvPolynomial ι (MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p))}
    (h : MatrixLinearNs102 p V s N Q) :
    mvpolyPolyDef_474 _ Q ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((N : ℝ) / p + s) := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_136]
  refine Submodule.sum_mem _ fun m hm => ?_
  refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (tot_deg_mem_of_mvpoly_poly_lem_22 p _ _) (deg_mem_lem_6 p _ m)) ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((Q.coeff m).totalDegree : ℝ) ≤ N := by exact_mod_cast (h m hm).2.2
  have h2 : ((m.degree : ℕ) : ℝ) ≤ s := by exact_mod_cast (h m hm).2.1
  have h3 : ((Q.coeff m).totalDegree : ℝ) / p ≤ N / p := div_le_div_of_nonneg_right h1 hp0.le
  linarith

def MatrixLinearNs64 (s N : ℕ) (κ : ℝ) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) : Prop :=
  ∃ Q, MatrixLinearNs102 p V s N Q ∧ V.primeDef_178 p ^ s * F - mvpolyPolyDef_474 _ Q ∈ IsCoeffAbsSumExistsPred p V κ

omit [Fintype ι] in
theorem MatrixLinearNs64.core_arithmetic_le_lem_78 {s N N' : ℕ} {κ κ' : ℝ} {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)}
    (h : MatrixLinearNs64 p V s N κ F) (hN : N ≤ N') (hκ : κ ≤ κ') : MatrixLinearNs64 p V s N' κ' F := by
  obtain ⟨Q, hQ, hF⟩ := h
  exact ⟨Q, MatrixLinearNs102.mono p V hQ le_rfl hN, matrix_linear_mem_lem_1132 p V hκ hF⟩

omit [Fintype ι] in
theorem mvpoly_poly_eq_lem_2146 : MatrixLinearNs64 p V 0 0 0 1 := by
  refine ⟨C 1, MatrixLinearNs102.mono p V (tot_deg_prop_of_mvpoly_poly_lem_8 p V 1) le_rfl (by simp), ?_⟩
  simpa [mvpolyPolyDef_474] using submodule_mem_lem_154 p V 0

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_of_mvpoly_poly_lem_322 (K : Type) [CommRing K] (g : MvPolynomial ι K) :
    mvpolyPolyDef_474 K (C g) = mvpolyPolyDef_314 K g := by
  simp [mvpolyPolyDef_474]

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_mem_lem_1362 (l : ι) :
    (X (polyDef_94 l) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) ∈
      IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (1 / p) := by
  have h := tot_deg_mem_of_mvpoly_poly_lem_22 p (MatrixLinearNs370.AlgClosureLoc6 p) (X l)
  simpa [mvpolyPolyDef_314] using h

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_mem_lem_446 (l : ι) :
    (X (mvpolyPolyDef_1226 l) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) ∈
      IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := by
  have h := deg_mem_lem_6 p (MatrixLinearNs370.AlgClosureLoc6 p) (Finsupp.single l 1)
  simpa [IsMvpolyPolyPrimeLePred48, Finsupp.prod_single_index] using h

omit [Fintype ι] in
theorem tot_deg_mem_lem :
    V.primeDef_178 p ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 V.Δ.totalDegree := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [witt_subspace_eq_lem_1400]
  refine witt_subspace_mem_lem_182 (abs_mem_lem_232 (tot_deg_mem_of_mvpoly_poly_lem_22 p _ _) p) ?_
  have : (((map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) V.Δ).totalDegree : ℕ) : ℝ) ≤
      V.Δ.totalDegree := by exact_mod_cast tot_deg_le_of_mvpoly_poly_lem_326 _ _
  rw [mul_div_assoc', div_le_iff₀ hp0]
  nlinarith

omit [Fintype ι] in
theorem MatrixLinearNs64.matrix_linear_prop_lem_84 {s N : ℕ} {κ : ℝ} {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)}
    (h : MatrixLinearNs64 p V s N κ F) (l : ι) :
    MatrixLinearNs64 p V s (N + 1) (κ + 1 / p) (X (polyDef_94 l) * F) := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨C (X l) * Q,
    MatrixLinearNs102.mono p V (MatrixLinearNs102.mul p V (tot_deg_prop_of_mvpoly_poly_lem_8 p V (X l)) hQ) (by omega) (by simp; omega),
    ?_⟩
  have e : V.primeDef_178 p ^ s * (X (polyDef_94 l) * F) - mvpolyPolyDef_474 _ (C (X l) * Q) =
      X (polyDef_94 l) * (V.primeDef_178 p ^ s * F - mvpolyPolyDef_474 _ Q) := by
    rw [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_322]
    simp only [mvpolyPolyDef_314, aeval_X]
    ring
  rw [e, add_comm κ]
  exact matrix_linear_mem_lem_2526 p V (matrix_linear_mem_lem_1362 p l) hF

omit [Fintype ι] in
theorem MatrixLinearNs64.tot_deg_prop_of_mvpoly_poly_lem_4 {s N M : ℕ} {κ inf_place_fld_8 R : ℝ}
    {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)} (h : MatrixLinearNs64 p V s N κ F) (hκ : 0 ≤ κ)
    (h_le_hyp_8596 : 0 ≤ inf_place_fld_8) (l : ι) (L : MvPolynomial ι (MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p)))
    (hL : MatrixLinearNs102 p V 1 M L)
    (hI : V.primeDef_178 p * X (mvpolyPolyDef_1226 l) - mvpolyPolyDef_474 _ L ∈ IsCoeffAbsSumExistsPred p V inf_place_fld_8)
    (hR : (N : ℝ) / p + s ≤ R) :
    MatrixLinearNs64 p V (s + 1) (M + N) (κ + (inf_place_fld_8 + V.Δ.totalDegree + 1 + R))
      (X (mvpolyPolyDef_1226 l) * F) := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨L * Q, MatrixLinearNs102.mono p V (MatrixLinearNs102.mul p V hL hQ) (by omega) le_rfl, ?_⟩
  have e : V.primeDef_178 p ^ (s + 1) * (X (mvpolyPolyDef_1226 l) * F) - mvpolyPolyDef_474 _ (L * Q) =
      (V.primeDef_178 p * X (mvpolyPolyDef_1226 l)) * (V.primeDef_178 p ^ s * F - mvpolyPolyDef_474 _ Q) +
        mvpolyPolyDef_474 _ Q * (V.primeDef_178 p * X (mvpolyPolyDef_1226 l) - mvpolyPolyDef_474 _ L) := by
    rw [map_mul]
    ring
  rw [e]
  have h_le_hyp_10234 : (0 : ℝ) ≤ V.Δ.totalDegree := by positivity
  have h_step_hyp_14068 : (0 : ℝ) ≤ R := le_trans (by positivity) hR
  refine matrix_linear_mem_lem_2202 p V (matrix_linear_mem_lem_1132 p V ?_
    (matrix_linear_mem_lem_2526 p V (witt_subspace_mem_lem_190 (tot_deg_mem_lem p V) (matrix_linear_mem_lem_446 p l)) hF))
    (matrix_linear_mem_lem_1132 p V ?_ (matrix_linear_mem_lem_2526 p V (matrix_linear_mem_of_mvpoly_poly_lem_214 p V hQ) hI))
  · linarith
  · linarith

omit [Fintype ι] in
theorem MatrixLinearNs64.core_arithmetic_prop_lem_18 {s N : ℕ} {κ : ℝ} {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)}
    (h : MatrixLinearNs64 p V s N κ F) :
    MatrixLinearNs64 p V (s + 1) (p * V.Δ.totalDegree + N) (V.Δ.totalDegree + κ) F := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨C (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) V.Δ ^ p) * Q,
    MatrixLinearNs102.mono p V (MatrixLinearNs102.mul p V (tot_deg_prop_of_mvpoly_poly_lem_8 p V _) hQ) (by omega) ?_, ?_⟩
  · refine Nat.add_le_add_right ((totalDegree_pow _ _).trans ?_) _
    exact Nat.mul_le_mul_left _ (tot_deg_le_of_mvpoly_poly_lem_326 _ _)
  · have e : V.primeDef_178 p ^ (s + 1) * F -
        mvpolyPolyDef_474 _ (C (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) V.Δ ^ p) * Q) =
        V.primeDef_178 p * (V.primeDef_178 p ^ s * F - mvpolyPolyDef_474 _ Q) := by
      rw [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_322, map_pow, ← witt_subspace_eq_lem_1400]
      ring
    rw [e]
    exact matrix_linear_mem_lem_2526 p V (tot_deg_mem_lem p V) hF

omit [Fintype ι] in
theorem MatrixLinearNs102.mvpoly_poly_eq_lem_14 {s N : ℕ} {Q : MvPolynomial ι (MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p))}
    (h : MatrixLinearNs102 p V s N Q) : MatrixLinearNs102 p V s N (-Q) := by
  intro m hm
  rw [support_neg] at hm
  rw [coeff_neg, totalDegree_neg]
  exact h m hm

omit [Fintype ι] in
theorem MatrixLinearNs102.core_arithmetic_prop_lem_8 {s N : ℕ} {α : Type} (t : Finset α)
    (f : α → MvPolynomial ι (MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p)))
    (h : ∀ a ∈ t, MatrixLinearNs102 p V s N (f a)) : MatrixLinearNs102 p V s N (∑ a ∈ t, f a) :=
  Finset.sum_induction f (MatrixLinearNs102 p V s N) (fun _ _ => MatrixLinearNs102.add p V)
    (fun m hm => by simp at hm) h

omit [Fintype ι] in
theorem MatrixLinearNs64.matrix_linear_prop_lem_1946 {s N : ℕ} {κ : ℝ} {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)}
    (h : MatrixLinearNs64 p V s N κ F) (l : ι) (e : ℕ) :
    MatrixLinearNs64 p V s (N + e) (κ + e / p) (X (polyDef_94 l) ^ e * F) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have h1 := MatrixLinearNs64.matrix_linear_prop_lem_84 p V ih l
    rw [pow_succ', mul_assoc]
    refine MatrixLinearNs64.core_arithmetic_le_lem_78 p V h1 (by omega) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem MatrixLinearNs64.matrix_linear_prop_of_mvpoly_poly_lem_200 {s N M : ℕ} {κ inf_place_fld_8 R : ℝ}
    {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)} (h : MatrixLinearNs64 p V s N κ F) (hκ : 0 ≤ κ)
    (h_le_hyp_8596 : 0 ≤ inf_place_fld_8) (l : ι) (L : MvPolynomial ι (MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p)))
    (hL : MatrixLinearNs102 p V 1 M L)
    (hI : V.primeDef_178 p * X (mvpolyPolyDef_1226 l) - mvpolyPolyDef_474 _ L ∈ IsCoeffAbsSumExistsPred p V inf_place_fld_8) (e : ℕ)
    (hR : ((N + e * M : ℕ) : ℝ) / p + (s + e) ≤ R) :
    MatrixLinearNs64 p V (s + e) (N + e * M) (κ + e * (inf_place_fld_8 + V.Δ.totalDegree + 1 + R))
      (X (mvpolyPolyDef_1226 l) ^ e * F) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_step_hyp_14068 : 0 ≤ R := le_trans (by positivity) hR
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have hR' : ((N + e * M : ℕ) : ℝ) / p + (s + e) ≤ R := by
      refine le_trans ?_ hR
      have : ((N + e * M : ℕ) : ℝ) ≤ ((N + (e + 1) * M : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : N + e * M ≤ N + (e + 1) * M)
      have := div_le_div_of_nonneg_right this hp0.le
      push_cast at this ⊢
      linarith
    have hκ' : 0 ≤ κ + e * (inf_place_fld_8 + V.Δ.totalDegree + 1 + R) := by positivity
    have h1 := MatrixLinearNs64.tot_deg_prop_of_mvpoly_poly_lem_4 (R := R) p V (ih hR') hκ' h_le_hyp_8596 l L hL hI
      (by push_cast at hR' ⊢; linarith)
    rw [pow_succ', mul_assoc, show s + (e + 1) = s + e + 1 by omega]
    refine MatrixLinearNs64.core_arithmetic_le_lem_78 p V h1 (by nlinarith) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem MatrixLinearNs64.tot_deg_prop_lem_6 {s N : ℕ} {κ : ℝ} {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)}
    (h : MatrixLinearNs64 p V s N κ F) (t : ℕ) :
    MatrixLinearNs64 p V (s + t) (N + t * (p * V.Δ.totalDegree)) (κ + t * V.Δ.totalDegree) F := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 := MatrixLinearNs64.core_arithmetic_prop_lem_18 p V ih
    rw [show s + (t + 1) = s + t + 1 by omega]
    refine MatrixLinearNs64.core_arithmetic_le_lem_78 p V h1 (by nlinarith) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem matrix_linear_eq_lem_876 (s N : ℕ) (κ : ℝ) : MatrixLinearNs64 p V s N κ 0 := by
  refine ⟨0, fun m hm => by simp at hm, ?_⟩
  simpa using submodule_mem_lem_154 p V κ

omit [Fintype ι] in
theorem MatrixLinearNs64.add {s N : ℕ} {κ : ℝ} {F G : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)}
    (hF : MatrixLinearNs64 p V s N κ F) (hG : MatrixLinearNs64 p V s N κ G) : MatrixLinearNs64 p V s N κ (F + G) := by
  obtain ⟨Q, hQ, h1⟩ := hF
  obtain ⟨Q', hQ', h2⟩ := hG
  refine ⟨Q + Q', MatrixLinearNs102.add p V hQ hQ', ?_⟩
  have e : V.primeDef_178 p ^ s * (F + G) - mvpolyPolyDef_474 _ (Q + Q') =
      (V.primeDef_178 p ^ s * F - mvpolyPolyDef_474 _ Q) + (V.primeDef_178 p ^ s * G - mvpolyPolyDef_474 _ Q') := by
    rw [map_add]
    ring
  rw [e]
  exact matrix_linear_mem_lem_2202 p V h1 h2

omit [Fintype ι] in
theorem MatrixLinearNs64.nat_deg_eq_lem {s N : ℕ} {κ : ℝ} {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)}
    (hF : MatrixLinearNs64 p V s N κ F) (c : MatrixLinearNs370.AlgClosureLoc6 p) : MatrixLinearNs64 p V s N κ (C c * F) := by
  obtain ⟨Q, hQ, h1⟩ := hF
  refine ⟨C (C c) * Q, MatrixLinearNs102.mono p V (MatrixLinearNs102.mul p V (tot_deg_prop_of_mvpoly_poly_lem_8 p V (C c)) hQ)
    (by omega) (by simp), ?_⟩
  have e : V.primeDef_178 p ^ s * (C c * F) - mvpolyPolyDef_474 _ (C (C c) * Q) =
      C c * (V.primeDef_178 p ^ s * F - mvpolyPolyDef_474 _ Q) := by
    rw [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_322]
    simp only [mvpolyPolyDef_314, aeval_C, algebraMap_eq]
    ring
  rw [e]
  have hc : (C c : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) ∈
      IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 0 := by
    have h2 := tot_deg_mem_of_mvpoly_poly_lem_22 (ι := ι) p (MatrixLinearNs370.AlgClosureLoc6 p) (C c)
    simpa [mvpolyPolyDef_314] using h2
  simpa using matrix_linear_mem_lem_2526 p V hc h1

def matrixLinearDef_964 (a : CombinatoricsGraphNs4 (fun _ : ι => 2)) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => 2) => v.1.2) a

def matrixLinearDef_186 (a : CombinatoricsGraphNs4 (fun _ : ι => 2)) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => 2) => 1 - v.1.2) a

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_lem_2872 (a : CombinatoricsGraphNs4 (fun _ : ι => 2)) :
    deg_ne_lem p 1 a = (matrixLinearDef_186 a : ℝ) / p + matrixLinearDef_964 a := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction with
  | zero => simp [deg_ne_lem, matrixLinearDef_186, matrixLinearDef_964]
  | single_add v e a _ _ ih =>
    have h1 : deg_ne_lem p 1 (Finsupp.single v e + a) = deg_ne_lem p 1 (Finsupp.single v e) + deg_ne_lem p 1 a :=
      map_add _ _ _
    have e1 : matrixLinearDef_964 (Finsupp.single v e + a) = e * v.1.2 + matrixLinearDef_964 a := by
      rw [matrixLinearDef_964, matrixLinearDef_964, map_add, Finsupp.weight_single, smul_eq_mul]
    have e2 : matrixLinearDef_186 (Finsupp.single v e + a) = e * (1 - v.1.2) + matrixLinearDef_186 a := by
      rw [matrixLinearDef_186, matrixLinearDef_186, map_add, Finsupp.weight_single, smul_eq_mul]
    have matrix_linear_eq_lem_9940 : deg_ne_lem p 1 (Finsupp.single v e) = e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ 2) := by
      rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]
      simp [val_iff_lem_160]
    rw [h1, ih, e1, e2, matrix_linear_eq_lem_9940]
    obtain ⟨⟨l, j⟩, hj⟩ := v
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    · push_cast
      field_simp
      ring

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_of_mvpoly_poly_lem_178 (g : MvPolynomial ι ℤ) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) g) =
      mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) g ^ p) := by
  induction g using MvPolynomial.induction_on with
  | C n =>
    have hn : ((n : MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p))) ^ p = n := by
      rw [← frobenius_def, map_intCast]
    simp [mvpolyPolyDef_314, hn]
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, add_pow_char, map_add]
  | mul_X f l hf =>
    rw [map_mul, map_mul, hf, mul_pow, map_mul]
    congr 1
    simp [IsPolynomialRingsExistsPred102, threeSiteGhzOrWittVar, mvpolyPolyDef_314, polyDef_94]

end MatrixLinearNs2460

end Arithmetic2.AbelianHeights
