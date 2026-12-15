module
public import Proofs.MatrixLinear.WittSubspaceNs1048MatrixLinearMvpoly
public import Proofs.PolynomialRings.WittSubspaceNs1048SumExistsCont
public import Proofs.MatrixLinear.WittSubspaceNs1048CountNormLt
public import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {N : ℝ}

theorem witt_subspace_le_lem_692 (m : ℕ) (l : Fin 7) : wittSubspaceDef_1006 (m + 1) l ≤ m + 1 := by unfold wittSubspaceDef_1006; split_ifs <;> omega

theorem matrix_linear_eq_of_zmod_lem_178 {z : MatrixLinearNs1650.ArtinGaloisNs1088 (ZMod (p ^ (m + 1)))} {z' : MatrixLinearNs1650.ArtinGaloisNs1088 ℤ} {ω : Fin 7 →
    ℝ} {θ : ℝ}
    (h : ∀ l, ω l ≠ 0 → z l = (z' l : ZMod (p ^ (m + 1)))) :
    submoduleDef_36 (wittSubspaceDef_1006 (m + 1)) K (submodulePrimeAbsDef p K z) ω θ = submoduleDef_36 (wittSubspaceDef_1006 (m + 1)) K (wittDef_82 p K z') ω θ := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine witt_subspace_eq_of_witt_lem_68 fun l hl => witt_eq_lem_16 ?_
  have e : ((z l).val : ℤ) ≡ z' l [ZMOD (p : ℤ) ^ (m + 1)] := by
    rw [h l hl, ZMod.val_intCast]
    exact_mod_cast Int.mod_modEq _ _
  exact e.of_dvd (pow_dvd_pow _ (witt_subspace_le_lem_692 m l))

variable (p K m N) in
def zmodSubmoduleAbsDef : CoreArithmeticNs2806 (MatrixLinearNs1650.ArtinGaloisNs1088 ℤ) → Submodule K (SubmoduleStruct50 p (wittSubspaceDef_1006 (m + 1)) K N)
  | .t z T θ => poly_deriv_ne_zero_of_inf_place_finrank_lem p _ K N (submoduleDef_36 _ K (wittDef_82 p K z) (wittSubspaceDef_564 T) (θ * N))
  | .c ω γ => poly_deriv_ne_zero_of_inf_place_finrank_lem p _ K N (IsSubmoduleAbsLtPred2 p _ K (fun l => (ω l : ℝ)) (γ * N))

theorem mvpoly_poly_deriv_exists_lem_48 (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 (MatrixLinearNs1650.ArtinGaloisNs1088 ℤ))) :
    (up (ZMod (p ^ (m + 1))) x).eval (submoduleAbsDef_8 p K (m + 1) N) = x.eval (zmodSubmoduleAbsDef p K m N) := by
  rw [up, ArtinGaloisJoinNs.map, ArtinGaloisJoinNs.matrix_linear_eq_lem_13820]
  congr 1
  funext a
  cases a with
  | t z T θ =>
    simp only [ArtinGaloisJoinNs.eval.eq_1, CoreArithmeticNs2806.map, submoduleAbsDef_8, zmodSubmoduleAbsDef]
    exact congrArg (poly_deriv_ne_zero_of_inf_place_finrank_lem p _ K N) (matrix_linear_eq_of_zmod_lem_178 (K := K) fun _ _ => rfl)
  | c ω γ => rfl

theorem matrix_linear_iff_of_submodule_lem_10 {α : Type} {f : α → Submodule K (SubmoduleStruct50 p (wittSubspaceDef_1006 (m +
    1)) K N)} {x₀ : ArtinGaloisJoinNs α} {L : List (ArtinGaloisJoinNs α)}
    {Q : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))} : Q ∈ matrix_linear_prop_lem_1924 p _ K N ((ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ L).eval f) ↔
      Q ∈ matrix_linear_prop_lem_1924 p _ K N (x₀.eval f) ∧ ∀ x ∈ L, Q ∈ matrix_linear_prop_lem_1924 p _ K N (x.eval f) := by
  induction L with
  | nil => simp [ArtinGaloisJoinNs.coreArithmeticDef_30]
  | cons x L ih =>
    rw [show ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ (x :: L) = x.sup (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ L) from rfl, ArtinGaloisJoinNs.eval.eq_2, submodule_eq_lem_64,
        Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

theorem submodule_eq_zero_lem_32 {V : Type} [AddCommGroup V] [Module K V] {A B : Submodule K V} (h : A ≤
    B) : finrankSubmoduleDef_6 A B = 0 := by
  rw [finrankSubmoduleDef_6, sup_eq_right.2 h, sub_self]

theorem core_arithmetic_ne_zero_lem_34 (T : Finset (Fin 7)) (l : Fin 7) : 0 ≤ wittSubspaceDef_564 T l :=
    by unfold wittSubspaceDef_564; split_ifs <;> norm_num

theorem matrix_linear_le_lem_1946 {y : ArtinGaloisNs1088 p (Fin 7) K} {ω ω' : Fin 7 → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    submoduleDef_36 (wittSubspaceDef_1006 (m + 1)) K y ω θ ≤ submoduleDef_36 (wittSubspaceDef_1006 (m + 1)) K y ω' θ := by
  intro Q hQ
  rw [witt_subspace_eq_zero_lem_66] at hQ ⊢
  exact fun I hI => hQ I ((sum_le_lem_1482 h I).trans hI)

theorem polynomial_rings_le_lem_632 {T T' : Finset (Fin 7)} (h : T ⊆ T') (l : Fin 7) : wittSubspaceDef_564 T l ≤ wittSubspaceDef_564 T' l := by
  unfold wittSubspaceDef_564
  by_cases hl : l ∈ T
  · simp [hl, h hl]
  · simp only [hl, ↓reduceIte]; split_ifs <;> norm_num

theorem matrix_linear_eq_of_zmod_lem_196 {z z' : MatrixLinearNs1650.ArtinGaloisNs1088 (ZMod (p ^ (m +
    1)))} {T : Finset (Fin 7)} {θ : ℝ} (h : ∀ l ∈ T, z l = z' l) :
    submoduleDef_36 (wittSubspaceDef_1006 (m + 1)) K (submodulePrimeAbsDef p K z) (wittSubspaceDef_564 T) θ = submoduleDef_36 (wittSubspaceDef_1006 (m +
        1)) K (submodulePrimeAbsDef p K z') (wittSubspaceDef_564 T) θ := by
  refine witt_subspace_eq_of_witt_lem_68 fun l hl => ?_
  have hT : l ∈ T := by_contra fun hn => hl (by simp [wittSubspaceDef_564, hn])
  simp only [submodulePrimeAbsDef, wittDef_82, h l hT]

theorem submodule_le_lem_4 : (fun l => (PolynomialRingsPointsNs.coreArithmeticDef_1960 l : ℝ)) = wittSubspaceDef_564 {4, 5, 6} := by
  funext l; fin_cases l <;> simp [PolynomialRingsPointsNs.coreArithmeticDef_1960, wittSubspaceDef_564]

private theorem matrix_linear_le_of_submodule_lem_52 {A B : Submodule K (CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1)))} (h : A ≤ B) :
    poly_deriv_ne_zero_of_inf_place_finrank_lem p _ K N B ≤ poly_deriv_ne_zero_of_inf_place_finrank_lem p _ K N A :=
  Submodule.dualAnnihilator_anti (Submodule.comap_mono h)

theorem matrix_linear_le_of_zmod_lem_8 {z z' : MatrixLinearNs1650.ArtinGaloisNs1088 (ZMod (p ^ (m +
    1)))} {T T' : Finset (Fin 7)} {θ : ℝ} (hT : T ⊆ T')
    (h : ∀ l ∈ T, z l = z' l) : submoduleAbsDef_8 p K (m + 1) N (.t z T' θ) ≤ submoduleAbsDef_8 p K (m + 1) N (.t z' T θ) := by
  refine matrix_linear_le_of_submodule_lem_52 ?_
  rw [← matrix_linear_eq_of_zmod_lem_196 h]
  exact matrix_linear_le_lem_1946 (polynomial_rings_le_lem_632 hT)

theorem matrix_linear_le_of_zmod_lem_6 {z z' : MatrixLinearNs1650.ArtinGaloisNs1088 (ZMod (p ^ (m +
    1)))} {T T' : Finset (Fin 7)} {θ θ' : ℝ} (hT : T ⊆ T')
    (h : ∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) :
    submoduleAbsDef_8 p K (m + 1) N (.t z T' θ') ≤ submoduleAbsDef_8 p K (m + 1) N (.t z' T (θ' + θ)) ⊔ submoduleAbsDef_8 p K (m +
            1) N (.c PolynomialRingsPointsNs.coreArithmeticDef_1960 θ) := by
  set S := T.filter fun l : Fin 7 => (l : ℕ) < 4
  have hS : ∀ l ∈ S, z' l = z l := fun l hl => ((Finset.mem_filter.1 hl).elim (h l)).symm
  have hw : ∀ l, wittSubspaceDef_564 T l ≤ wittSubspaceDef_564 S l + (PolynomialRingsPointsNs.coreArithmeticDef_1960 l : ℝ) := by
    intro l
    rw [congrFun submodule_le_lem_4 l]
    unfold wittSubspaceDef_564
    split_ifs with h1 h2 h3 <;> try norm_num
    exact h2 (Finset.mem_filter.2 ⟨h1, by fin_cases l <;> simp_all⟩)
  rw [submodule_iff_lem_162]
  simp only [submoduleAbsDef_8, submodule_eq_lem_64, submodule_eq_lem_38]
  rintro Q ⟨⟨h1, hO⟩, h2, -⟩
  refine ⟨?_, hO⟩
  rw [add_mul] at h1
  have h3 := witt_subspace_mem_lem_564 (fun l => NNReal.coe_nonneg _) hw h1 h2
  rw [matrix_linear_eq_of_zmod_lem_196 hS] at h3
  exact matrix_linear_le_lem_1946 (polynomial_rings_le_lem_632 ((Finset.filter_subset _ _).trans hT)) h3

theorem matrix_linear_mem_lem_316 {d B : ℕ} {ω : Fin d → ℤ} (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ B) : ω ∈ measurableDef_6 d B := by
  simp only [measurableDef_6, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  refine ⟨fun i => ⟨(ω i).toNat, by have := h i; omega⟩, funext fun i => ?_⟩
  simp [Int.toNat_of_nonneg (h i).1]

private theorem convex_measure_eq_lem_454 {A B : Type} [CommRing A] [CommRing B] (f : A →+*
    B) (v : Fin 3) (e : ℕ) (z : Fin 3 → A)
    (l : Fin 7) : f (sig v e z l) = sig v e (fun i => f (z i)) l := by
  fin_cases v <;> fin_cases l <;> simp [sig]

private theorem matrix_linear_eq_lem_6812 {A B : Type} [CommRing A] [CommRing B] (f : A →+*
    B) (v : Fin 3) (z : Fin 2 → A)
    (l : Fin 7) : f (coreArithmeticDef_2004 v z l) = coreArithmeticDef_2004 v (fun i => f (z i)) l := by
  fin_cases v <;> fin_cases l <;> simp [coreArithmeticDef_2004]

theorem mvpoly_poly_eq_lem_2256 (v : Fin 3) (e : ℕ) (ω : Fin 3 → ℤ) :
    (fun l => eval ω (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) l)) = sig v e ω := by
  funext l
  rw [convex_measure_eq_lem_454 (eval ω)]
  simp

theorem mvpoly_poly_eq_lem_42 (v : Fin 3) (ω : Fin 2 → ℤ) :
    (fun l => eval ω (coreArithmeticDef_2004 v (X : Fin 2 → MvPolynomial (Fin 2) ℤ) l)) = coreArithmeticDef_2004 v ω := by
  funext l
  rw [matrix_linear_eq_lem_6812 (eval ω)]
  simp

theorem mvpoly_poly_tot_deg_le_lem_218 (v : Fin 3) (e : ℕ) (l : Fin 7) :
    (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) l).totalDegree ≤ e + 1 := by
  have hm : ((X 1 : MvPolynomial (Fin 3) ℤ) ^ e * X 2).totalDegree ≤ e + 1 :=
    (totalDegree_mul _ _).trans (add_le_add ((totalDegree_pow _ _).trans (by simp)) (by simp))
  have hs : ((X 1 : MvPolynomial (Fin 3) ℤ) ^ e * X 2 - X 0).totalDegree ≤ e + 1 :=
    (totalDegree_sub _ _).trans (max_le hm (by simp))
  fin_cases v <;> fin_cases l <;> simp [sig] <;> first | exact hm | exact hs

theorem mvpoly_poly_tot_deg_le_lem_254 (v : Fin 3) (l : Fin 7) : (coreArithmeticDef_2004 v (X : Fin 2 →
    MvPolynomial (Fin 2) ℤ) l).totalDegree ≤ 1 := by
  fin_cases v <;> fin_cases l <;> simp [coreArithmeticDef_2004]
  exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))

theorem matrix_linear_eq_lem_3688 {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → ℤ) (l : Fin 7) :
    sig v e (fun i => (z i : A)) l = (sig v e z l : ℤ) := by
  simpa using (convex_measure_eq_lem_454 (Int.castRingHom A) v e z l).symm

theorem matrix_linear_eq_lem_8766 {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → ℤ) (l : Fin 7) :
    coreArithmeticDef_2004 v (fun i => (z i : A)) l = (coreArithmeticDef_2004 v z l : ℤ) := by
  simpa using (matrix_linear_eq_lem_6812 (Int.castRingHom A) v z l).symm

theorem matrix_linear_le_lem_688 : submoduleDef_258 p (wittSubspaceDef_1006 (m + 1)) K N ≤ IsSubmoduleAbsLePred p _ K 1 N :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_40.1 hQ a ha).le

theorem matrix_linear_eq_lem_1206 (a b : ℝ) (x : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    deg_ne_lem p ![a, b] x = a * deg_ne_lem p (wittSubspaceDef_564 {0}) x + b * deg_ne_lem p (wittSubspaceDef_564 {1}) x := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l <;> simp [wittSubspaceDef_564] <;> ring

theorem matrix_linear_eq_zero_lem_1016 : wittDef_82 p K (0 : Fin 7 → ℤ) = 0 := by
  funext l
  simp [wittDef_82]

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
