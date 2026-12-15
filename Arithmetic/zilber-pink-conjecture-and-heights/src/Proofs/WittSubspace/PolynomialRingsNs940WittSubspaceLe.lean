module
public import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMemPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem witt_subspace_le_lem_692 (l : Fin 7) : wittSubspaceDef_1006 (m + 1) l ≤ m + 1 := by unfold wittSubspaceDef_1006; split_ifs <;> omega

theorem witt_subspace_lt_lem_24 (l : Fin 7) : 0 < wittSubspaceDef_1006 (m + 1) l := by unfold wittSubspaceDef_1006; split_ifs <;> omega

def polynomial_rings_eq_of_ideal_lem (m : ℕ) (l : Fin 7) : ConvexMeasureNs106 (wittSubspaceDef_1006 (m + 1)) := ⟨(l, 0), witt_subspace_lt_lem_24 l⟩

omit [Fact p.Prime] in
theorem coeff_eq_lem_426 (l : Fin 7) : (threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K l).coeff 0 = X (polynomial_rings_eq_of_ideal_lem m l) := by
  simp [threeSiteGhzOrWittVar, polynomial_rings_eq_of_ideal_lem, witt_subspace_lt_lem_24 l]

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_3378 (i : Fin 2) : IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K (X i)) = X (polynomial_rings_eq_of_ideal_lem m (i.castLE (by norm_num))) ^ p ^ m := by
  have hb : IsPolynomialRingsExistsPred102 p (primeDef_54 2 (m + 1)) K (X i) = X ⟨(i, 0), Nat.succ_pos m⟩ ^ p ^ m := by
    simp [IsPolynomialRingsExistsPred102, threeSiteGhzOrWittVar]
  rw [hb, map_pow]
  congr 1
  rw [IsCoreArithmeticEqPred10, ev]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  fin_cases i <;> exact coeff_eq_lem_426 _

theorem witt_subspace_eq_lem_2656 (z : Fin 7 → ℤ) (l : Fin 7) :
    mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K z) (X (polynomial_rings_eq_of_ideal_lem m l)) = (z l : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) + X (polynomial_rings_eq_of_ideal_lem m l) := by
  rw [mvpoly_poly_eq_lem_4, ev]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  show ((ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) (wittDef_82 p K z) + threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, coeff_eq_lem_426]
  congr 1
  show C (WittVector.constantCoeff (z l : WittVector p K)) = _
  rw [map_intCast, map_intCast]

theorem witt_subspace_eq_lem_3086 [CharP K p] (z : Fin 7 → ℤ) (l : Fin 7) :
    mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K z) (X (polynomial_rings_eq_of_ideal_lem m l) ^ p ^ m) = (z l : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) + X (polynomial_rings_eq_of_ideal_lem m l) ^ p ^ m := by
  rw [map_pow, witt_subspace_eq_lem_2656, add_pow_char_pow]
  congr 1
  have h := congrArg (ZMod.castHom (dvd_refl p) (CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))))
    (ZMod.pow_card_pow (p := p) (n := m) (z l : ZMod p))
  simpa only [map_pow, map_intCast] using h

private theorem matrix_linear_mem_lem_1114 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : ConvexMeasureNs106 dep) (k : ℕ) :
    (X v ^ k : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω (k * (ω v.1.1 * val_iff_lem_160 p v)) := by
  rw [X_pow_eq_monomial, supp_iff_lem_32]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem witt_subspace_mem_lem_566 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ θ : ℝ} {Q : CoreArithmeticNs16 K dep}
    (h : Q ∈ submoduleAbsDef_16 p dep K ω γ) (ht : θ < γ) : Q ∈ IsSubmoduleAbsLtPred6 p dep K ω θ :=
  supp_iff_lem_16.2 fun a ha => by rw [supp_iff_lem_32.1 h a ha]; exact ht

private theorem artin_galois_mem_of_prime_lem_16 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ δ : ℝ} {Q : CoreArithmeticNs16 K dep}
    (h : Q ∈ submoduleAbsDef_16 p dep K ω γ) (hγ : γ ≤ δ) : Q ∈ IsSubmoduleAbsLePred p dep K ω δ :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 h a ha).le.trans hγ

private theorem witt_subspace_mem_of_mvpoly_poly_lem_2 {σ ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} (g : σ → CoreArithmeticNs16 K dep) (w : σ → ℝ)
    (hg : ∀ s, g s ∈ IsSubmoduleAbsLePred p dep K ω (w s)) {P : MvPolynomial σ K} {γ : ℝ}
    (hP : ∀ a ∈ P.support, (a.sum fun s c => (c : ℝ) * w s) ≤ γ) : aeval g P ∈ IsSubmoduleAbsLePred p dep K ω γ := by
  classical
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ (supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 ?_ b hb).trans (hP a ha))
  simp only [Finsupp.prod, Finsupp.sum]
  induction a.support using Finset.induction_on with
  | empty => simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0
  | insert s t hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (hg s) _) ih

private theorem witt_subspace_mem_lem_2 (ω : Fin 7 → ℝ) {l : Fin 7} (hl : l ≠ 6) :
    (X (polynomial_rings_eq_of_ideal_lem m l) ^ p ^ m : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) ∈ submoduleAbsDef_16 p _ K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := matrix_linear_mem_lem_1114 (p := p) (K := K) ω (polynomial_rings_eq_of_ideal_lem m l) (p ^ m)
  have key : ((p ^ m : ℕ) : ℝ) * (ω (polynomial_rings_eq_of_ideal_lem m l).1.1 * val_iff_lem_160 p (polynomial_rings_eq_of_ideal_lem m l)) = ω l := by
    simp only [polynomial_rings_eq_of_ideal_lem, val_iff_lem_160, wittSubspaceDef_1006, hl, ↓reduceIte, zero_add, Nat.cast_pow]
    field_simp
    ring
  rwa [key] at h

theorem mvpoly_poly_le_lem_188 {l : Fin 7} (hl : l ≠ 6) : (X (polynomial_rings_eq_of_ideal_lem m l) ^ p ^ m : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) ∈ submoduleAbsDef_16 p _ K 1 1 :=
  witt_subspace_mem_lem_2 1 hl

theorem witt_subspace_mem_of_mvpoly_poly_lem_26 {f : MvPolynomial (Fin 2) K} {δ : ℕ} (hf : f.IsHomogeneous δ) {ω : Fin 7 → ℝ} {τ : ℝ}
    (h0 : ω 0 ≤ τ) (h1 : ω 1 ≤ τ) : IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K f) ∈ IsSubmoduleAbsLePred p _ K ω (τ * δ) := by
  have e := congrArg (· f) (aeval_unique ((IsCoreArithmeticEqPred10 p K m).comp (IsPolynomialRingsExistsPred102 p (primeDef_54 2 (m + 1)) K)))
  simp only [AlgHom.comp_apply] at e
  rw [e]
  refine witt_subspace_mem_of_mvpoly_poly_lem_2 _ (fun _ => τ) (fun i => ?_) fun a ha => ?_
  · show IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K (X i)) ∈ _
    rw [witt_subspace_eq_lem_3378]
    have hl : i.castLE (by norm_num : 2 ≤ 7) ≠ 6 := by fin_cases i <;> decide
    refine artin_galois_mem_of_prime_lem_16 (witt_subspace_mem_lem_2 ω hl) ?_
    fin_cases i
    · exact h0
    · exact h1
  · have hd := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hd
    rw [← hd, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem witt_subspace_mem_lem_464 {γ : ℝ} {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} (h : P ∈ IsSubmoduleAbsLePred p _ K 1 γ) : IsCoreArithmeticEqPred10 p K m P ∈ IsSubmoduleAbsLePred p _ K 1 γ := by
  rw [IsCoreArithmeticEqPred10, ev]
  refine witt_subspace_mem_of_mvpoly_poly_lem_2 _ (fun v => val_iff_lem_160 p v) (fun v => ?_) fun a ha => ?_
  · obtain ⟨⟨i, j⟩, hj⟩ := v
    have hd : wittSubspaceDef_1006 (m + 1) (i.castLE (by norm_num : 2 ≤ 7)) = m + 1 := by fin_cases i <;> rfl
    have hj' : j < wittSubspaceDef_1006 (m + 1) (i.castLE (by norm_num : 2 ≤ 7)) := by rw [hd]; exact hj
    have hu : ![threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 0, threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 1] i =
        threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K (i.castLE (by norm_num)) := by fin_cases i <;> rfl
    have h := matrix_linear_mem_lem_1114 (p := p) (K := K) (1 : Fin 7 → ℝ) ⟨(i.castLE (by norm_num : 2 ≤ 7), j), hj'⟩ 1
    rw [pow_one, Nat.cast_one, Pi.one_apply, one_mul, one_mul] at h
    refine artin_galois_mem_of_prime_lem_16 (γ := val_iff_lem_160 p (⟨(i.castLE (by norm_num : 2 ≤ 7), j), hj'⟩ : ConvexMeasureNs106 (wittSubspaceDef_1006 (m + 1)))) ?_ (le_of_eq ?_)
    · show (![threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 0, threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 1] i).coeff j ∈ _
      rw [hu]
      simpa only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hj', ↓reduceDIte] using h
    · simp only [val_iff_lem_160, hd, primeDef_54]
  · simpa [deg_ne_lem, Finsupp.weight_apply] using supp_iff_lem_50.1 h a ha

theorem witt_subspace_mem_lem_554 {ω : Fin 7 → ℝ} (h : ω 6 = 1) : (X (polynomial_rings_eq_of_ideal_lem m 6) : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) ∈ submoduleAbsDef_16 p _ K ω 1 := by
  have hx := matrix_linear_mem_lem_1114 (p := p) (K := K) ω (polynomial_rings_eq_of_ideal_lem m 6) 1
  have key : ((1 : ℕ) : ℝ) * (ω (polynomial_rings_eq_of_ideal_lem m 6).1.1 * val_iff_lem_160 p (polynomial_rings_eq_of_ideal_lem m 6)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    simp only [polynomial_rings_eq_of_ideal_lem, val_iff_lem_160, wittSubspaceDef_1006, ↓reduceIte, h, zero_add, pow_one, Nat.cast_one, one_mul]
    exact div_self hp
  rwa [key, pow_one] at hx

variable (p K m) in
def rho (v : Fin 3) : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1)) := IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K (![X 0, X 1, X 0 + X 1] v)) - X (polynomial_rings_eq_of_ideal_lem m 6)

theorem core_arithmetic_mem_lem_240 (v : Fin 3) : rho p K m v ∈ submoduleAbsDef_16 p _ K 1 1 := by
  have core_arithmetic_eq_lem_23628 : (X (polynomial_rings_eq_of_ideal_lem m 6) : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) ∈ submoduleAbsDef_16 p _ K 1 1 := witt_subspace_mem_lem_554 rfl
  have hx : ∀ i : Fin 2, IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K (X i)) ∈ submoduleAbsDef_16 p _ K 1 1 := fun i => by
    rw [witt_subspace_eq_lem_3378]
    exact mvpoly_poly_le_lem_188 (by fin_cases i <;> decide)
  fin_cases v
  · exact Submodule.sub_mem _ (hx 0) core_arithmetic_eq_lem_23628
  · exact Submodule.sub_mem _ (hx 1) core_arithmetic_eq_lem_23628
  · refine Submodule.sub_mem _ ?_ core_arithmetic_eq_lem_23628
    show IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K (X 0 + X 1)) ∈ _
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hx 0) (hx 1)

theorem artin_galois_eq_lem_2068 [CharP K p] (v : Fin 3) (z : Fin 2 → ℤ) :
    mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K (coreArithmeticDef_2004 v z)) (rho p K m v) = rho p K m v := by
  have hx : ∀ i : Fin 2, mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K (coreArithmeticDef_2004 v z)) (IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K (X i))) =
      ((z i : ℤ) : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) + IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K (X i)) := fun i => by
    rw [witt_subspace_eq_lem_3378, witt_subspace_eq_lem_3086]
    congr 2
    fin_cases i <;> fin_cases v <;> rfl
  have core_arithmetic_eq_lem_23628 : mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K (coreArithmeticDef_2004 v z)) (X (polynomial_rings_eq_of_ideal_lem m 6)) =
      ((![z 0, z 1, z 0 + z 1] v : ℤ) : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) + X (polynomial_rings_eq_of_ideal_lem m 6) := witt_subspace_eq_lem_2656 _ 6
  unfold rho
  rw [map_sub, core_arithmetic_eq_lem_23628]
  fin_cases v <;> simp at hx ⊢
  all_goals simp [hx]
  all_goals ring

theorem witt_subspace_mem_lem_548 [CharP K p] (v : Fin 3) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    rho p K m v ^ i ∈ submodulePrimeDef_12 p K m v θ := by
  have h1 : (wittSubspaceDef_564 (Finset.univ : Finset (Fin 7)) : Fin 7 → ℝ) = 1 := funext fun l => by simp [wittSubspaceDef_564]
  rw [submodulePrimeDef_12]
  refine (Submodule.mem_iInf _).2 fun z => ?_
  show mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K (coreArithmeticDef_2004 v z)) (rho p K m v ^ i) ∈ IsSubmoduleAbsLtPred6 p _ K (wittSubspaceDef_564 Finset.univ) θ
  rw [map_pow, artin_galois_eq_lem_2068, h1]
  exact witt_subspace_mem_lem_566 (by simpa using supp_abs_exists_lem_4 (core_arithmetic_mem_lem_240 (p := p) (K := K) (m := m) v) i) hi

theorem witt_subspace_mem_lem_58 {v : Fin 3} {θ : ℝ} {Q : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))} (h : Q ∈ submodulePrimeDef_12 p K m v θ)
    (R : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) : Q * R ∈ submodulePrimeDef_12 p K m v θ := by
  rw [submodulePrimeDef_12] at h ⊢
  exact (Submodule.mem_iInf _).2 fun z =>
    witt_subspace_mem_lem_166 (core_arithmetic_ne_zero_lem_34 _) ((Submodule.mem_iInf _).1 h z) R

theorem witt_subspace_mem_lem_226 [CharP K p] (v : Fin 3) {G : ℕ} {θ g σ N : ℝ} (hg : g + θ < G) (hN : G + σ ≤ N)
    {W : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))} (hW : W ∈ IsSubmoduleAbsLtPred2 p _ K 1 σ) :
    IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K (![X 0, X 1, X 0 + X 1] v)) ^ G * W ∈
      (submodulePrimeDef_12 p K m v θ ⊓ submoduleDef_258 p _ K N) ⊔ (IsSubmoduleAbsLtPred6 p _ K (wittSubspaceDef_564 {6}) g ⊓ submoduleDef_258 p _ K N) := by
  have hL : IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K (![X 0, X 1, X 0 + X 1] v)) = rho p K m v + X (polynomial_rings_eq_of_ideal_lem m 6) := by
    rw [rho, sub_add_cancel]
  have core_arithmetic_eq_lem_23628 : (X (polynomial_rings_eq_of_ideal_lem m 6) : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) ∈ submoduleAbsDef_16 p _ K 1 1 := witt_subspace_mem_lem_554 rfl
  have h_ne_zero_hyp_922 : (X (polynomial_rings_eq_of_ideal_lem m 6) : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) ∈ submoduleAbsDef_16 p _ K (wittSubspaceDef_564 {6}) 1 := witt_subspace_mem_lem_554 (by simp [wittSubspaceDef_564])
  rw [hL, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have h_le_hyp_4752 : i ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show rho p K m v ^ i * X (polynomial_rings_eq_of_ideal_lem m 6) ^ (G - i) * (G.choose i : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) * W =
    G.choose i • (rho p K m v ^ i * (X (polynomial_rings_eq_of_ideal_lem m 6) ^ (G - i) * W)) by rw [nsmul_eq_mul]; ring]
  refine nsmul_mem ?_ _
  have hT : rho p K m v ^ i * (X (polynomial_rings_eq_of_ideal_lem m 6) ^ (G - i) * W) ∈ submoduleDef_258 p _ K N := by
    have h1 := witt_subspace_mem_lem_596 (artin_galois_mem_of_prime_lem_16 (supp_abs_exists_lem_4 (core_arithmetic_mem_lem_240 (p := p) (K := K) (m := m) v) i) le_rfl)
      (witt_subspace_mem_lem_596 (artin_galois_mem_of_prime_lem_16 (supp_abs_exists_lem_4 core_arithmetic_eq_lem_23628 (G - i)) le_rfl) hW)
    refine supp_iff_lem_40.2 fun a ha => (supp_iff_lem_40.1 h1 a ha).trans_le ?_
    rw [Nat.cast_sub h_le_hyp_4752]
    linarith
  by_cases hθ : θ < i
  · exact Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨witt_subspace_mem_lem_58 (witt_subspace_mem_lem_548 v hθ) _, hT⟩)
  ·
    replace hθ := not_lt.1 hθ
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨?_, hT⟩)
    rw [mul_left_comm]
    have hg' : g < ((G - i : ℕ) : ℝ) * 1 := by
      rw [Nat.cast_sub h_le_hyp_4752]
      linarith
    have hR : rho p K m v ^ i * W ∈ IsSubmoduleAbsLePred4 p _ K (wittSubspaceDef_564 {6}) 0 :=
      supp_iff_lem_72.2 fun a _ => witt_subspace_le_lem_98 (core_arithmetic_ne_zero_lem_34 _) a
    have h := witt_subspace_mem_lem_364 (witt_subspace_mem_lem_566 (supp_abs_exists_lem_4 h_ne_zero_hyp_922 (G - i)) hg') hR
    rwa [add_zero] at h

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940
