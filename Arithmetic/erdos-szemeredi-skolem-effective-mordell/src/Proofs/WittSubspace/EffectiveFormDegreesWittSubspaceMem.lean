module

public import Proofs.WittSubspace.EffectiveFormDefsWittMvpolyPoly

public section
namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 pull PolynomialRingsNs54 InjStruct36)

section degrees
variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] {dep : L → ℕ} {ω : L → ℝ}

private theorem witt_subspace_mem_lem_394 {g g' : ℝ} (h : g ≤ g') : IsSubmoduleAbsLePred p dep K ω g ≤ IsSubmoduleAbsLePred p dep K ω g' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

private theorem witt_subspace_mem_lem_580 {g : ℝ} (hg : 0 ≤ g) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω g := by
  have h := abs_mem_lem_232 (p := p) (ω := ω) (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact witt_subspace_mem_lem_394 hg h

private theorem witt_subspace_mem_of_submodule_lem_6 {H : Submodule K (CoreArithmeticNs16 K dep)} {g : ℝ} (hg : 0 ≤ g) {x : CoreArithmeticNs16 K dep}
    (hx : x ∈ H) : x ∈ H * IsSubmoduleAbsLePred p dep K ω g := by
  simpa using Submodule.mul_mem_mul hx (witt_subspace_mem_lem_580 (p := p) (ω := ω) hg)

private theorem witt_subspace_mem_of_submodule_lem_2 {H : Submodule K (CoreArithmeticNs16 K dep)} {g g' : ℝ} (h : g ≤ g') :
    H * IsSubmoduleAbsLePred p dep K ω g ≤ H * IsSubmoduleAbsLePred p dep K ω g' :=
  mul_le_mul' le_rfl (witt_subspace_mem_lem_394 h)

private theorem matrix_linear_mem_of_submodule_lem_122 {H : Submodule K (CoreArithmeticNs16 K dep)} {x y : CoreArithmeticNs16 K dep} {g g' : ℝ}
    (hx : x ∈ H * IsSubmoduleAbsLePred p dep K ω g) (hy : y ∈ IsSubmoduleAbsLePred p dep K ω g') :
    x * y ∈ H * IsSubmoduleAbsLePred p dep K ω (g + g') := by
  have h : H * IsSubmoduleAbsLePred p dep K ω g * IsSubmoduleAbsLePred p dep K ω g' ≤ H * IsSubmoduleAbsLePred p dep K ω (g + g') := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb => witt_subspace_mem_lem_190 ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

private theorem sum_prod_mem_lem_224 {c : ℝ} :
    ∀ {m : ℕ} {a : Fin m → CoreArithmeticNs16 K dep}, (∀ i, a i ∈ IsSubmoduleAbsLePred p dep K ω c) →
      ∏ i, a i ∈ IsSubmoduleAbsLePred p dep K ω (m * c)
  | 0, _, _ => by
    rw [Fin.prod_univ_zero, Nat.cast_zero, zero_mul]
    exact witt_subspace_mem_lem_580 le_rfl
  | m + 1, a, ha => by
    rw [Fin.prod_univ_succ, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact witt_subspace_mem_lem_190 (ha 0) (sum_prod_mem_lem_224 fun i => ha i.succ)

private theorem sum_prod_mem_of_mvpoly_poly_lem_10 {H : Submodule K (CoreArithmeticNs16 K dep)} {c : ℝ} :
    ∀ {m : ℕ} {a b : Fin m → CoreArithmeticNs16 K dep},
      (∀ i, a i ∈ IsSubmoduleAbsLePred p dep K ω c ∧ b i ∈ IsSubmoduleAbsLePred p dep K ω c ∧ a i - b i ∈ H * IsSubmoduleAbsLePred p dep K ω c) →
        ∏ i, a i - ∏ i, b i ∈ H * IsSubmoduleAbsLePred p dep K ω (m * c)
  | 0, _, _, _ => by simp
  | m + 1, a, b, h => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Nat.cast_succ, add_mul, one_mul]
    have key : a 0 * ∏ i : Fin m, a i.succ - b 0 * ∏ i : Fin m, b i.succ =
        (a 0 - b 0) * ∏ i : Fin m, a i.succ +
          (∏ i : Fin m, a i.succ - ∏ i : Fin m, b i.succ) * b 0 := by ring
    rw [key]
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm]
      exact matrix_linear_mem_of_submodule_lem_122 (h 0).2.2 (sum_prod_mem_lem_224 fun i => (h i.succ).1)
    · exact matrix_linear_mem_of_submodule_lem_122 (sum_prod_mem_of_mvpoly_poly_lem_10 fun i => h i.succ) (h 0).2.1

end degrees

section primePrimeDef_18
variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K]

omit [Fact p.Prime] in
private theorem coeff_eq_lem_118 {S : Type} [CommRing S] [Algebra K S] (z : ArtinGaloisNs1088 p L S) (l : L) :
    ev K (fun _ : L => 2) z ((threeSiteGhzOrWittVar p _ K l).coeff 0) = (z l).coeff 0 :=
  ideal_eq_lem_354 z ⟨(l, 0), two_pos⟩

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_2702 (l : L) :
    IsPolynomialRingsExistsPred102 p (fun _ : L => 2) K (X l) = (threeSiteGhzOrWittVar p (fun _ : L => 2) K l).coeff 0 ^ p := by
  simp [IsPolynomialRingsExistsPred102]

private theorem witt_subspace_eq_of_supp_coeff_lem (ω : L → ℝ) (l : L) {a : CombinatoricsGraphNs4 fun _ : L => 2}
    (ha : a ∈ ((threeSiteGhzOrWittVar p (fun _ : L => 2) K l).coeff 0 ^ p).support) : deg_ne_lem p ω a = ω l := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : ConvexMeasureNs106 (fun _ : L => 2), v = ⟨(l, 0), two_pos⟩ := ⟨_, rfl⟩
  have hu : (threeSiteGhzOrWittVar p (fun _ : L => 2) K l).coeff 0 = X v := by
    subst core_arithmetic_eq_lem_15176
    rfl
  rw [hu, X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold deg_ne_lem
  rw [Finsupp.weight_single, nsmul_eq_mul]
  subst core_arithmetic_eq_lem_15176
  simp only [val_iff_lem_160]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  field_simp
  ring

private theorem witt_subspace_mem_lem_518 (ω : L → ℝ) (l : L) :
    IsPolynomialRingsExistsPred102 p (fun _ : L => 2) K (X l) ∈ IsSubmoduleAbsLePred p _ K ω (ω l) := by
  rw [witt_subspace_eq_lem_2702]
  exact supp_iff_lem_50.2 fun a ha => (witt_subspace_eq_of_supp_coeff_lem ω l ha).le

private theorem coeff_mem_lem_30 {κ : Type} (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : L => 2)) (q : κ)
    {k : ℕ} (hk : 1 ≤ k) : (r q).coeff 0 ^ p ∈ submoduleAbsDef_20 p K 2 k r := by
  have hle : (threeSiteGhzOrWittVar p (fun _ : κ => 2) K q).coeff 0 ^ p ∈ IsSubmoduleAbsLePred p _ K 1 k :=
    supp_iff_lem_50.2 fun a ha => (witt_subspace_eq_of_supp_coeff_lem 1 q ha).trans_le
      (by rw [Pi.one_apply]; exact_mod_cast hk)
  have IsSumExistsPred28 : (threeSiteGhzOrWittVar p (fun _ : κ => 2) K q).coeff 0 ^ p ∈ IsSubmoduleAbsLePred4 p _ K 1 1 :=
    supp_iff_lem_72.2 fun a ha => (witt_subspace_eq_of_supp_coeff_lem 1 q ha).ge
  refine Submodule.mem_map.2 ⟨_, Submodule.mem_inf.2 ⟨IsSumExistsPred28, hle⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_pow, coeff_eq_lem_118]

private theorem artin_galois_le_of_prime_lem_20 {κ : Type} (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : L => 2)) {k k' : ℕ} (h : k ≤ k') :
    submoduleAbsDef_20 p K 2 k r ≤ submoduleAbsDef_20 p K 2 k' r :=
  Submodule.map_mono (inf_le_inf_left _ (witt_subspace_mem_lem_394 (by exact_mod_cast h)))

variable [CharP K p]

private theorem tot_deg_mem_of_mvpoly_poly_lem_4 (hCF : IsMvpolyPolyPrimeLePred46) (F : MvPolynomial L ℤ) :
    IsPolynomialRingsExistsPred102 p (fun _ : L => 2) K (map (Int.castRingHom K) F) ∈ IsSubmoduleAbsLePred p _ K 1 F.totalDegree := by
  obtain ⟨IsPolyCoeffNatDegLePred6, h_step_hyp_40868, -⟩ := hCF p K L F
  have h := abs_mem_lem_232 (IsPolyCoeffNatDegLePred6 F.totalDegree 1 1 le_rfl zero_le_one fun _ => le_rfl).1 p
  rw [← h_step_hyp_40868]
  change (wittMvpolyPolyDef_30 p K F).coeff 0 ^ p ∈ _
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  convert h using 1
  field_simp

end primePrimeDef_18

private theorem witt_subspace_le_lem_1176 {G G' : ℕ → ℕ} (hL : Arithmetic2.V.EffectiveForm.Lift G G') (g : ℕ) :
    g * (g * (1 + g) + g + g + 1) + g + 1 ≤ G' g := by
  have coreArithmeticDef_2274 : id ≤ G := fun b => (Nat.le_add_right b 2).trans
    ((Nat.le_self_pow (by omega) _).trans (hL.1.2 b))
  have deriv_coeff_nat_deg_le_lem_6 : g + 1 ≤ (g + 2) ^ g :=
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega) g)
  calc g * (g * (1 + g) + g + g + 1) + g + 1 ≤ (g + 1) * (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_right _ deriv_coeff_nat_deg_le_lem_6
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hL.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hL.2 g

section log_exp_le_of_norm_lem_12
variable {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_subspace_prop_of_submodule_lem_10 {Q : Type} {dep : Q → ℕ} {H : Submodule K (CoreArithmeticNs16 K dep)}
    {a e k IsSumEqPred54 : ℕ} {PolynomialRingsNs1066 matrixDef_896 CoreArithmeticNs578 U contDef_48 Y B : CoreArithmeticNs16 K dep}
    (h_le_hyp_6126 : PolynomialRingsNs1066 ∈ IsSubmoduleAbsLePred p dep K 1 1) (h_step_hyp_40174 : matrixDef_896 ∈ IsSubmoduleAbsLePred p dep K 1 1) (hxu : contDef_48 ∈ IsSubmoduleAbsLePred p dep K 1 1)
    (h_step_hyp_47186 : CoreArithmeticNs578 ∈ IsSubmoduleAbsLePred p dep K 1 IsSumEqPred54) (hY : Y ∈ IsSubmoduleAbsLePred p dep K 1 k) (hB : B ∈ IsSubmoduleAbsLePred p dep K 1 k)
    (h₀ : PolynomialRingsNs1066 - matrixDef_896 * CoreArithmeticNs578 ∈ H) (h₁ : U - contDef_48 ^ a * PolynomialRingsNs1066 ^ e ∈ H)
    (hK : CoreArithmeticNs578 ^ e * (Y - contDef_48 ^ a * B) ∈ H * IsSubmoduleAbsLePred p dep K 1 k) :
    PolynomialRingsNs1066 ^ e * Y - U * B ∈ H * IsSubmoduleAbsLePred p dep K 1 (e * (1 + IsSumEqPred54) + a + k + 1) := by
  have hc : (0 : ℝ) ≤ 1 + IsSumEqPred54 := by positivity
  have hE : (e : ℝ) ≤ e * (1 + IsSumEqPred54) := by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
          (Nat.cast_nonneg IsSumEqPred54 : (0 : ℝ) ≤ IsSumEqPred54)]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have deriv_coeff_nat_deg_le_lem_6 : PolynomialRingsNs1066 ^ e - (matrixDef_896 * CoreArithmeticNs578) ^ e ∈ H * IsSubmoduleAbsLePred p dep K 1 (e * (1 + IsSumEqPred54)) := by
    have h := sum_prod_mem_of_mvpoly_poly_lem_10 (m := e) (a := fun _ => PolynomialRingsNs1066) (b := fun _ => matrixDef_896 * CoreArithmeticNs578) fun _ =>
      ⟨witt_subspace_mem_lem_394 (by linarith [(Nat.cast_nonneg IsSumEqPred54 : (0 : ℝ) ≤ IsSumEqPred54)]) h_le_hyp_6126, witt_subspace_mem_lem_190 h_step_hyp_40174 h_step_hyp_47186,
        witt_subspace_mem_of_submodule_lem_6 hc h₀⟩
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hdiff : Y - contDef_48 ^ a * B ∈ IsSubmoduleAbsLePred p dep K 1 (a + k) := by
    refine Submodule.sub_mem _ (witt_subspace_mem_lem_394 (by linarith) hY) ?_
    simpa using witt_subspace_mem_lem_190 (abs_mem_lem_232 hxu a) hB
  have key : PolynomialRingsNs1066 ^ e * Y - U * B = (PolynomialRingsNs1066 ^ e - (matrixDef_896 * CoreArithmeticNs578) ^ e) * (Y - contDef_48 ^ a * B) +
      CoreArithmeticNs578 ^ e * (Y - contDef_48 ^ a * B) * matrixDef_896 ^ e - (U - contDef_48 ^ a * PolynomialRingsNs1066 ^ e) * B := by ring
  rw [key]
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact witt_subspace_mem_of_submodule_lem_2 (by linarith) (matrix_linear_mem_of_submodule_lem_122 deriv_coeff_nat_deg_le_lem_6 hdiff)
  · exact witt_subspace_mem_of_submodule_lem_2 (by linarith) (matrix_linear_mem_of_submodule_lem_122 hK (abs_mem_lem_232 h_step_hyp_40174 e))
  · exact witt_subspace_mem_of_submodule_lem_2 (by linarith) (matrix_linear_mem_of_submodule_lem_122 (witt_subspace_mem_of_submodule_lem_6 le_rfl h₁) hB)

variable [CharP K p]

private theorem witt_subspace_le_of_mvpoly_poly_lem_38 [Finite ι] (hCF : IsMvpolyPolyPrimeLePred46) (h_step_hyp_56518 : InjStruct36 p K 2)
    {Q κ' : Type} [Finite Q] {ρ : κ → MvPolynomial ι ℤ} {f : ι → Q} (hf : Function.Injective f)
    {f' : κ → κ'} (hf' : Function.Injective f') (r' : ArtinGaloisNs1088 p κ' (MatrixLinearNs166 K 2 Q))
    (hr' : ∀ b, r' (f' b) = aeval (fun l => threeSiteGhzOrWittVar p _ K (f l)) (ρ b)) (k : ℕ) :
    (submoduleDef_74 p K ρ k).map (pull p K 2 f).toLinearMap ≤ submoduleAbsDef_20 p K 2 k r' * IsSubmoduleAbsLePred p _ K 1 k := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite Q
  rw [submoduleDef_74, Submodule.map_mul]
  refine mul_le_mul' ((h_step_hyp_56518 f hf).2.2.2.2 f' _ r' k hf' fun b j hj => ?_)
    (Submodule.map_le_iff_le_comap.2 fun A hA => (h_step_hyp_56518 f hf).1 1 k A hA)
  rw [WittVector.map_coeff, hr']
  exact (hCF p K ι (ρ b)).2.2 _ (fun l => threeSiteGhzOrWittVar p _ K (f l)) j hj

private theorem coeff_eq_of_mvpoly_poly_lem_228 (hCF : IsMvpolyPolyPrimeLePred46) {d : ℕ} {ρ : κ → MvPolynomial ι ℤ}
    {E : MvPolynomial ι ℤ} {u : ι} {a e : ℕ}
    (r' : ArtinGaloisNs1088 p ((κ ⊕ Fin 2) × Fin d) (MatrixLinearNs166 K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => threeSiteGhzOrWittVar p _ K (l, q.2)) (wittMvpolyDef_28 ρ E u a e q.1))
    (q : κ ⊕ Fin 2) (i : Fin d) :
    (r' (q, i)).coeff 0 ^ p =
      IsPolynomialRingsExistsPred102 p _ K (map (Int.castRingHom K) (rename (fun l => (l, i)) (wittMvpolyDef_28 ρ E u a e q))) := by
  rw [hr', show (fun l => threeSiteGhzOrWittVar p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (l, i)) =
    threeSiteGhzOrWittVar p _ K ∘ fun l => (l, i) from rfl, ← aeval_rename]
  exact (hCF p K _ _).2.1

private theorem witt_subspace_prop_of_mvpoly_poly_lem_274 [Finite ι] (hCF : IsMvpolyPolyPrimeLePred46) (h_step_hyp_56518 : InjStruct36 p K 2) {d : ℕ}
    {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ} {u : ι} {a e k k' : ℕ}
    (r' : ArtinGaloisNs1088 p ((κ ⊕ Fin 2) × Fin d) (MatrixLinearNs166 K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => threeSiteGhzOrWittVar p _ K (l, q.2)) (wittMvpolyDef_28 ρ E u a e q.1))
    (hk : k + 1 ≤ k') (i : Fin d) {Y B : MatrixLinearNs166 K 2 ι}
    (hY : Y ∈ IsSubmoduleAbsLePred p _ K 1 k) (hB : B ∈ IsSubmoduleAbsLePred p _ K 1 k)
    (hK : mvpolyPolySubmoduleDef_26 p K E ^ e * (Y - mvpolyPolySubmoduleDef_26 p K (X u) ^ a * B) ∈ submoduleDef_74 p K ρ k) :
    IsPolynomialRingsExistsPred102 p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) Y -
            IsPolynomialRingsExistsPred102 p _ K (X (.inr 2, i)) * pull p K 2 (fun l => (.inl l, i)) B ∈
      submoduleAbsDef_20 p K 2 k' r' * IsSubmoduleAbsLePred p _ K 1 (e * (1 + E.totalDegree) + a + k + 1) := by
  have := Fintype.ofFinite ι
  set f : ι → (ι ⊕ Fin 3) × Fin d := fun l => (.inl l, i) with h_step_hyp_3754
  have hf : Function.Injective f := fun l l' h => Sum.inl_injective (congrArg Prod.fst h)
  have hP := h_step_hyp_56518 f hf
  have h_step_hyp_47186 : pull p K 2 f (IsPolynomialRingsExistsPred102 p _ K (map (Int.castRingHom K) E)) =
      IsPolynomialRingsExistsPred102 p _ K (map (Int.castRingHom K) (rename (fun l => (l, i)) (rename Sum.inl E))) := by
    rw [hP.2.2.2.1, rename_rename, map_rename]
    rfl
  have hxu : pull p K 2 f (IsPolynomialRingsExistsPred102 p _ K (X u)) = IsPolynomialRingsExistsPred102 p _ K (X (.inl u, i)) := by
    rw [hP.2.2.2.1, rename_X]
  have matrix_linear_le_lem_796 : ∀ l, IsPolynomialRingsExistsPred102 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (X l) ∈ IsSubmoduleAbsLePred p _ K 1 1 :=
    fun l => witt_subspace_mem_lem_518 1 l
  have schemes_curves_mem_lem_272 : 1 ≤ k' := by omega
  rw [(hCF p K ι E).2.1, (hCF p K ι (X u)).2.1, map_X] at hK
  refine witt_subspace_prop_of_submodule_lem_10 (matrix_linear_le_lem_796 _) (matrix_linear_le_lem_796 (.inr 0, i)) (hxu ▸ matrix_linear_le_lem_796 _)
    (hP.1 1 _ _ (tot_deg_mem_of_mvpoly_poly_lem_4 hCF E)) (hP.1 1 _ _ hY) (hP.1 1 _ _ hB) ?_ ?_ ?_
  · rw [h_step_hyp_47186]
    convert coeff_mem_lem_30 r' (.inr 0, i) schemes_curves_mem_lem_272 using 1
    rw [coeff_eq_of_mvpoly_poly_lem_228 hCF r' hr']
    simp [wittMvpolyDef_28]
  · rw [hxu]
    convert coeff_mem_lem_30 r' (.inr 1, i) schemes_curves_mem_lem_272 using 1
    rw [coeff_eq_of_mvpoly_poly_lem_228 hCF r' hr']
    simp [wittMvpolyDef_28]
  · have h := witt_subspace_le_of_mvpoly_poly_lem_38 hCF h_step_hyp_56518 hf (f' := fun b => (.inl b, i))
      (fun b b' h => Sum.inl_injective (congrArg Prod.fst h)) r'
      (fun b => by rw [hr']; exact aeval_rename _ _ _) k (Submodule.mem_map_of_mem hK)
    simp only [AlgHom.toLinearMap_apply, map_mul, map_pow, map_sub] at h
    exact mul_le_mul' (artin_galois_le_of_prime_lem_20 r' (by omega)) le_rfl h

end log_exp_le_of_norm_lem_12

section product
variable {ι κ : Type} [Finite ι] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_76 (hCF : IsMvpolyPolyPrimeLePred46) (h_step_hyp_56518 : InjStruct36 p K 2) {d : ℕ}
    {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ} {u : ι} {a e k k' : ℕ}
    (r' : ArtinGaloisNs1088 p ((κ ⊕ Fin 2) × Fin d) (MatrixLinearNs166 K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => threeSiteGhzOrWittVar p _ K (l, q.2)) (wittMvpolyDef_28 ρ E u a e q.1))
    (hk' : d * (e * (1 + E.totalDegree) + a + k + 1) + k + 1 ≤ k')
    (τ : ι ⊕ Fin 3 → ℝ) (γ' γ₀ : ℝ) (Y B : Fin d → MatrixLinearNs166 K 2 ι)
    (h_step_hyp_56102 : ∀ i, Y i ∈ IsSubmoduleAbsLePred p _ K (τ ∘ .inl) γ' ∧ Y i ∈ IsSubmoduleAbsLePred p _ K 1 k ∧ B i ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
      mvpolyPolySubmoduleDef_26 p K E ^ e * (Y i - mvpolyPolySubmoduleDef_26 p K (X u) ^ a * B i) ∈ submoduleDef_74 p K ρ k)
    (hγ : d * (γ' + e * τ (.inr 1)) ≤ γ₀) :
    ∏ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) (Y i) ∈
      IsSubmoduleAbsLePred p _ K 1 k' ⊓ IsSubmoduleAbsLePred p _ K (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) γ₀ ⊓
        (Submodule.span K {(∏ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr 2, i))) ^ 1} ⊔ submoduleAbsDef_20 p K 2 k' r') *
          IsSubmoduleAbsLePred p _ K 1 k' := by
  have := Fintype.ofFinite ι
  set f : Fin d → ι → (ι ⊕ Fin 3) × Fin d := fun i l => (.inl l, i) with h_step_hyp_3754
  have hf : ∀ i, Function.Injective (f i) :=
    fun i l l' h => Sum.inl_injective (congrArg Prod.fst h)
  set c : ℝ := e * (1 + E.totalDegree) + a + k + 1 with hc
  have hk'' : (d : ℝ) * c + k + 1 ≤ k' := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    push_cast at h
    linarith
  have he1 : (e : ℝ) ≤ e * (1 + E.totalDegree) := by
    nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
      (Nat.cast_nonneg E.totalDegree : (0 : ℝ) ≤ E.totalDegree)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have matrix_linear_le_lem_796 : ∀ l, IsPolynomialRingsExistsPred102 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (X l) ∈ IsSubmoduleAbsLePred p _ K 1 1 :=
    fun l => witt_subspace_mem_lem_518 1 l
  have hY' : ∀ i, pull p K 2 (f i) (Y i) ∈ IsSubmoduleAbsLePred p _ K 1 k :=
    fun i => (h_step_hyp_56518 _ (hf i)).1 1 _ _ (h_step_hyp_56102 i).2.1
  have hB' : ∀ i, pull p K 2 (f i) (B i) ∈ IsSubmoduleAbsLePred p _ K 1 k :=
    fun i => (h_step_hyp_56518 _ (hf i)).1 1 _ _ (h_step_hyp_56102 i).2.2.1
  have hA : ∀ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr 1, i)) ^ e * pull p K 2 (f i) (Y i) ∈ IsSubmoduleAbsLePred p _ K 1 c :=
    fun i => witt_subspace_mem_lem_394 (g := e + k) (by linarith)
      (by simpa using witt_subspace_mem_lem_190 (abs_mem_lem_232 (matrix_linear_le_lem_796 (.inr 1, i)) e) (hY' i))
  have h_step_hyp_18248 : ∀ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr 2, i)) * pull p K 2 (f i) (B i) ∈ IsSubmoduleAbsLePred p _ K 1 c :=
    fun i => witt_subspace_mem_lem_394 (by linarith) (witt_subspace_mem_lem_190 (matrix_linear_le_lem_796 _) (hB' i))
  have hdiff := sum_prod_mem_of_mvpoly_poly_lem_10 (H := submoduleAbsDef_20 p K 2 k' r') fun i => ⟨hA i, h_step_hyp_18248 i,
    witt_subspace_prop_of_mvpoly_poly_lem_274 hCF h_step_hyp_56518 r' hr' (by omega) i (h_step_hyp_56102 i).2.1 (h_step_hyp_56102 i).2.2.1 (h_step_hyp_56102 i).2.2.2⟩
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact witt_subspace_mem_lem_394 (by nlinarith) (sum_prod_mem_lem_224 hA)
  · have h_le_hyp_7494 : ∀ i, (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) ∘ f i = τ ∘ Sum.inl := fun _ => rfl
    have h := sum_prod_mem_lem_224 (c := e * τ (.inr 1) + γ') fun i =>
      witt_subspace_mem_lem_190 (abs_mem_lem_232 (witt_subspace_mem_lem_518 (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) (.inr 1, i)) e)
        ((h_step_hyp_56518 _ (hf i)).1 (fun q => τ q.1) _ _ ((h_le_hyp_7494 i).symm ▸ (h_step_hyp_56102 i).1))
    exact witt_subspace_mem_lem_394 (by linarith) h
  · have h₁ : ∏ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr 2, i)) * pull p K 2 (f i) (B i) ∈
        (Submodule.span K {(∏ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr 2, i))) ^ 1} ⊔ submoduleAbsDef_20 p K 2 k' r') *
          IsSubmoduleAbsLePred p _ K 1 k' := by
      rw [Finset.prod_mul_distrib]
      have hle : Submodule.span K {(∏ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr 2, i))) ^ 1} *
          IsSubmoduleAbsLePred p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K 1 (d * k) ≤
          (Submodule.span K {(∏ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr 2, i))) ^ 1} ⊔ submoduleAbsDef_20 p K 2 k' r') *
            IsSubmoduleAbsLePred p _ K 1 k' :=
        mul_le_mul' le_sup_left (witt_subspace_mem_lem_394 (by nlinarith))
      exact hle (Submodule.mul_mem_mul (by rw [pow_one]; exact Submodule.mem_span_singleton_self _)
        (sum_prod_mem_lem_224 hB'))
    have h₂ := mul_le_mul' (le_sup_right (a := Submodule.span K
      {(∏ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr 2, i))) ^ 1})) (witt_subspace_mem_lem_394 (g' := (k' : ℝ)) (by nlinarith)) hdiff
    convert Submodule.add_mem _ h₁ h₂ using 1
    ring

end product

theorem witt_subspace_eq_lem_646 : IsWittSubspaceEqPred20 := by
  intro hT hCF G G' hL ι κ _ _ ρ E u d a e k g hg hE k' hk' p _ K _ _ τ γ' γ Y B h_step_hyp_56102 hγ
  have h_step_hyp_56518 : InjStruct36 p K 2 := (hT p K 2).2.2.2.1
  have hsize : d * (e * (1 + E.totalDegree) + a + k + 1) + k + 1 ≤ k' := by
    refine le_trans ?_ ((witt_subspace_le_lem_1176 hL g).trans hk')
    gcongr <;> omega
  simp only [Arithmetic2.null, bot_sup_eq, sup_bot_eq, iInf_const]
  exact witt_subspace_prop_of_mvpoly_poly_lem_76 hCF h_step_hyp_56518 _ (fun _ => rfl) hsize τ γ' (γ 0) Y B h_step_hyp_56102 hγ

end Arithmetic2.CurveReduction.EffectiveForm
