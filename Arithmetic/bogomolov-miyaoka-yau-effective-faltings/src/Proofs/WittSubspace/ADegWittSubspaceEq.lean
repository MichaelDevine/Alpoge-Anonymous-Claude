import Proofs.MatrixLinear.AMvpolyPoly726

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

namespace WittSubspaceDegNs

section deg
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_supp_lem_14 {ω ω' : ι → ℝ} {a : CombinatoricsGraphNs4 dep} (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) :
    deg_ne_lem p ω a = deg_ne_lem p ω' a := by
  simp only [deg_ne_lem, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v core_arithmetic_eq_lem_15176 => by rw [h v core_arithmetic_eq_lem_15176]

omit [Fact p.Prime] in
theorem witt_subspace_eq_zero_lem_226 (a : CombinatoricsGraphNs4 dep) : deg_ne_lem p (0 : ι → ℝ) a = 0 := by
  simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]

theorem witt_subspace_mem_lem_378 {K : Type} [Field K] (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) {γ : ℝ} (h : deg_ne_lem p ω a ≤ γ) :
    (monomial a (1 : K) : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω γ :=
  supp_iff_lem_50.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]; exact h

theorem artin_galois_mem_of_prime_lem_34 {K : Type} [Field K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoreArithmeticNs16 K dep}
    (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) : Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h
end deg

def mvpolyPolyMvpolyDef_60 {r m : ℕ} (w : ConvexMeasureNs106 (matrixLinearDef_134 r m)) : ConvexMeasureNs106 (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 then 1 else 0, w.1.2), w.2⟩

theorem witt_subspace_eq_lem_3138 (p : ℕ) {r m : ℕ} (A : CombinatoricsGraphNs4 (matrixLinearDef_134 r m)) :
    deg_ne_lem p (1 : Fin 7 → ℝ) (Finsupp.mapDomain mvpolyPolyMvpolyDef_60 A) = deg_ne_lem p (1 : ArtinGaloisFramesNs r → ℝ) A := by
  simp only [deg_ne_lem, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · rfl
  · intro b; simp
  · intro b m1 log_sum_prod_exists_lem; exact add_smul _ _ _

def CoreArithmeticNs3744 (p r m : ℕ) : CombinatoricsGraphNs4 (matrixLinearDef_134 r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1), Finsupp.single (matrixLinearDef_972 (ArtinGaloisFramesNs.u v j)) ((ex r j - 1) * p ^ m)

theorem witt_subspace_prop_lem_220 {r m : ℕ} {v v' : Fin 3} {j j' : Fin (r ^ 2 + 1)} :
    (matrixLinearDef_972 (m := m) (ArtinGaloisFramesNs.u v' j') : ConvexMeasureNs106 (matrixLinearDef_134 r m)) = matrixLinearDef_972 (ArtinGaloisFramesNs.u v j) ↔ v' = v ∧ j' = j := by
  constructor
  · intro h
    have := congrArg (fun w : ConvexMeasureNs106 (matrixLinearDef_134 r m) => w.1.1) h
    simpa [matrixLinearDef_972] using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem witt_subspace_eq_lem_1934 (p : ℕ) {r m : ℕ} (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    CoreArithmeticNs3744 p r m (matrixLinearDef_972 (ArtinGaloisFramesNs.u v j)) = (ex r j - 1) * p ^ m := by
  simp [CoreArithmeticNs3744, Finsupp.finsetSum_apply, Finsupp.single_apply, witt_subspace_prop_lem_220, ite_and]

theorem witt_subspace_eq_zero_lem_240 (p : ℕ) {r m : ℕ} (w : ConvexMeasureNs106 (matrixLinearDef_134 r m)) (hw : ∀ v j, matrixLinearDef_972 (ArtinGaloisFramesNs.u v j) ≠ w) :
    CoreArithmeticNs3744 p r m w = 0 := by
  simp [CoreArithmeticNs3744, Finsupp.finsetSum_apply, Finsupp.single_apply, hw]

theorem witt_subspace_eq_of_prime_lem_100 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (map (Int.castRingHom K) (wittSubspaceDef_534 r)) = monomial (CoreArithmeticNs3744 p r m) 1 := by
  simp only [CoreArithmeticNs3744, monomial_sum_one, ← X_pow_eq_monomial, wittSubspaceDef_534, map_prod, map_pow, map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [IsPolynomialRingsExistsPred102, aeval_X, threeSiteGhzOrWittVar, WittVector.coeff_mk, matrixLinearDef_134, Nat.add_sub_cancel, dif_pos (Nat.succ_pos m)]
  rw [← pow_mul, mul_comm]
  rfl

end WittSubspaceDegNs

open WittSubspaceDegNs in
theorem witt_subspace_eq_lem_2162 : IsSubmodulePrimeSuppLePred := by
  intro hR h_eq_hyp_9522 p _ r s l m k Q hr hl hk h_step_hyp_9322 h_step_hyp_35454 IsConvexMeasureExistsPred82
  obtain ⟨h1, h2, h3, h4, h5⟩ := h_eq_hyp_9522 p r m hr
  set D1 : ℝ := ((2 * MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) with hD1
  set MatrixLinearNs1222 : ℕ := MatrixLinearNs1090 m * (l - (2 * s + 1)) with h_step_hyp_10242
  have norm_le_lem_480 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have he0 : (r : ℝ) + 2 ≤ 6 * (r : ℝ) ^ 4 := by
    have h_eq_hyp_9622 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h_eq_hyp_1048 : (r : ℝ) ^ 4 = r * r ^ 3 := by ring
    nlinarith
  have hD0 : (0 : ℝ) ≤ D1 := Nat.cast_nonneg _
  have h_ne_zero_hyp_1506 : (MatrixLinearNs1222 : ℝ) ≤ D1 := by
    rw [hD1]
    exact_mod_cast (show MatrixLinearNs1222 ≤ 2 * MatrixLinearNs1090 m * (l + s) by
      calc MatrixLinearNs1222 ≤ MatrixLinearNs1090 m * (2 * (l + s)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * MatrixLinearNs1090 m * (l + s) := by ring)
  have h_le_hyp_14978 : ((matrixLinearDef_1506 r s l m : ℕ) : ℝ) = 3 * (6 * (r : ℝ) ^ 4) * D1 := by
    rw [hD1]; simp only [matrixLinearDef_1506]; push_cast; ring
  have h_le_hyp_916 : ((matrixLinearDef_1506 r s l m : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  have hx : ((((r + 1) * (2 * MatrixLinearNs1090 m * (l + s)) : ℕ) : ℝ)) = ((r : ℝ) + 1) * D1 := by
    rw [hD1]; push_cast; ring
  have schemes_curves_mem_lem_272 : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold matrixLinearDef_1506
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (by unfold MatrixLinearNs1090; positivity)) (by omega))
  have PolynomialRingsNs244 : ((r : ℝ) + 2) * D1 ≤ 6 * (r : ℝ) ^ 4 * D1 := mul_le_mul_of_nonneg_right he0 hD0
  have h_finrank_le_hyp_54 : 0 ≤ (r : ℝ) * D1 := mul_nonneg (Nat.cast_nonneg _) hD0
  have matrix_linear_le_lem_796 : ∀ l' : ArtinGaloisFramesNs r, (0 : ℝ) ≤ (1 : ArtinGaloisFramesNs r → ℝ) l' := fun _ => by simp
  have hfix : ∀ b : CombinatoricsGraphNs4 (matrixLinearDef_134 r m), (∀ w ∈ b.support, w.1.1 ∉ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r))) →
      IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (monomial b 1) = monomial b 1 := by
    intro b hb
    rw [aeval_unique (IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m), aeval_monomial, monomial_eq, map_one, C_1, one_mul,
      one_mul]
    refine Finsupp.prod_congr fun w hw => ?_
    have hy := hb _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact congrArg (· ^ b w) (h3 w.1.1 w.1.2 w.2 hy.1 hy.2)
  have hab : (ArtinGaloisFramesNs.absDef_20 : ArtinGaloisFramesNs r) ≠ ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 := by simp [ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104]
  have key : ∀ a ∈ (core_arithmetic_eq_lem_8322 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m Q).support,
      IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (monomial a 1) ∈
        (Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) {mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.IsSuppAbsLePred ^ MatrixLinearNs1222} ⊔
          submoduleDef_232 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m k) * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (matrixLinearDef_1506 r s l m) := by
    intro a ha
    obtain ⟨hs1, det_eq_lem_132⟩ := h5 _ _ Q hD0 h_step_hyp_9322 h_step_hyp_35454
    have h_eq_hyp_9024 := supp_iff_lem_50.1 hs1 a ha
    have h_eq_hyp_5724 := supp_iff_lem_50.1 det_eq_lem_132 a ha
    rw [hx] at h_eq_hyp_9024
    obtain ⟨A, hA⟩ : ∃ A, A = a.filter (fun w => w.1.1 ∈ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r))) := ⟨_, rfl⟩
    obtain ⟨R, h_eq_hyp_7114⟩ : ∃ R, R = a.filter (fun w => ¬ w.1.1 ∈ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r))) := ⟨_, rfl⟩
    have h_step_hyp_24844 : A + R = a := by rw [hA, h_eq_hyp_7114]; exact Finsupp.filter_pos_add_filter_neg a _
    have h_supp_mem_hyp_40 : ∀ w ∈ A.support, w.1.1 ∈ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r)) := by
      intro w hw; rw [hA, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have h_supp_mem_hyp_36 : ∀ w ∈ R.support, w.1.1 ∉ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r)) := by
      intro w hw; rw [h_eq_hyp_7114, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have h_step_hyp_1652 : deg_ne_lem p 1 A = deg_ne_lem p (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) a := by
      rw [← h_step_hyp_24844, witt_subspace_le_lem_1044, witt_subspace_eq_of_supp_lem_14 (ω' := 0) (a := R) (fun w hw => by simp [wittSubspaceDef_564, h_supp_mem_hyp_36 w hw]),
        witt_subspace_eq_zero_lem_226, add_zero]
      exact witt_subspace_eq_of_supp_lem_14 fun w hw => by simp [wittSubspaceDef_564, h_supp_mem_hyp_40 w hw]
    have sum_eq_of_has_deriv_lem : deg_ne_lem p 1 a = deg_ne_lem p 1 A + deg_ne_lem p 1 R := by rw [← h_step_hyp_24844, witt_subspace_le_lem_1044]
    have h_le_hyp_4726 : 0 ≤ deg_ne_lem p 1 A := witt_subspace_le_lem_98 matrix_linear_le_lem_796 A
    have h_le_hyp_11380 : 0 ≤ deg_ne_lem p 1 R := witt_subspace_le_lem_98 matrix_linear_le_lem_796 R
    have h_sum_le_hyp_20 : deg_ne_lem p 1 A ≤ D1 := h_step_hyp_1652 ▸ h_eq_hyp_5724
    have hsplit : IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (monomial a 1) =
        IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (monomial A 1) * monomial R 1 := by
      have : (monomial a (1 : PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)) =
          monomial A 1 * monomial R 1 := by rw [monomial_mul, one_mul, h_step_hyp_24844]
      rw [this, map_mul, hfix R h_supp_mem_hyp_36]
    have h_nat_deg_hyp_10 : IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (monomial A 1) ∈
        IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 (6 * r ^ 4 * deg_ne_lem p 1 A) :=
      h4 _ _ h_le_hyp_4726 (witt_subspace_mem_lem_378 _ _ le_rfl)
    have h_eq_hyp_3958 : ev (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin 7 => m + 1) (matrixLinearDef_780 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m)
        (monomial (Finsupp.mapDomain mvpolyPolyMvpolyDef_60 A) 1) = IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (monomial A 1) := by
      rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index,
        aeval_unique (IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m), aeval_monomial, map_one, one_mul]
      · refine Finsupp.prod_congr fun w hw => ?_
        have hy := h_supp_mem_hyp_40 _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        show ((matrixLinearDef_780 p _ r m (mvpolyPolyMvpolyDef_60 w).1.1).coeff w.1.2) ^ A w = IsMvpolyPolyLtPred6 p _ r m (X w) ^ A w
        rcases hy with hy | hy
        · have core_arithmetic_exists_lem_718 : w = (⟨(ArtinGaloisFramesNs.absDef_20, w.1.2), w.2⟩ : ConvexMeasureNs106 (matrixLinearDef_134 r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).1
          rw [← core_arithmetic_exists_lem_718] at e
          rw [e]
          simp only [mvpolyPolyMvpolyDef_60, hy, if_neg hab]
        · have core_arithmetic_exists_lem_718 : w = (⟨(ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, w.1.2), w.2⟩ : ConvexMeasureNs106 (matrixLinearDef_134 r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).2
          rw [← core_arithmetic_exists_lem_718] at e
          rw [e]
          simp only [mvpolyPolyMvpolyDef_60, hy, if_true]
      · intro b; simp
      · intro b m1 log_sum_prod_exists_lem; exact pow_add _ _ _

    rcases IsConvexMeasureExistsPred82 a ha with hz | hz
    ·
      have hmem : IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (monomial A 1) ∈ submoduleDef_232 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m k := by
        rw [← h_eq_hyp_3958]
        unfold submoduleDef_232 submoduleAbsDef_20
        refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain mvpolyPolyMvpolyDef_60 A) 1, Submodule.mem_inf.2 ⟨?_, ?_⟩, rfl⟩
        · exact supp_iff_lem_72.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb), witt_subspace_eq_lem_3138, h_step_hyp_1652]; exact hz
        · refine witt_subspace_mem_lem_378 _ _ ?_
          rw [witt_subspace_eq_lem_3138]
          linarith
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right hmem) (witt_subspace_mem_lem_378 _ _ ?_)
      linarith
    ·
      obtain ⟨g, h_step_hyp_50890⟩ : ∃ g, g = IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) (wittSubspaceDef_534 r)) :=
        ⟨_, rfl⟩
      have hle : MatrixLinearNs1222 • CoreArithmeticNs3744 p r m ≤ R := by
        refine Finsupp.le_def.2 fun w => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
        by_cases hw : ∃ v j, matrixLinearDef_972 (ArtinGaloisFramesNs.u v j) = w
        · obtain ⟨v, j, rfl⟩ := hw
          rw [witt_subspace_eq_lem_1934, h_eq_hyp_7114, Finsupp.filter_apply, if_pos (by simp [matrixLinearDef_972])]
          by_cases he : 2 ≤ ex r j
          · calc MatrixLinearNs1222 * ((ex r j - 1) * p ^ m) = (ex r j - 1) * MatrixLinearNs1222 * p ^ m := by ring
              _ ≤ _ := hz v j he
          · have : ex r j - 1 = 0 := by omega
            simp [this]
        · push_neg at hw
          rw [witt_subspace_eq_zero_lem_240 p w hw, mul_zero]
          exact Nat.zero_le _
      obtain ⟨R', hR'⟩ : ∃ R', R' = R - MatrixLinearNs1222 • CoreArithmeticNs3744 p r m := ⟨_, rfl⟩
      have h_step_hyp_30886 : MatrixLinearNs1222 • CoreArithmeticNs3744 p r m + R' = R := by rw [hR']; exact add_tsub_cancel_of_le hle
      have h_step_hyp_24088 : (monomial R (1 : PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)) =
          g ^ MatrixLinearNs1222 * monomial R' 1 := by
        rw [h_step_hyp_50890, witt_subspace_eq_of_prime_lem_100, monomial_pow, one_pow, monomial_mul, one_mul, h_step_hyp_30886]
      have derivDef_48 : deg_ne_lem p 1 R = MatrixLinearNs1222 * deg_ne_lem p 1 (CoreArithmeticNs3744 p r m) + deg_ne_lem p 1 R' := by
        rw [← h_step_hyp_30886, witt_subspace_le_lem_1044]
        simp only [deg_ne_lem, map_nsmul, nsmul_eq_mul]
      have h_le_hyp_3492 : 0 ≤ deg_ne_lem p 1 (CoreArithmeticNs3744 p r m) := witt_subspace_le_lem_98 matrix_linear_le_lem_796 _
      have h_le_hyp_2616 : 0 ≤ deg_ne_lem p 1 R' := witt_subspace_le_lem_98 matrix_linear_le_lem_796 _
      have h_step_hyp_3866 : mvpolyPolyDef_868 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m ArtinGaloisFramesNs.IsSuppAbsLePred ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := by
        have := witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (dep := matrixLinearDef_134 r m) (K := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (fun _ => Nat.le_add_left 1 m)
          (isHomogeneous_X (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (ArtinGaloisFramesNs.IsSuppAbsLePred : ArtinGaloisFramesNs r))
        exact supp_iff_lem_50.2 fun b hb => by rw [supp_iff_lem_32.1 this b hb]; simp
      have hg : g ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 (deg_ne_lem p 1 (CoreArithmeticNs3744 p r m)) := by
        rw [h_step_hyp_50890, witt_subspace_eq_of_prime_lem_100]; exact witt_subspace_mem_lem_378 _ _ le_rfl
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range MatrixLinearNs1222, mvpolyPolyDef_868 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m ArtinGaloisFramesNs.IsSuppAbsLePred ^ i * g ^ (MatrixLinearNs1222 - 1 - i) :=
        ⟨_, rfl⟩
      have h_eq_hyp_9550 : S * (mvpolyPolyDef_868 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m ArtinGaloisFramesNs.IsSuppAbsLePred - g) = mvpolyPolyDef_868 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m ArtinGaloisFramesNs.IsSuppAbsLePred ^ MatrixLinearNs1222 - g ^ MatrixLinearNs1222 := by
        rw [hS]; exact geom_sum₂_mul _ _ _
      have h_mem_hyp_3994 : S ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 (MatrixLinearNs1222 + MatrixLinearNs1222 * deg_ne_lem p 1 (CoreArithmeticNs3744 p r m)) := by
        rw [hS]
        refine Submodule.sum_mem _ fun i mvpolyPolyMvpolyDef_162 => ?_
        have hi' : i < MatrixLinearNs1222 := Finset.mem_range.1 mvpolyPolyMvpolyDef_162
        refine artin_galois_mem_of_prime_lem_34 ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_step_hyp_3866 i) (abs_mem_lem_232 hg (MatrixLinearNs1222 - 1 - i)))
        have e1 : (i : ℝ) ≤ MatrixLinearNs1222 := by exact_mod_cast hi'.le
        have e2 : ((MatrixLinearNs1222 - 1 - i : ℕ) : ℝ) ≤ MatrixLinearNs1222 := by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right e2 h_le_hyp_3492
        linarith
      have hrel : mvpolyPolyDef_868 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m ArtinGaloisFramesNs.IsSuppAbsLePred - g ∈ submoduleDef_232 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m k := by
        have := hR p r m k 6 schemes_curves_mem_lem_272
        have core_arithmetic_eq_lem_18972 : rel r 6 = X ArtinGaloisFramesNs.IsSuppAbsLePred - wittSubspaceDef_534 r := rfl
        rw [core_arithmetic_eq_lem_18972] at this
        simp only [map_sub, map_X] at this
        rw [h_step_hyp_50890]
        exact this
      have hc : IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (monomial A 1) * monomial R' 1 ∈
          IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 (6 * r ^ 4 * deg_ne_lem p 1 A + deg_ne_lem p 1 R') :=
        witt_subspace_mem_lem_190 h_nat_deg_hyp_10 (witt_subspace_mem_lem_378 _ _ le_rfl)
      have heq : IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (monomial a 1) =
          mvpolyPolyDef_868 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m ArtinGaloisFramesNs.IsSuppAbsLePred ^ MatrixLinearNs1222 * (IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (monomial A 1) * monomial R' 1) -
          (mvpolyPolyDef_868 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m ArtinGaloisFramesNs.IsSuppAbsLePred - g) *
            (S * (IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (monomial A 1) * monomial R' 1)) := by
        rw [hsplit, h_step_hyp_24088]
        linear_combination (IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (monomial A 1) * monomial R' 1) * h_eq_hyp_9550
      have CoreArithmeticNs1878 : 6 * (r : ℝ) ^ 4 * deg_ne_lem p 1 A ≤ 6 * (r : ℝ) ^ 4 * D1 :=
        mul_le_mul_of_nonneg_left h_sum_le_hyp_20 (by positivity)
      have IsValProdExistsPred : (6 * (r : ℝ) ^ 4 - 1) * deg_ne_lem p 1 A ≤ (6 * (r : ℝ) ^ 4 - 1) * D1 :=
        mul_le_mul_of_nonneg_left h_sum_le_hyp_20 (by linarith)
      have CoreArithmeticNs3668 : 0 ≤ (MatrixLinearNs1222 : ℝ) * deg_ne_lem p 1 (CoreArithmeticNs3744 p r m) := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_3492
      rw [heq]
      refine Submodule.sub_mem _
        (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) (artin_galois_mem_of_prime_lem_34 ?_ hc))
        (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (artin_galois_mem_of_prime_lem_34 ?_ (witt_subspace_mem_lem_190 h_mem_hyp_3994 hc)))
      · rw [h_le_hyp_14978]; nlinarith
      · rw [h_le_hyp_14978]; nlinarith
  rw [← h1 Q, (core_arithmetic_eq_lem_8322 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m Q).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have h_step_hyp_18768 : (monomial a ((core_arithmetic_eq_lem_8322 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m Q).coeff a) : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)) =
      (core_arithmetic_eq_lem_8322 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m Q).coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h_step_hyp_18768, map_smul]
  exact Submodule.smul_mem _ _ (key a ha)

end Arithmetic2.A
