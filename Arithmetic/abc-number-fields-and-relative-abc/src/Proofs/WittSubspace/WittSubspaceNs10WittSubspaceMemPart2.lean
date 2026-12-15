import Proofs.WittSubspace.WittSubspaceNs10WittSubspaceStruct70Part2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs516

theorem witt_subspace_mem_lem_394 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : IsSubmoduleAbsLePred p dep K ω γ ≤ IsSubmoduleAbsLePred p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end WittSubspaceNs516

theorem witt_subspace_prop_lem_514 (h₁ : IsPrimeEqPred90) (h₂ : IsPrimeLePred28) (h₃ : WittSubspaceNs1050)
    (h₄ : WittSubspaceDegreesNs6)
    (h₅ : IsPrimeEqPred114) (h₆ : IsPrimeEqPred34) (h₇ : IsWittMvpolyPolyEqPred6) : IsMvpolyPolyPrimeLePred18 := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl : ι → WittSubspaceStruct70 ι s) with hψ
  have h_le_hyp_916 : k ≤ k' := by omega
  have hd : (IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k).map ψ.toLinearMap ≤
      IsSubmoduleAbsLePred p (fun _ : WittSubspaceStruct70 ι s => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
    have := (h₂ p (MatrixLinearNs370.AlgClosureLoc6 p) ι (WittSubspaceStruct70 ι s) n Sum.inl 1 1 1 k zero_le_one
        (fun _ => by simp)).1
    simpa using this
  have hd' : (IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k).map ψ.toLinearMap ≤
      IsSubmoduleAbsLePred p (fun _ : WittSubspaceStruct70 ι s => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k' :=
    hd.trans (WittSubspaceNs516.witt_subspace_mem_lem_394 p _ _ _ (by exact_mod_cast h_le_hyp_916))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C)
      (threeSiteGhzOrWittVar p (fun _ : WittSubspaceStruct70 ι s => n) (MatrixLinearNs370.AlgClosureLoc6 p))
      (mvpolyPolyMvpolyDef_82 ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i)) := fun i =>
    h₇ p ι (WittSubspaceStruct70 ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (MatrixLinearNs370.AlgClosureLoc6 p) ι (WittSubspaceStruct70 ι s) κ (WittSubspaceStruct158 κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : WittSubspaceStruct70 ι s => n) (MatrixLinearNs370.AlgClosureLoc6 p))
        (mvpolyPolyMvpolyDef_82 ρ u m i))
    h_le_hyp_916 hr
  have mvpoly_poly_coeff_eq_lem_106 := h₁ p (MatrixLinearNs370.AlgClosureLoc6 p) ι (WittSubspaceStruct70 ι s) κ (WittSubspaceStruct158 κ s) Unit n k k' s ψ _ _ τ
      (wittSubspaceDef_492 τ) γ
    (fun j => γ j / 2) (fun j _ => IsPolynomialRingsExistsPred102 p _ _ (X (u j)) ^ g j)
    (fun j _ => IsPolynomialRingsExistsPred102 p _ _ (X (IsWittSubspaceLtPred54 u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ submoduleMvpolyPolyDef_8 p n k' (mvpolyPolyMvpolyDef_82 ρ u m) (IsWittSubspaceLtPred54 u s) g (wittSubspaceDef_492 τ)
        (fun j => γ j / 2) s :=
      mvpoly_poly_coeff_eq_lem_106 (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (MatrixLinearNs370.AlgClosureLoc6 p) ι (WittSubspaceStruct70 ι s) n Sum.inl τ (wittSubspaceDef_492 τ) (1 / 2) (γ j)
        (by norm_num)
      (fun l => by simp [wittSubspaceDef_492]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (IsPolynomialRingsExistsPred102 p _ _ (X (u j)) ^ g j) = IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceStruct70 ι s => n) (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : IsWittSubspaceLtPred54 u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [IsWittSubspaceLtPred54, hj]
    rw [hb]
    refine h₄ p (WittSubspaceStruct70 ι s) (WittSubspaceStruct158 κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩)
        (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [mvpolyPolyMvpolyDef_82]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville MvPolynomial NumberField WittSubspaceNs70

private lemma polynomial_rings_le_lem_1020 {x t J L : ℝ} (matrix_eq_zero_lem_168 : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

theorem abs_eq_lem_46 : LogStruct48 := by
  intro F _ _ ι s J z u τ U V matrix_eq_zero_lem_168 hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change logHeightFinrankDef_2 (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change logHeightFinrankDef_2 (U j) ≤ 1 / 4 * (2 * J)
      exact polynomial_rings_le_lem_1020 matrix_eq_zero_lem_168 hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change logHeightFinrankDef_2 (V j) ≤ 1 / 4 * (2 * J)
      exact polynomial_rings_le_lem_1020 matrix_eq_zero_lem_168 hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville MvPolynomial NumberField WittSubspaceNs70

namespace ArtinGaloisNs60

variable {F : Type} [Field F] [NumberField F]

theorem log_height_ne_zero_lem_4 (x : 𝓞 F) : 0 ≤ logHeightFinrankDef_2 x :=
  Real.log_nonneg (le_max_left _ _)

theorem log_height_eq_zero_lem_14 : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  simp [logHeightFinrankDef_2, house]

theorem polynomial_rings_eq_zero_lem_246 : logHeightFinrankDef_2 (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [logHeightFinrankDef_2, h]

theorem coeff_exists_of_mvpoly_poly_lem_8 {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_234 {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (matrix_eq_zero_lem_168 : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : IsMvpolyPolySubmoduleLePred6 k Q J P) :
    IsMvpolyPolySubmoduleLePred6 (wittSubspaceDef_442 k) Q' (2 * J) (rename (Sum.inl : ι → WittSubspaceStruct70 ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold wittSubspaceDef_442
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * logHeightFinrankDef_2 x ≤ J → (Q' : ℝ) * logHeightFinrankDef_2 x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * logHeightFinrankDef_2 x ≤ Q * logHeightFinrankDef_2 x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (log_height_ne_zero_lem_4 x)
      linarith
    rcases coeff_exists_of_mvpoly_poly_lem_8 Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, log_height_eq_zero_lem_14]; linarith

theorem mvpoly_poly_coeff_eq_zero_lem_72 {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w)
    (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have h_step_hyp_30444 : (X y * X w : MvPolynomial σ (𝓞 F)) =
      monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, h_step_hyp_30444, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end ArtinGaloisNs60

open ArtinGaloisNs60 in
theorem tot_deg_abs_eq_lem : MvpolyPolyStruct178 := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ matrix_eq_zero_lem_168 hρ hm i
  rcases i with i | j
  · refine ⟨polynomial_rings_prop_of_mvpoly_poly_lem_234 hk hQ matrix_eq_zero_lem_168 (ρ i) (hρ i).1, ?_⟩
    simp only [mvpolyPolyMvpolyDef_82, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [mvpolyPolyMvpolyDef_82, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold wittSubspaceDef_442; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold wittSubspaceDef_442; nlinarith
    · simp only [mvpolyPolyMvpolyDef_82, Sum.elim_inr]
      rcases mvpoly_poly_coeff_eq_zero_lem_72 (m j) (x := (Sum.inl (u j) : WittSubspaceStruct70 ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, polynomial_rings_eq_zero_lem_246]; linarith
      · rw [h, log_height_eq_zero_lem_14]; linarith
    · simp [mvpolyPolyMvpolyDef_82, mvpolyPolyDef_1106, (hm j).1]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open NumberField

private theorem log_abs_le_lem_66 (a b : ℤ) : Arithmetic2.artinGaloisDef (a * b) ≤ Arithmetic2.artinGaloisDef a + Arithmetic2.artinGaloisDef b := by
  unfold Arithmetic2.artinGaloisDef
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem core_arithmetic_le_lem_3810 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    logNorm (x * y) ≤ logNorm x + logNorm y := by
  unfold logNorm
  rw [map_mul, ← add_div]
  gcongr
  exact log_abs_le_lem_66 _ _

private theorem sum_prod_le_lem_28 {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α]
    (t : Finset α)
    (f : α → 𝓞 F) : logNorm (∏ i ∈ t, f i) ≤ ∑ i ∈ t, logNorm (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [logNorm, Arithmetic2.artinGaloisDef]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (core_arithmetic_le_lem_3810 _ _).trans (add_le_add le_rfl ih)

private theorem core_arithmetic_eq_lem_22368 (k : ℕ) : (wittSubspaceDef_442 k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [wittSubspaceDef_442]

theorem core_arithmetic_le_lem_6450 : LogNormStruct6 := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk matrix_eq_zero_lem_168 hL h_mem_hyp_1966 hM h_matrix_hyp_10 hm
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_lt_hyp_660 : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, h_step_hyp_10646⟩ := h_mem_hyp_1966 j hj
    obtain ⟨-, h_step_hyp_48842, diff_on_diff_exists_lem_8, -⟩ := hm ⟨j, hj⟩
    have matrix_linear_exists_lem_288 : mvpolyPolyDef_1106 z U V (IsWittSubspaceLtPred54 u s j) = U ⟨j, hj⟩ := by simp [IsWittSubspaceLtPred54, hj, mvpolyPolyDef_1106]
    rw [matrix_linear_exists_lem_288]
    refine ⟨?_, h_step_hyp_48842, div_nonneg hγ zero_le_two, ?_⟩
    · unfold wittSubspaceDef_442
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (logNorm (U ⟨j, hj⟩) / J) := by
        refine h_step_hyp_10646.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (logNorm (U ⟨j, hj⟩) / (2 * J)) = g j * (logNorm (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [core_arithmetic_eq_lem_22368, h3]
      linarith
  · have hsum : ∑ j, logNorm (m j) ≤ J := by
      calc ∑ j, logNorm (m j) ≤ ∑ _j : Fin s, Real.log (9 * finrankExpDef_2 F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * finrankExpDef_2 F ^ 2) := by simp
        _ ≤ J := by
          by_cases h_le_hyp_4022 : 0 ≤ Real.log (9 * finrankExpDef_2 F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) h_le_hyp_4022).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc logNorm (M * ∏ j, m j) ≤ logNorm M + ∑ j, logNorm (m j) :=
          (core_arithmetic_le_lem_3810 _ _).trans (add_le_add le_rfl (sum_prod_le_lem_28 _ _))
      _ ≤ k * J + J := add_le_add h_matrix_hyp_10 hsum
      _ ≤ (wittSubspaceDef_442 k : ℝ) * (2 * J) := by
        rw [core_arithmetic_eq_lem_22368]
        nlinarith [mul_nonneg (sub_nonneg.2 schemes_curves_mem_lem_272) matrix_eq_zero_lem_168.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 schemes_curves_mem_lem_272) (sub_nonneg.2 schemes_curves_mem_lem_272)) matrix_eq_zero_lem_168.le]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end
