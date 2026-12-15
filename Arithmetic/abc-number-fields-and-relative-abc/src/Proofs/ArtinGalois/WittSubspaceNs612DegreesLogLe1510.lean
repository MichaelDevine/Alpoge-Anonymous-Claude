import Proofs.WittSubspace.WittSubspaceNs612DescentMvpolyPolyIdealPart2
import Proofs.WittSubspace.WittSubspaceNs612LogLe1510Part2
import Proofs.WittSubspace.WittSubspaceNs60FrobeniusWittSubspaceMem

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612
open NumberField Module

private theorem log_le_lem_1510 (F : Type) [Field F] [NumberField F] : 0 ≤ discrFinrankLogDef_4 F := by
  unfold discrFinrankLogDef_4
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem finrank_log_le_lem_16 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem core_arithmetic_eq_lem_16780 : WittSubspaceStruct50 := by
  intro F _ _
  have hd := finrank_log_le_lem_16 F
  have hD : 1 ≤ 1 + discrFinrankLogDef_4 F := by linarith [log_le_lem_1510 F]
  refine ⟨by simp [mvpolyPolyIdealDef_30, finrankLogDef_14], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold mvpolyPolyIdealDef_30
    linarith [one_le_pow₀ (n := B) hd]
  · unfold artinGaloisDef_10 mvpolyPolyIdealDef_30
    ring
  · unfold mvpolyPolyIdealDef_30
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end Arithmetic2.AllDegreesForm.WittSubspaceNs612

noncomputable section
namespace Arithmetic2.Variants.CoreArithmeticNs3806
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344 Arithmetic2.AllDegreesForm
  Arithmetic2.AllDegreesForm.WittSubspaceNs612 Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4
open Arithmetic2.V.WittSubspaceNs60 (WittSubspaceNs468)

namespace ArtinGaloisDegreesNs

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem artin_galois_mem_lem_1328 {ω : ι → ℝ} {t c : ℝ} (ht : ∀ l, ω l ≤ t) (matrix_linear_exists_lem_1318 : 0 ≤ t) {Q : CoreArithmeticNs16 K dep}
    (hQ : Q ∈ IsSubmoduleAbsLePred p dep K 1 c) : Q ∈ IsSubmoduleAbsLePred p dep K ω (t * c) := by
  rw [supp_iff_lem_50] at hQ ⊢
  intro a ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hQ a ha) matrix_linear_exists_lem_1318)
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, one_mul,
      nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have h_step_hyp_42908 : 0 ≤ val_iff_lem_160 p v := by unfold val_iff_lem_160; positivity
  have := mul_le_mul_of_nonneg_right (ht v.1.1) h_step_hyp_42908
  have ha0 : (0 : ℝ) ≤ a v := Nat.cast_nonneg _
  nlinarith
end degrees

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
theorem coeff_eq_of_mvpoly_poly_lem_286 (m : ℕ) {ι : Type} (x : ArtinGaloisNs1088 p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K P) =
        eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, artin_galois_eq_lem_908, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (ideal_eq_lem_354 _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem coeff_eq_of_witt_mvpoly_lem_12 (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (wittCoeffDef_6 K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← coeff_eq_of_witt_lem_68, h, eval₂_comp_left, eval_map]
  rfl

theorem coeff_sum_eq_of_mvpoly_poly_lem_2 {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (h_step_hyp_18768 : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (h_step_hyp_18768 h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (e : σ → α) (E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem witt_mem_lem_6 (m k : ℕ) (hk : 1 ≤ k) (q : β ⊕ Unit ⊕ μ × μ) :
    IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) K (map (wittCoeffDef_6 K m) (mvpolyPolyAbsDef_8 den num e E mon q)) ∈
      submoduleAbsDef_20 p K (m + 1) k (fun i => eval₂ (WittVector.map C)
          (threeSiteGhzOrWittVar p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) K)
        (mvpolyPolyAbsDef_8 den num e E mon i)) := by
  have h := witt_mem_of_mvpoly_lem (p := p) (K := K) m k hk (mvpolyPolyAbsDef_8 den num e E mon) (fun _ => id) q
  rwa [rename_id] at h

omit [CharP K p] in
theorem witt_eq_lem_94 (n : ℕ) (l : β) :
    WittVector.map (pull p K n (Sum.inl : α ⊕ β → MvpolyPolyAbsStruct α β μ)).toRingHom (rel p K n den num l) =
      eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : MvpolyPolyAbsStruct α β μ => n) K)
          (mvpolyPolyAbsDef_8 den num e E mon (.inl l)) := by
  simp only [rel, wittMvpolyPolyDef_6, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
      witt_eq_of_mvpoly_lem,
    witt_eq_lem_182, mvpolyPolyAbsDef_8, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]
end relations

end ArtinGaloisDegreesNs

open ArtinGaloisDegreesNs in
set_option maxHeartbeats 1000000 in
theorem artin_galois_exists_lem_840 : ArtinGaloisDegreesNs := by
  intro core_arithmetic_eq_lem_14920 N n k a a' κ E hn G k' hk' p _ α β σ μ _ _ _ _ den num e u mon τ γ' t s γ hden h_step_hyp_18768
      hsurj h_le_hyp_8702 h_step_hyp_61398 polynomial_rings_eq_of_mvpoly_poly_lem_560
    h_step_hyp_14332 h_le_hyp_8336 h_coeff_hyp_50 h_step_hyp_56298 x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, -, -, h_step_hyp_56518, -⟩ := core_arithmetic_eq_lem_14920 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1)
  set S := a + a' + κ + E + k + N + G + 4 with hS
  have val_fld_6544 : S * S ≤ k' := by
    have h1 : S * S ≤ S ^ 3 := by nlinarith
    omega
  have h_le_hyp_8370 : E * N ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have h_le_hyp_7708 : (a' + G) * (κ + 2) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have h_step_hyp_19120 : k + 1 ≤ S := by omega
  have hS1 : 4 ≤ S := by omega
  have log_height_abs_le_lem : k + E * N + 2 * ((a' + G) * (κ + 2)) ≤ k' := by nlinarith
  have schemes_curves_mem_lem_272 : 1 ≤ k' := by nlinarith
  have h_le_hyp_916 : k ≤ k' := by nlinarith
  have hak : a + k + 1 ≤ k' := by nlinarith
  set c₀ := (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k with hc₀
  have h_le_hyp_1764 : a + k ≤ c₀ := by omega
  have h_le_hyp_1846 : E * N ≤ c₀ := by
    have h1 : E * N ≤ (E + 1) * (N + 1) * (κ + 1) * (a' + 1) := by
      calc E * N ≤ (E + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (E + 1) * (N + 1) * ((κ + 1) * (a' + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = _ := by ring
    omega
  have matrix_linear_exists_lem_1318 : 0 ≤ t := (h_le_hyp_8702 (.inl (.inl u))).trans (h_step_hyp_61398 (.inl u))
  have h_eq_hyp_6420 : ((k + E * N + 2 * ((a' + G) * (κ + 2)) : ℕ) : ℝ) ≤ k' := by exact_mod_cast log_height_abs_le_lem
  push_cast at h_eq_hyp_6420
  have h_le_hyp_710 : (a : ℝ) + k + 1 ≤ k' := by exact_mod_cast hak
  have h_le_hyp_11834 : (k : ℝ) ≤ k' := by exact_mod_cast h_le_hyp_916
  have h_le_hyp_14618 : ((a : ℝ) + k) ≤ c₀ := by exact_mod_cast h_le_hyp_1764
  have h_le_hyp_2292 : ((E : ℝ) * N) ≤ c₀ := by exact_mod_cast h_le_hyp_1846
  have h_step_hyp_4904 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_le_hyp_5262 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have h_lt_hyp_2124 : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  unfold WittSubspaceNs468 at h_step_hyp_14332
  obtain ⟨𝒳, h_step_hyp_1044, h_step_hyp_3118, hloc, h, infPlaceFinPlaceDiscrDef, hhom, htop⟩ := h_step_hyp_14332
  set r : ArtinGaloisNs1088 p (β ⊕ Unit ⊕ μ × μ) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MvpolyPolyAbsStruct α β μ => m + 1) := fun i =>
    eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p))
      (mvpolyPolyAbsDef_8 den num e E mon i) with hr
  set U : ℕ → Unit → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) := fun j _ =>
    IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (X (IsAbsPropPred38 (β := β) (μ := μ) u j)) ^
      IsAbsPropPred4 a G j with hU
  set ArtinGaloisNs2082 := submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) k' r with log_le_fld_16
  set Z := fun j => null p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) k' r τ γ U j with IsConvexMeasureExistsPred82
  have hx' : ∀ Q ∈ Z 3, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) x Q = 0 := hx
  set mvpoly_poly_eq_lem_126 := fun l : MvpolyPolyAbsStruct α β μ => IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (X l) with h_le_hyp_12828
  set CombinatoricsGraphNs460 := IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
    (rename (Sum.inl ∘ Sum.inl) (map (wittCoeffDef_6 (MatrixLinearNs370.AlgClosureLoc6 p) m) den)) with h_step_hyp_52604
  set CoreArithmeticNs2000 := IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
    (rename (fun s => (Sum.inl (Sum.inl (e s)) : MvpolyPolyAbsStruct α β μ)) h) with h_step_hyp_60686
  set P := pull p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (Sum.inl : α ⊕ β → MvpolyPolyAbsStruct α β μ) with hP
  have h_eq_hyp_3130 := h_step_hyp_56518 (Sum.inl : α ⊕ β → MvpolyPolyAbsStruct α β μ) Sum.inl_injective
  have hR1 : mvpoly_poly_eq_lem_126 (.inr (.inl 1)) - (1 + mvpoly_poly_eq_lem_126 (.inr (.inl 0)) * CombinatoricsGraphNs460 ^ E) ∈ ArtinGaloisNs2082 := by
    have h1 := witt_mem_lem_6 den num e E mon m k' schemes_curves_mem_lem_272 (.inr (.inl ()))
    simp only [mvpolyPolyAbsDef_8, map_sub, map_add, map_one, map_mul, map_pow, map_X, map_rename] at h1
    exact h1
  have h_le_hyp_13582 : ∀ b j, mvpoly_poly_eq_lem_126 (.inr (.inr (.inr (b, j, true)))) - (mvpoly_poly_eq_lem_126 (.inr (.inr (.inl b))) *
      IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (rename (fun s => (Sum.inl (Sum.inl (e s)) : MvpolyPolyAbsStruct α β μ))
            (monomial (mon j) (1 : MatrixLinearNs370.AlgClosureLoc6 p))) +
      mvpoly_poly_eq_lem_126 (.inr (.inl 2)) * mvpoly_poly_eq_lem_126 (.inr (.inr (.inr (b, j, false))))) ∈ ArtinGaloisNs2082 := by
    intro b j
    have h1 := witt_mem_lem_6 den num e E mon m k' schemes_curves_mem_lem_272 (.inr (.inr (b, j)))
    simp only [mvpolyPolyAbsDef_8, map_sub, map_add, map_mul, map_X, map_rename, map_monomial, map_one,
      Function.comp_def] at h1
    exact h1
  have h_mem_hyp_1184 : ∀ (ω : MvpolyPolyAbsStruct α β μ → ℝ) c A,
      A ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (ω ∘ Sum.inl) c →
      P A ∈ IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) ω c :=
          fun ω c A hA => h_eq_hyp_3130.1 ω c A hA
  have hP1 : ∀ c A, A ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 c →
      P A ∈ IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 c :=
          fun c A hA => h_eq_hyp_3130.1 1 c A hA
  have h_step_hyp_44002 : ∀ f : MvPolynomial (α ⊕ β) (MatrixLinearNs370.AlgClosureLoc6 p),
      P (IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) f) = IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (rename Sum.inl f) := h_eq_hyp_3130.2.2.2.1
  have h_step_hyp_9658 : (submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) k (rel p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) den num)).map
      P.toLinearMap ≤ ArtinGaloisNs2082 :=
    (Submodule.map_mono (artin_galois_le_of_prime_lem_20 h_le_hyp_916 _)).trans
        (h_eq_hyp_3130.2.2.2.2 (Sum.inl : β → β ⊕ Unit ⊕ μ × μ) _ r k'
      Sum.inl_injective fun l j _ => by rw [witt_eq_lem_94 den num e E mon (m + 1) l])
  have h_mem_hyp_1020 : ∀ (M : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : α ⊕ β => m + 1))
      (c : ℝ) A,
      A ∈ M * IsSubmoduleAbsLePred p (fun _ : α ⊕ β => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 c →
        P A ∈ M.map P.toLinearMap * IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1)
            (MatrixLinearNs370.AlgClosureLoc6 p) 1 c := by
    intro M c A hA
    have h1 := Submodule.mem_map_of_mem (f := P.toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl ((Submodule.map_le_iff_le_comap (f := P.toLinearMap)
      (q := IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 c)).2 fun B hB =>
          hP1 c B hB) h1
  have h_step_hyp_21866 : P (coeffDef_64 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (β := β) den) = CombinatoricsGraphNs460 := by
    rw [artin_galois_prop_of_witt_mvpoly_lem_10, h_step_hyp_44002, rename_rename]
  have h_val_hyp_196 : P (coeffDef_60 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (β := β) u) = mvpoly_poly_eq_lem_126 (.inl (.inl u)) := by
    rw [witt_mvpoly_poly_le_lem_4, h_step_hyp_44002, rename_X]
  have h_step_hyp_40060 : P (IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (rename (fun s => Sum.inl (e s)) h)) = CoreArithmeticNs2000 := by
    rw [h_step_hyp_44002, rename_rename]
    rfl
  have hX1 : ∀ l, mvpoly_poly_eq_lem_126 l ∈ IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := fun l => by
    simpa using witt_subspace_mem_lem_518 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) m (1 : MvpolyPolyAbsStruct α β μ → ℝ) l
        (by norm_num)
  have h_step_hyp_2660 : ∀ l, mvpoly_poly_eq_lem_126 l ∈ IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) τ (τ l) :=
    fun l => witt_subspace_mem_lem_518 m τ l (h_le_hyp_8702 l)
  have h_tot_deg_le_hyp_62 : (rename (Sum.inl ∘ Sum.inl : α → MvpolyPolyAbsStruct α β μ)
      (map (wittCoeffDef_6 (MatrixLinearNs370.AlgClosureLoc6 p) m) den)).totalDegree ≤ N :=
    (totalDegree_rename_le _ _).trans ((tot_deg_le_of_mvpoly_poly_lem_326 _ den).trans hden)
  have h_mem_hyp_3678 : CombinatoricsGraphNs460 ∈ IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 N := by
    refine matrix_linear_le_lem_2256 ?_ (tot_deg_mem_of_mvpoly_poly_lem m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast h_tot_deg_le_hyp_62
  have h_mem_hyp_3052 : CombinatoricsGraphNs460 ∈ IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) τ (t * N) := by
    refine matrix_linear_le_lem_2256 ?_ (tot_deg_mem_of_mvpoly_poly_lem m _ τ t matrix_linear_exists_lem_1318 fun l hl => ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h_tot_deg_le_hyp_62) matrix_linear_exists_lem_1318
    · classical
      obtain ⟨l₀, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hl)
      exact h_step_hyp_61398 _
  have h_mem_hyp_4344 : CoreArithmeticNs2000 ∈ IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 κ := by
    refine matrix_linear_le_lem_2256 ?_ (tot_deg_mem_of_mvpoly_poly_lem m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans hhom.totalDegree_le
  have h_step_hyp_55056 : coeffDef_60 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (β := β) u ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => m + 1)
      (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := by
    rw [witt_mvpoly_poly_le_lem_4]
    simpa using witt_subspace_mem_lem_518 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) m (1 : α ⊕ β → ℝ) (.inl u)
        (by norm_num)
  have h_le_hyp_6554 : ∀ f, U 0 f = mvpoly_poly_eq_lem_126 (.inr (.inl 1)) := fun _ => pow_one _
  have val_fld_4958 : ∀ f, U 1 f = mvpoly_poly_eq_lem_126 (.inl (.inl u)) ^ a := fun _ => rfl
  have polynomial_rings_le_lem_644 : ∀ f, U 2 f = mvpoly_poly_eq_lem_126 (.inr (.inl 2)) ^ G := fun _ => rfl
  have h_mem_hyp_1966 : ∀ Q ∈ 𝒳, P Q ∈ Z 2 := by
    intro Q hQ
    obtain ⟨B, hB, h_step_hyp_40938⟩ := hloc Q hQ
    have h_le_hyp_11368 : Q - coeffDef_60 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (β := β) u ^ a * B ∈
        IsSubmoduleAbsLePred p (fun _ : α ⊕ β => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (a + k) :=
      sub_mem (matrix_linear_le_lem_2256 (by linarith) (h_step_hyp_1044 hQ))
        (matrix_linear_le_lem_2256 (le_of_eq (by ring)) (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_step_hyp_55056 a) hB))
    have h_step_hyp_49020 : P (Q - coeffDef_60 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (β := β) u ^ a * B) =
        P Q - mvpoly_poly_eq_lem_126 (.inl (.inl u)) ^ a * P B := by
      rw [map_sub, map_mul, map_pow, h_val_hyp_196]
    have h_step_hyp_6388 : CombinatoricsGraphNs460 ^ E * P (Q - coeffDef_60 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (β := β) u ^ a * B) ∈
        ArtinGaloisNs2082 * IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
      have h1 := h_mem_hyp_1020 _ k _ h_step_hyp_40938
      rw [map_mul, map_pow, h_step_hyp_21866] at h1
      exact mul_le_mul' h_step_hyp_9658 le_rfl h1
    have h_step_hyp_5020 : P (Q - coeffDef_60 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (β := β) u ^ a * B) ∈ Z 1 := by
      refine witt_subspace_mem_of_submodule_lem_24 (j := 0) (matrix_linear_le_lem_2256 (by linarith) (hP1 _ _ h_le_hyp_11368)) ?_ fun f => ?_
      · have h1 := h_mem_hyp_1184 τ _ _ (artin_galois_mem_lem_1328 (ω := τ ∘ Sum.inl) (fun l => h_step_hyp_61398 l) matrix_linear_exists_lem_1318 h_le_hyp_11368)
        refine matrix_linear_le_lem_2256 ?_ h1
        nlinarith
      · rw [h_le_hyp_6554 f]
        exact witt_subspace_mem_of_submodule_lem_22 le_sup_left le_rfl
            (submodule_mem_lem_118 (N := ArtinGaloisNs2082) le_rfl (k := 0)
          (matrix_linear_mem_of_submodule_lem_104 le_rfl hR1) (hX1 _) (hP1 _ _ h_le_hyp_11368) h_step_hyp_6388 (by linarith) (by linarith)
              (by linarith))
    refine witt_subspace_mem_of_submodule_lem_24 (j := 1) (matrix_linear_le_lem_2256 h_le_hyp_11834 (hP1 _ _ (h_step_hyp_1044 hQ)))
      (matrix_linear_le_lem_2256 h_coeff_hyp_50 (h_mem_hyp_1184 τ _ _ (h_step_hyp_3118 hQ))) fun f => ?_
    rw [val_fld_4958 f, show P Q = mvpoly_poly_eq_lem_126 (.inl (.inl u)) ^ a * P B + P
        (Q - coeffDef_60 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (β := β) u ^ a * B)
      by rw [h_step_hyp_49020]; ring]
    refine add_mem ?_ (matrix_linear_mem_of_submodule_lem_104 (by linarith) (Submodule.mem_sup_right h_step_hyp_5020))
    exact witt_subspace_mem_of_submodule_lem_22 (le_sup_left.trans le_sup_left) (matrix_linear_le_lem_2256 h_le_hyp_11834)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (hP1 _ _ hB))
  have hV : 𝒳.map P.toLinearMap ≤ Z 2 := Submodule.map_le_iff_le_comap.2 fun Q hQ => h_mem_hyp_1966 Q hQ
  have h_mem_hyp_2526 : CombinatoricsGraphNs460 ^ E * CoreArithmeticNs2000 ^ a' ∈ (Z 2 ⊔ ArtinGaloisNs2082) * IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1)
      (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
    have h1 := h_mem_hyp_1020 _ k _ htop
    rw [map_mul, map_pow, map_pow, h_step_hyp_21866, h_step_hyp_40060, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup hV h_step_hyp_9658) le_rfl h1
  set α' := fun j : μ => h.coeff (mon j) with hα'
  have h_step_hyp_44062 : CoreArithmeticNs2000 = ∑ j, α' j • IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : MvpolyPolyAbsStruct α β μ))
          (monomial (mon j) (1 : MatrixLinearNs370.AlgClosureLoc6 p))) := by
    have h1 := congrArg (fun F => IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : MvpolyPolyAbsStruct α β μ)) F))
          (coeff_sum_eq_of_mvpoly_poly_lem_2 mon h_step_hyp_18768 hsurj hhom)
    simp only [map_sum, map_smul] at h1
    exact h1
  have h_step_hyp_44948 : ∀ (b : μ) (flag : Bool), ∑ j, α' j • mvpoly_poly_eq_lem_126 (.inr (.inr (.inr (b, j, flag)))) ∈
      IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 :=
    fun b flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hX1 _)
  have h_step_hyp_44066 : (1 : ℝ) ≤ κ + 2 := by linarith
  have hlast : ∀ b : μ, CombinatoricsGraphNs460 ^ E * (∑ j, α' j • mvpoly_poly_eq_lem_126 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) ∈
      Z 3 := by
    intro b
    have hrel : ∑ j, α' j • mvpoly_poly_eq_lem_126 (.inr (.inr (.inr (b, j, true)))) - (mvpoly_poly_eq_lem_126 (.inr (.inr (.inl b))) * CoreArithmeticNs2000 +
        mvpoly_poly_eq_lem_126 (.inr (.inl 2)) * ∑ j, α' j • mvpoly_poly_eq_lem_126 (.inr (.inr (.inr (b, j, false))))) ∈ ArtinGaloisNs2082 := by
      rw [h_step_hyp_44062, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
      exact Submodule.smul_mem _ _ (h_le_hyp_13582 b j)
    have hx2 : mvpoly_poly_eq_lem_126 (.inr (.inr (.inl b))) * CoreArithmeticNs2000 ∈ IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1)
        (MatrixLinearNs370.AlgClosureLoc6 p) 1 (κ + 2) :=
      matrix_linear_le_lem_2256 (by linarith) (witt_subspace_mem_lem_190 (hX1 _) h_mem_hyp_4344)
    have hz2 : mvpoly_poly_eq_lem_126 (.inr (.inl 2)) * ∑ j, α' j • mvpoly_poly_eq_lem_126 (.inr (.inr (.inr (b, j, false)))) ∈
        IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (κ + 2) :=
      matrix_linear_le_lem_2256 (by linarith) (witt_subspace_mem_lem_190 (hX1 _) (h_step_hyp_44948 b false))
    have hdiff := matrix_linear_mem_of_mvpoly_poly_lem_128 (M := ArtinGaloisNs2082) (by linarith)
        (matrix_linear_le_lem_2256 (by linarith) (h_step_hyp_44948 b true))
      (add_mem hx2 hz2) hrel (a' + G)
    refine witt_subspace_mem_of_submodule_lem_24 (j := 2) ?_ ?_ fun f => ?_
    · refine matrix_linear_le_lem_2256 ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_mem_hyp_3678 E) (abs_mem_lem_232 (h_step_hyp_44948 b true) (a' + G)))
      push_cast
      nlinarith
    · refine matrix_linear_le_lem_2256 ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_mem_hyp_3052 E) (abs_mem_lem_232 (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (matrix_linear_le_lem_2256 (polynomial_rings_eq_of_mvpoly_poly_lem_560 b j) (h_step_hyp_2660 _))) (a' + G)))
      push_cast
      nlinarith
    rw [polynomial_rings_le_lem_644 f, show CombinatoricsGraphNs460 ^ E * (∑ j, α' j • mvpoly_poly_eq_lem_126 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) =
      ((∑ j, α' j • mvpoly_poly_eq_lem_126 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) - (mvpoly_poly_eq_lem_126
          (.inr (.inr (.inl b))) * CoreArithmeticNs2000 +
        mvpoly_poly_eq_lem_126 (.inr (.inl 2)) * ∑ j, α' j • mvpoly_poly_eq_lem_126
                 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G)) * CombinatoricsGraphNs460 ^ E +
      CombinatoricsGraphNs460 ^ E * (mvpoly_poly_eq_lem_126 (.inr (.inr (.inl b))) * CoreArithmeticNs2000 +
        mvpoly_poly_eq_lem_126 (.inr (.inl 2)) * ∑ j, α' j • mvpoly_poly_eq_lem_126 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G) by ring]
    refine add_mem (matrix_linear_mem_of_submodule_lem_132 (le_sup_right.trans le_sup_left) ?_
        (matrix_linear_mem_of_submodule_lem_122 hdiff (abs_mem_lem_232 h_mem_hyp_3678 E)))
      ?_
    · push_cast
      nlinarith
    rw [add_pow, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have core_arithmetic_prop_lem_2620 : i ≤ a' + G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show ∀ y z : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : MvpolyPolyAbsStruct α β μ => m + 1),
        CombinatoricsGraphNs460 ^ E * (y ^ i * z ^ (a' + G - i) *
      ((a' + G).choose i : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : MvpolyPolyAbsStruct α β μ => m + 1))) =
        (a' + G).choose i • (CombinatoricsGraphNs460 ^ E * (y ^ i * z ^ (a' + G - i))) from fun y z => by
          rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    by_cases hi' : a' ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
      rw [show ∀ y z : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : MvpolyPolyAbsStruct α β μ => m + 1),
          CombinatoricsGraphNs460 ^ E * ((y * CoreArithmeticNs2000) ^ (a' + j) * z ^ (a' + G - (a' + j))) =
        (CombinatoricsGraphNs460 ^ E * CoreArithmeticNs2000 ^ a') * (y ^ (a' + j) * CoreArithmeticNs2000 ^ j * z ^ (a' + G - (a' + j))) from fun y
                 z => by ring]
      refine matrix_linear_mem_of_submodule_lem_132 (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_
        (matrix_linear_mem_of_submodule_lem_122 h_mem_hyp_2526 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (hX1 _) _) (abs_mem_lem_232 h_mem_hyp_4344 j))
            (abs_mem_lem_232 hz2 _)))
      have hc : ((a' + G - (a' + j) : ℕ) : ℝ) = G - j := by
        rw [Nat.cast_sub core_arithmetic_prop_lem_2620]
        push_cast
        ring
      rw [hc]
      push_cast
      have h_le_hyp_6898 : (j : ℝ) ≤ G := by exact_mod_cast (show j ≤ G by omega)
      nlinarith
    · push Not at hi'
      obtain ⟨q, hq⟩ : ∃ q, a' + G - i = G + q := ⟨a' + G - i - G, by omega⟩
      rw [hq, show ∀ y z : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : MvpolyPolyAbsStruct α β μ => m + 1),
        CombinatoricsGraphNs460 ^ E * (y ^ i * (mvpoly_poly_eq_lem_126 (.inr (.inl 2)) * z) ^ (G + q)) =
          mvpoly_poly_eq_lem_126 (.inr (.inl 2)) ^ G * (CombinatoricsGraphNs460 ^ E * y ^ i * z ^ G * (mvpoly_poly_eq_lem_126 (.inr (.inl 2)) * z) ^ q) from
                   fun y z => by ring]
      refine witt_subspace_mem_of_submodule_lem_22 (le_sup_left.trans le_sup_left) (matrix_linear_le_lem_2256 ?_)
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
          (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_mem_hyp_3678 E) (abs_mem_lem_232 hx2 i)) (abs_mem_lem_232 (h_step_hyp_44948 b false) G))
              (abs_mem_lem_232 hz2 q)))
      have h_le_hyp_134 : (i : ℝ) + G + q = a' + G := by exact_mod_cast (show i + G + q = a' + G by omega)
      nlinarith
  have h_step_hyp_41838 : ∀ l, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : MvpolyPolyAbsStruct α β μ => m + 1) x (mvpoly_poly_eq_lem_126 l) =
      (x l).coeff 0 ^ p ^ m :=
    fun l => by rw [h_le_hyp_12828, coeff_eq_of_mvpoly_poly_lem_286, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  by_contra hcon
  rw [WittVector.mul_coeff_zero] at hcon
  have h_ne_zero_hyp_1164 : (eval (fun l => x (.inl (.inl l))) den).coeff 0 ≠ 0 := left_ne_zero_of_mul hcon
  have h_matrix_det_eq_zero_hyp : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det ≠ 0 := by
    have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true)))))).symm
    rw [diff_det_eq_of_matrix_lem_6]
    exact right_ne_zero_of_mul hcon
  have hα0 : α' ≠ 0 := by
    intro h0
    apply infPlaceFinPlaceDiscrDef
    rw [coeff_sum_eq_of_mvpoly_poly_lem_2 mon h_step_hyp_18768 hsurj hhom]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show h.coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have artin_galois_le_lem_3434 : ∃ b, ∑ j, α' j * (x (.inr (.inr (.inr (b, j, true))))).coeff 0 ^ p ^ m ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have h_step_hyp_1626 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨α', hα0, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← core_arithmetic_eq_lem_7230 b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h_coeff_sum_eq_hyp_2 := RingHom.map_det (iterateFrobenius (MatrixLinearNs370.AlgClosureLoc6 p) p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0)
    have h1 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, h_coeff_sum_eq_hyp_2]
      exact h_step_hyp_1626
    exact h_matrix_det_eq_zero_hyp ((pow_eq_zero_iff hp0).1 h1)
  obtain ⟨b, hb⟩ := artin_galois_le_lem_3434
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := hx' _ (hlast b)
  rw [map_mul, map_pow, map_pow] at matrix_linear_eq_of_mvpoly_poly_lem_12
  refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_) matrix_linear_eq_of_mvpoly_poly_lem_12
  · rw [h_step_hyp_52604, coeff_eq_of_mvpoly_poly_lem_286, eval_rename]
    have h2 := pow_ne_zero (p ^ m) h_ne_zero_hyp_1164
    rw [coeff_eq_of_witt_mvpoly_lem_12] at h2
    exact h2
  · rw [map_sum]
    simp only [map_smul, smul_eq_mul, h_step_hyp_41838]
    exact hb

end Arithmetic2.Variants.CoreArithmeticNs3806

end
