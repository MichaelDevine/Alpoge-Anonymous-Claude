module
public import Proofs.ArtinGalois.WittSubspaceNs344WittMvpolyPoly

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.WittSubspaceNs376
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 ArtinGaloisNs264

variable {α β σ φ : Type} {κ : ℕ}

def core_arithmetic_eq_lem_15082 (β σ : Type) (κ : ℕ) (a : α) : WittSubspaceNs764 α β σ κ := .inl (.inl a)
def mkPlacedTensor (j : Fin 3) : WittSubspaceNs764 α β σ κ := .inr (.inl j)
def coeff_abs_eq_zero_lem (b : DegStruct σ κ) : WittSubspaceNs764 α β σ κ := .inr (.inr (.inl b))
def absDef_436 (b i : DegStruct σ κ) : WittSubspaceNs764 α β σ κ := .inr (.inr (.inr (.inl (b, i))))
def polynomial_rings_eq_lem_72 (b i : DegStruct σ κ) : WittSubspaceNs764 α β σ κ := .inr (.inr (.inr (.inr (b, i))))

def mvpoly_poly_exists_lem_6 (κ : ℕ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α) (E : ℕ) :
    PolynomialRingsNs756 β σ κ → MvPolynomial (WittSubspaceNs764 α β σ κ) ℤ
  | .inl w => rename (core_arithmetic_eq_lem_15082 β σ κ) den * X (.inl (.inr w)) - rename (core_arithmetic_eq_lem_15082 β σ κ) (num w)
  | .inr (.inl j) => if j = 0 then X (mkPlacedTensor 0) - rename (core_arithmetic_eq_lem_15082 β σ κ) den else X (mkPlacedTensor 2) - (1 + X (mkPlacedTensor 1) * X (mkPlacedTensor 0) ^ E)
  | .inr (.inr (b, i)) => X (polynomial_rings_eq_lem_72 b i) - (X (coeff_abs_eq_zero_lem b) * rename (core_arithmetic_eq_lem_15082 β σ κ ∘ e) (monomial i.1 1) + X (mkPlacedTensor 2) * X (absDef_436 b i))

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def mvpolyPolySubmoduleDef_26 (p : ℕ) [Fact p.Prime] (n : ℕ) (ι : Type) : MvPolynomial ι ℤ →+* MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n ι :=
  (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)).toRingHom.comp (MvPolynomial.map (Int.castRingHom _))

theorem mvpoly_poly_eq_lem_720 {ι : Type} (F : MvPolynomial ι ℤ) :
    mvpolyPolySubmoduleDef_26 p n ι F = IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (MvPolynomial.map (Int.castRingHom _) F) := rfl

theorem mvpoly_poly_eq_lem_2224 {ι : Type} (l : ι) : mvpolyPolySubmoduleDef_26 p n ι (X l) = wittMvpolyPolyDef_44 p (MatrixLinearNs370.AlgClosureLoc6 p) n l := by
  rw [mvpoly_poly_eq_lem_720, map_X, IsPolynomialRingsExistsPred102, aeval_X, wittMvpolyPolyDef_44]

theorem coeff_eq_of_mvpoly_poly_lem_136 {ι : Type} (F : MvPolynomial ι ℤ) : mvpolyPolySubmoduleDef_26 p n ι F = aeval (wittMvpolyPolyDef_44 p (MatrixLinearNs370.AlgClosureLoc6 p) n) F := by
  have : mvpolyPolySubmoduleDef_26 p n ι = (aeval (wittMvpolyPolyDef_44 p (MatrixLinearNs370.AlgClosureLoc6 p) n) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp [mvpoly_poly_eq_lem_2224]
  exact DFunLike.congr_fun this F

theorem matrix_linear_le_lem_1172 {ι : Type} {K : Type} [Field K] {ω : ι → ℝ} {x y : ℝ} (h : x ≤ y) :
    IsSubmoduleAbsLePred p (fun _ : ι => n) K ω x ≤ IsSubmoduleAbsLePred p (fun _ : ι => n) K ω y := fun _ hA => witt_subspace_mem_of_witt_lem_2 hA h

theorem witt_subspace_le_lem_334 {ι κ' : Type} {K : Type} [Field K] {k k' : ℕ} (h : k ≤ k') (r : ArtinGaloisNs1088 p κ' (MatrixLinearNs166 K n ι)) :
    submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r := Submodule.map_mono (inf_le_inf_left _ (matrix_linear_le_lem_1172 (Nat.cast_le.2 h)))

theorem witt_subspace_mem_lem_10 {ι : Type} {K : Type} [Field K] {τ : ι → ℝ} {t₀ c : ℝ} {A : MatrixLinearNs166 K n ι} (h₀ : 0 ≤ t₀) (hτ : ∀ l, τ l ≤ t₀)
    (h : A ∈ IsSubmoduleAbsLePred p _ K 1 c) : A ∈ IsSubmoduleAbsLePred p _ K τ (t₀ * c) := by
  refine supp_iff_lem_50.2 fun a ha => (sum_le_lem_1482 hτ a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h a ha) h₀)
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem coeff_prop_of_mvpoly_poly_lem_64 [Fintype (DegStruct σ κ)] {K : Type} [CommRing K] {h : MvPolynomial σ K} (hh : h.IsHomogeneous κ) :
    h = ∑ i : DegStruct σ κ, h.coeff i.1 • monomial i.1 (1 : K) := by
  classical
  ext a
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases ha : a.degree = κ
  · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun i _ hi => if_neg fun e => hi (Subtype.ext e)) (by simp), if_pos rfl]
  · rw [hh.coeff_eq_zero ha]
    exact (Finset.sum_eq_zero fun i _ => if_neg fun e : i.1 = a => ha (e ▸ i.2)).symm

theorem witt_subspace_prop_of_witt_lem_6 {S : Type} [CommRing S] {x y : WittVector p S}
    (h : WittVector.truncate n x = WittVector.truncate n y) : PolynomialRingsNs1582 n x y := fun j hj => by
  simpa only [WittVector.coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h

theorem witt_subspace_prop_of_mvpoly_poly_lem_80 (hB : IsMvpolyPolyPrimeLePred6) [Fintype α] [Fintype β] (hn : 0 < n) (den : MvPolynomial α ℤ) :
    coeffDef_64 p (MatrixLinearNs370.AlgClosureLoc6 p) n (β := β) (up p den) = mvpolyPolySubmoduleDef_26 p n _ (rename .inl den) := by
  rw [mvpoly_poly_eq_lem_720, (hB p _ _ n hn).1, coeffDef_64, artin_galois_eq_of_witt_mvpoly_lem, aeval_rename]
  rfl

theorem witt_subspace_prop_of_mvpoly_poly_lem_366 (hT : PolynomialRingsNs54) (h3 : IsSubmodulePrimeLePred) (hB : IsMvpolyPolyPrimeLePred6) [Fintype α] [Fintype β] [Fintype (DegStruct σ κ)]
    (hn : 0 < n) {k a t E k' polynomial_rings_eq_lem_5520 : ℕ} (hk : 0 < k) {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} {e : σ → α}
    {u : φ → α} (hden : den.totalDegree ≤ k) {P : MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n (α ⊕ β)}
    {𝒳 : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n (α ⊕ β))}
    (out : SubmoduleStruct80 p (MatrixLinearNs370.AlgClosureLoc6 p) n (up p den) (fun l => up p (num l)) e u a t κ E k' P 𝒳)
    {τ : WittSubspaceNs764 α β σ κ → ℝ} {γ₀ : ℝ} {γ : ℕ → ℝ} (hτ : ∀ l, 0 ≤ τ (.inl l) ∧ τ (.inl l) ≤ k) (h_step_hyp_46566 : 0 ≤ γ₀)
    (hP : P ∈ IsSubmoduleAbsLePred p _ _ (τ ∘ .inl) γ₀) (matrixLinearDef_936 : γ 0 = k * k') (g1 : γ 1 = a * γ₀ + k * t) (g2 : 0 ≤ γ 2)
    (hy : ∀ b i, τ (polynomial_rings_eq_lem_72 b i) ≤ γ 2) (det_ne_zero_fld : 2 * (k' + k * E + κ + 1) + 2 ≤ polynomial_rings_eq_lem_5520) :
    ∃ h : MvPolynomial σ (MatrixLinearNs370.AlgClosureLoc6 p), h ≠ 0 ∧ h.IsHomogeneous κ ∧ ∀ b,
      ∑ i : DegStruct σ κ, h.coeff i.1 • mvpolyPolySubmoduleDef_26 p n _ (X (polynomial_rings_eq_lem_72 b i)) ∈
        null p (MatrixLinearNs370.AlgClosureLoc6 p) n polynomial_rings_eq_lem_5520 (fun i => aeval (threeSiteGhzOrWittVar p (fun _ => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (mvpoly_poly_exists_lem_6 κ den num e E i)) τ γ
          (card_le_lem_860 (mvpolyPolySubmoduleDef_26 p n _ (X (mkPlacedTensor 2))) fun f => mvpolyPolySubmoduleDef_26 p n _ (X (core_arithmetic_eq_lem_15082 β σ κ (u f))) ^ a) 3 := by
  obtain ⟨-, -, -, h_step_hyp_21922, -⟩ := hT p (MatrixLinearNs370.AlgClosureLoc6 p) n
  obtain ⟨pd, -, -, pb, suppCoeffSumDef_2⟩ := h_step_hyp_21922 (Sum.inl : α ⊕ β → WittSubspaceNs764 α β σ κ) Sum.inl_injective
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := hB p (MatrixLinearNs370.AlgClosureLoc6 p) (WittSubspaceNs764 α β σ κ) n hn
  obtain ⟨h, h0, hh, htop⟩ := out.top
  set π := pull p (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl : α ⊕ β → WittSubspaceNs764 α β σ κ) with hπ
  set r : ArtinGaloisNs1088 p (PolynomialRingsNs756 β σ κ) (MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n (WittSubspaceNs764 α β σ κ)) :=
    fun i => aeval (threeSiteGhzOrWittVar p (fun _ => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (mvpoly_poly_exists_lem_6 κ den num e E i) with hr
  set matrix_exists_lem_38 := k' + k * E + κ + 1 with h_mem_hyp_2636
  have IsCoreArithmeticLePred110 : (k' : ℝ) ≤ matrix_exists_lem_38 := Nat.cast_le.2 (by omega)
  have h_step_hyp_40154 : ∀ i, mvpolyPolySubmoduleDef_26 p n _ (mvpoly_poly_exists_lem_6 κ den num e E i) ∈ submoduleAbsDef_20 p _ n matrix_exists_lem_38 r := fun i => by
    rw [mvpoly_poly_eq_lem_720, mvpoly_poly_eq_lem_1986]
    exact polynomial_rings_eq_lem_4406 _ r matrix_exists_lem_38 i (by omega)
  have h_step_hyp_36176 : ∀ F, π (mvpolyPolySubmoduleDef_26 p n _ F) = mvpolyPolySubmoduleDef_26 p n _ (rename .inl F) := fun F => by
    rw [mvpoly_poly_eq_lem_720, pb, mvpoly_poly_eq_lem_720, map_rename]
  have h_step_hyp_43138 : π (coeffDef_64 p _ n (up p den)) = mvpolyPolySubmoduleDef_26 p n _ (rename (core_arithmetic_eq_lem_15082 β σ κ) den) := by
    rw [witt_subspace_prop_of_mvpoly_poly_lem_80 hB hn, h_step_hyp_36176, rename_rename]
    rfl
  have prop_fld_368 : ∀ l, π (coeffDef_60 p _ n l) = mvpolyPolySubmoduleDef_26 p n _ (X (core_arithmetic_eq_lem_15082 β σ κ l)) := fun l => by
    have : coeffDef_60 p (MatrixLinearNs370.AlgClosureLoc6 p) n (β := β) l = mvpolyPolySubmoduleDef_26 p n _ (X (.inl l)) := (mvpoly_poly_eq_lem_2224 _).symm
    rw [this, h_step_hyp_36176, rename_X]
    rfl
  have h_step_hyp_52872 : ∀ {A}, A ∈ IsSubmoduleAbsLePred p _ _ 1 k' → π A ∈ IsSubmoduleAbsLePred p _ _ 1 matrix_exists_lem_38 := fun hA => witt_subspace_mem_of_witt_lem_2 (pd 1 _ _ hA) IsCoreArithmeticLePred110
  have h_eq_hyp_7060 : (submoduleAbsDef_20 p _ n k' (rel p _ n (up p den) fun l => up p (num l))).map π.toLinearMap ≤ submoduleAbsDef_20 p _ n matrix_exists_lem_38 r := by
    refine (suppCoeffSumDef_2 Sum.inl _ r k' Sum.inl_injective fun w => ?_).trans (witt_subspace_le_lem_334 (by omega) r)
    refine witt_subspace_prop_of_witt_lem_6 ?_
    have tr : ∀ l, WittVector.truncate n (WittVector.map π.toRingHom (threeSiteGhzOrWittVar p (fun _ => n) (MatrixLinearNs370.AlgClosureLoc6 p) l)) =
        WittVector.truncate n (threeSiteGhzOrWittVar p (fun _ => n) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl l : WittSubspaceNs764 α β σ κ)) := fun l =>
      witt_eq_lem_228 (dep := fun _ => n) (fun s => threeSiteGhzOrWittVar p (fun _ => n) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl s : WittSubspaceNs764 α β σ κ)) l
    simp only [hr, rel, mvpoly_poly_exists_lem_6, artin_galois_eq_of_witt_mvpoly_lem, map_sub, map_mul, aeval_X, aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_142, tr]
    rfl
  have h_step_hyp_19740 : ∀ {N : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) _} {N' : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) _} {A}, A ∈ N * IsSubmoduleAbsLePred p _ _ 1 k' → N.map π.toLinearMap ≤ N' → π A ∈ N' * IsSubmoduleAbsLePred p _ _ 1 matrix_exists_lem_38 := by
    intro N N' A hA hN
    have := Submodule.mem_map_of_mem (f := π.toLinearMap) hA
    rw [Submodule.map_mul] at this
    refine mul_le_mul' hN ?_ this
    rintro _ ⟨x, hx, rfl⟩
    exact h_step_hyp_52872 hx
  have h_step_hyp_62154 : ∀ l, mvpolyPolySubmoduleDef_26 p n (WittSubspaceNs764 α β σ κ) (X l) ∈ IsSubmoduleAbsLePred p _ _ 1 1 := fun l => mvpoly_poly_eq_lem_2224 (p := p) (n := n) l ▸ artin_galois_ne_zero_lem_418 hn l
  have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h_step_hyp_34572 : mvpolyPolySubmoduleDef_26 p n _ (rename (core_arithmetic_eq_lem_15082 β σ κ) den) ∈ IsSubmoduleAbsLePred p _ _ 1 k := by
    rw [coeff_eq_of_mvpoly_poly_lem_136]
    exact artin_galois_mem_of_mvpoly_poly_lem_6 hn ((totalDegree_rename_le _ _).trans hden)
  have h_step_hyp_40868 : π (IsPolynomialRingsExistsPred102 p _ _ (rename (fun s => Sum.inl (e s)) h)) =
      ∑ i : DegStruct σ κ, h.coeff i.1 • mvpolyPolySubmoduleDef_26 p n _ (rename (core_arithmetic_eq_lem_15082 β σ κ ∘ e) (monomial i.1 1)) := by
    rw [pb, rename_rename]
    conv_lhs => rw [coeff_prop_of_mvpoly_poly_lem_64 hh]
    simp only [map_sum, map_smul, mvpoly_poly_eq_lem_720, map_rename, map_monomial, map_one]
    rfl
  refine ⟨h, h0, hh, fun b => h3 p _ _ _ φ n matrix_exists_lem_38 polynomial_rings_eq_lem_5520 r τ γ _ (mvpolyPolySubmoduleDef_26 p n _ (X (mkPlacedTensor 1)))
    (mvpolyPolySubmoduleDef_26 p n _ (rename (core_arithmetic_eq_lem_15082 β σ κ) den) ^ E) (π (IsPolynomialRingsExistsPred102 p _ _ (rename (fun s => Sum.inl (e s)) h)))
    (mvpolyPolySubmoduleDef_26 p n _ (X (coeff_abs_eq_zero_lem b))) (∑ i : DegStruct σ κ, h.coeff i.1 • mvpolyPolySubmoduleDef_26 p n _ (X (absDef_436 b i))) _ _ (𝒳.map π.toLinearMap) det_ne_zero_fld
    (by omega) ?_ (h_step_hyp_62154 _) ?_ (h_step_hyp_62154 _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have abelianHeightsDef_526 := h_step_hyp_40154 (.inr (.inl 0))
    have r1 := h_step_hyp_40154 (.inr (.inl 1))
    simp only [mvpoly_poly_exists_lem_6, if_true, one_ne_zero, if_false, map_sub, map_add, map_one, map_mul, map_pow] at abelianHeightsDef_526 r1
    have polynomial_rings_eq_lem_2166 := (Commute.all (mvpolyPolySubmoduleDef_26 p n (WittSubspaceNs764 α β σ κ) (X (mkPlacedTensor 0))) (mvpolyPolySubmoduleDef_26 p n _ (rename (core_arithmetic_eq_lem_15082 β σ κ) den))).geom_sum₂_mul E
    have hS : mvpolyPolySubmoduleDef_26 p n (WittSubspaceNs764 α β σ κ) (X (mkPlacedTensor 1)) * ∑ i ∈ Finset.range E, mvpolyPolySubmoduleDef_26 p n _ (X (mkPlacedTensor 0)) ^ i *
        mvpolyPolySubmoduleDef_26 p n _ (rename (core_arithmetic_eq_lem_15082 β σ κ) den) ^ (E - 1 - i) ∈ IsSubmoduleAbsLePred p _ _ 1 matrix_exists_lem_38 := by
      refine witt_subspace_mem_of_witt_lem_2 (witt_subspace_mem_lem_190 (h_step_hyp_62154 _) (Submodule.sum_mem _ fun i hi => witt_subspace_mem_of_witt_lem_2 (y := (k * E : ℕ))
        (witt_subspace_mem_lem_190 (abs_mem_lem_232 (witt_subspace_mem_of_witt_lem_2 (h_step_hyp_62154 _) linear_recurrence_eq_lem_486) i) (abs_mem_lem_232 h_step_hyp_34572 _)) ?_)) (by exact_mod_cast (by omega : 1 + k * E ≤ matrix_exists_lem_38))
      have : i * k + (E - 1 - i) * k ≤ k * E := by
        rw [← add_mul, mul_comm]
        exact Nat.mul_le_mul_left k (by have := Finset.mem_range.1 hi; omega)
      exact_mod_cast this
    have one : (1 : MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n (WittSubspaceNs764 α β σ κ)) ∈ IsSubmoduleAbsLePred p _ _ 1 matrix_exists_lem_38 :=
      witt_subspace_mem_of_witt_lem_2 (by simpa using abs_mem_lem_232 (h_step_hyp_62154 (mkPlacedTensor 0)) 0) (Nat.cast_nonneg _)
    convert add_mem (Submodule.mul_mem_mul r1 one) (Submodule.mul_mem_mul abelianHeightsDef_526 hS) using 1
    linear_combination (-mvpolyPolySubmoduleDef_26 p n (WittSubspaceNs764 α β σ κ) (X (mkPlacedTensor 1))) * polynomial_rings_eq_lem_2166
  · exact witt_subspace_mem_of_witt_lem_2 (abs_mem_lem_232 h_step_hyp_34572 E) (by exact_mod_cast (by rw [mul_comm]; omega : E * k ≤ matrix_exists_lem_38))
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_step_hyp_62154 _)
  · rw [h_step_hyp_40868]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [coeff_eq_of_mvpoly_poly_lem_136]
    refine artin_galois_mem_of_mvpoly_poly_lem_6 hn ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_))
    have : i.1.sum (fun _ => id) = κ := i.2
    omega
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_step_hyp_62154 _)
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have := polynomial_rings_eq_lem_3516 (X (polynomial_rings_eq_lem_72 b i)) τ (γ 2) g2 fun l hl => by
      rw [vars_X, Finset.mem_singleton] at hl
      exact hl ▸ hy b i
    rw [mvpoly_poly_eq_lem_720, map_X]
    simpa using this
  · exact Submodule.map_le_iff_le_comap.2 fun _ hx => h_step_hyp_52872 (out.deg hx)
  · exact Submodule.map_le_iff_le_comap.2 fun _ hx => g1 ▸ pd τ _ _ (out.tau _ k γ₀ (Nat.cast_nonneg _) hτ h_step_hyp_46566 hP hx)
  · rintro f _ ⟨x, hx, rfl⟩
    obtain ⟨B, hB1, val_fld_2436, val_fld_5392⟩ := out.loc f x hx
    have e1 : π.toLinearMap x - mvpolyPolySubmoduleDef_26 p n _ (X (core_arithmetic_eq_lem_15082 β σ κ (u f))) ^ a * π B = π (x - coeffDef_60 p _ n (u f) ^ a * B) := by
      rw [map_sub, map_mul, map_pow, prop_fld_368]
      rfl
    have d1 := sub_mem (out.deg hx) val_fld_2436
    refine ⟨π B, h_step_hyp_52872 hB1, e1 ▸ h_step_hyp_52872 d1, e1 ▸ matrixLinearDef_936 ▸ pd τ _ _ (witt_subspace_mem_lem_10 (Nat.cast_nonneg _) (fun l => (hτ l).2) d1), ?_⟩
    rw [e1, ← h_step_hyp_43138, ← map_pow, ← map_mul]
    exact h_step_hyp_19740 val_fld_5392 h_eq_hyp_7060
  · rw [← h_step_hyp_43138, ← map_pow, ← map_mul]
    exact h_step_hyp_19740 htop ((Submodule.map_sup _ _ _).trans_le (sup_le_sup_left h_eq_hyp_7060 _))
  · rw [h_step_hyp_40868, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem _ (h.coeff i.1) (h_step_hyp_40154 (.inr (.inr (b, i))))
    simpa only [mvpoly_poly_exists_lem_6, map_sub, map_add, map_mul, smul_sub, smul_add, mul_smul_comm] using this

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.WittSubspaceNs376
