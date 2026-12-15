import Proofs.WittSubspace.FlatMatrixLinearStruct290
import Proofs.WittSubspace.ACopyWittSubspaceEq

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372 (IsPrimeEqPred54 witt_subspace_eq_lem_720 witt_eq_lem_10 witt_subspace_mem_lem_462)

namespace WittSubspaceNs1072

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι ι' κ κ' : Type} {K : Type} [Field K]

abbrev wittSubspaceDef_846 (n : ℕ) (f : ι → ι') : ConvexMeasureNs106 (fun _ : ι => n) → ConvexMeasureNs106 (fun _ : ι' => n) :=
  IsPrimeEqPred54 (h_step_hyp_6540 := fun _ : ι => n) (dep := fun _ : ι' => n) f fun _ => rfl

theorem witt_eq_of_mvpoly_poly_lem_8 (f : ι → ι') (ρ₀ : MvPolynomial ι ℤ) :
    WittVector.map (rename (wittSubspaceDef_846 n f) : ConvexMeasureNs280 p n ι →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] ConvexMeasureNs280 p n ι').toRingHom (symbol p n ρ₀) =
      symbol p n (rename f ρ₀) := by
  rw [symbol, symbol, eval₂_comp_left, eval₂_rename]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l
    exact witt_eq_lem_10 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (h_step_hyp_6540 := fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl) l

theorem witt_subspace_eq_of_mvpoly_poly_lem_490 (f : ι → ι') (x : MvPolynomial ι K) :
    rename (wittSubspaceDef_846 n f) (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K x) = IsPolynomialRingsExistsPred102 p (fun _ : ι' => n) K (rename f x) := by
  have h : (rename (wittSubspaceDef_846 n f)).comp (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K) = (IsPolynomialRingsExistsPred102 p (fun _ : ι' => n) K).comp (rename f) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow]
    congr 1
    have := congrArg (fun w => WittVector.coeff w 0) (witt_eq_lem_10 (p := p) (K := K) (h_step_hyp_6540 := fun _ : ι => n)
      (dep := fun _ : ι' => n) (φ := f) (fun _ => rfl) l)
    simpa [WittVector.map_coeff] using this
  exact DFunLike.congr_fun h x

theorem witt_subspace_eq_of_witt_coeff_lem_4 (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (ConvexMeasureNs280 p n ι)) (r' : κ' → WittVector p (ConvexMeasureNs280 p n ι'))
    (hr : ∀ i j, rename (wittSubspaceDef_846 n f) ((r i).coeff j) = (r' (g i)).coeff j) (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : κ => n) :
    rename (wittSubspaceDef_846 n f) (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) r Q) =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ' => n) r' (rename (wittSubspaceDef_846 n g) Q) := by
  have h : (rename (wittSubspaceDef_846 n f)).comp (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) r) =
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ' => n) r').comp (rename (wittSubspaceDef_846 n g)) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ideal_eq_lem_354, rename_X, ideal_eq_lem_354]
    exact hr v.1.1 v.1.2
  exact DFunLike.congr_fun h Q

theorem witt_subspace_mem_of_witt_coeff_lem_2 (k : ℕ) (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (ConvexMeasureNs280 p n ι))
    (r' : κ' → WittVector p (ConvexMeasureNs280 p n ι')) (hr : ∀ i j, rename (wittSubspaceDef_846 n f) ((r i).coeff j) = (r' (g i)).coeff j)
    (P : ConvexMeasureNs280 p n ι) (hP : P ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k r) :
    rename (wittSubspaceDef_846 n f) P ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k r' := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hP
  refine Submodule.mem_map.2 ⟨rename (wittSubspaceDef_846 n g) Q, Submodule.mem_inf.2 ⟨?_, ?_⟩, (witt_subspace_eq_of_witt_coeff_lem_4 f g r r' hr Q).symm⟩
  · exact Arithmetic2.A.witt_subspace_mem_lem_290 g (fun _ => rfl) (Submodule.mem_inf.1 hQ).1
  · exact witt_subspace_mem_lem_462 (φ := g) (fun _ => rfl) (Submodule.mem_inf.1 hQ).2

theorem witt_subspace_mem_of_submodule_lem_34 {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    {M N : Submodule K A} {M' N' : Submodule K B} (hM : ∀ x ∈ M, φ x ∈ M') (hN : ∀ x ∈ N, φ x ∈ N')
    {x : A} (hx : x ∈ M * N) : φ x ∈ M' * N' := by
  have h := Submodule.mem_map_of_mem (f := φ.toLinearMap) hx
  rw [Submodule.map_mul] at h
  exact mul_le_mul' ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hM y hy)
    ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hN y hy) h

theorem artin_galois_eq_lem_5954 (ρ₀ : MvPolynomial ι ℤ) :
    eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (map (Int.castRingHom (AllDegreesForm.WittSubspaceNs46 p)) ρ₀) =
      symbol p n ρ₀ := by
  rw [eval₂_map, symbol]
  congr 1
  exact RingHom.ext_int _ _

end WittSubspaceNs1072

open WittSubspaceNs1072 in
theorem witt_subspace_eq_lem_2764 : WittSubspaceNs1072 := by
  intro p _ n k ι ι' κ κ' f g ρ ρ' u u' e τ' γ hρ hu he φ
  have hφ : φ = rename (wittSubspaceDef_846 n f) := by
    have h := witt_subspace_eq_lem_720 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (h_step_hyp_6540 := fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl)
    exact h
  have hr : ∀ i j, rename (wittSubspaceDef_846 n f) ((symbol p n (ρ i)).coeff j) = (symbol p n (ρ' (g i))).coeff j := by
    intro i j
    rw [hρ, ← witt_eq_of_mvpoly_poly_lem_8 f (ρ i), WittVector.map_coeff]
    rfl
  have hrel : ∀ P ∈ submodulePrimeDef_6 p n k ρ, φ P ∈ submodulePrimeDef_6 p n k ρ' := by
    intro P hP
    rw [hφ]
    exact witt_subspace_mem_of_submodule_lem_34 _ (witt_subspace_mem_of_witt_coeff_lem_2 k f g _ _ hr) (fun x hx => witt_subspace_mem_lem_462 (φ := f) (fun _ => rfl) hx) hP
  refine ⟨hrel, fun x => ?_, fun D P hP => ?_, fun P hP => ?_⟩
  · rw [hφ, mvpolyPolySubmoduleDef_26, mvpolyPolySubmoduleDef_26, witt_subspace_eq_of_mvpoly_poly_lem_490, map_rename]
  · rw [hφ]
    exact witt_subspace_mem_lem_462 (φ := f) (fun _ => rfl) hP
  · rw [hφ]
    have hr' : ∀ i j, rename (wittSubspaceDef_846 n f) ((eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p))
        (map (Int.castRingHom (AllDegreesForm.WittSubspaceNs46 p)) (ρ i))).coeff j) =
        (eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι' => n) (MatrixLinearNs370.AlgClosureLoc6 p))
          (map (Int.castRingHom (AllDegreesForm.WittSubspaceNs46 p)) (ρ' (g i)))).coeff j := by
      intro i j
      rw [artin_galois_eq_lem_5954, artin_galois_eq_lem_5954]
      exact hr i j
    have hU : rename (wittSubspaceDef_846 n f) (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X u)) =
        IsPolynomialRingsExistsPred102 p (fun _ : ι' => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (f u)) := by
      rw [witt_subspace_eq_of_mvpoly_poly_lem_490, rename_X]
    simp only [AllDegreesForm.submoduleMvpolyPolyDef_8, null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf, hu, he,
      pow_one] at hP ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hP
    refine ⟨⟨witt_subspace_mem_lem_462 (φ := f) (fun _ => rfl) h1, witt_subspace_mem_lem_462 (φ := f) (fun _ => rfl) h2⟩, fun _ => ?_⟩
    refine witt_subspace_mem_of_submodule_lem_34 _ (fun x hx => ?_) (fun x hx => witt_subspace_mem_lem_462 (φ := f) (fun _ => rfl) hx) (h3 ())
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    refine Submodule.add_mem_sup ?_ (witt_subspace_mem_of_witt_coeff_lem_2 k f g _ _ hr' z hz)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_smul, hU]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)

end Arithmetic2.Flat
