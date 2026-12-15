import Proofs.ArtinGalois.MatrixLinearNs1664CoeffEqMvpoly
import Proofs.WittSubspace.WittSubspaceNs60SpecializePart2
import Proofs.ArtinGalois.WittSubspaceNs60FrobeniusTotDegMem
import Proofs.PolynomialRings.PolynomialRingsNs1992InjEq112
import Proofs.WittSubspace.WittSubspaceNs940AbsPred40

noncomputable section
namespace ExplicitBounds.WittSubspaceNs86.WittSubspaceRelationsNs2

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60 (MvpolyPolyAbsStruct12 mvpolyPolyAbsDef_8 wittCoeffDef_14 coeff_eq_of_witt_lem_76 witt_eq_of_mvpoly_lem_44)

def wittMvpolyDef_28 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) :
    ArtinGaloisNs1088 p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (CoreArithmeticNs16 K fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => n) :=
  fun q => eval₂ (WittVector.map C)
    (fun l => threeSiteGhzOrWittVar p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => n) K (l, q.2))
    (mvpolyPolyAbsDef_8 (den q.2) (num q.2) e u a E mon q.1)

def injDef_80 {α β μ : Type} {d : ℕ} (i : Fin d) : α ⊕ β → MvpolyPolyAbsStruct12 α β μ × Fin d :=
  fun l => (.inl l, i)

theorem inj_prop_lem_128 {α β μ : Type} {d : ℕ} (i : Fin d) :
    Function.Injective (injDef_80 (μ := μ) (α := α) (β := β) i) :=
  fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type} {d : ℕ}
  (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem witt_subspace_mem_lem_514 (m k : ℕ) (hk : 1 ≤ k) (q : (β ⊕ Bool ⊕ μ × μ) × Fin d) :
    IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
            (rename (fun l => (l, q.2))
                (map (wittCoeffDef_14 K m) (mvpolyPolyAbsDef_8 (den q.2) (num q.2) e u a E mon q.1))) ∈
      Arithmetic2.submoduleAbsDef_20 p K (m + 1) k (wittMvpolyDef_28 p K (m + 1) den num e u a E mon) := by
  have he : (wittMvpolyDef_28 p K (m + 1) den num e u a E mon q).coeff 0 ^ p ^ m =
      IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
        (rename (fun l => (l, q.2))
            (map (wittCoeffDef_14 K m) (mvpolyPolyAbsDef_8 (den q.2) (num q.2) e u a E mon q.1))) := by
    rw [← coeff_eq_of_witt_lem_76]
    exact witt_eq_of_mvpoly_lem_44 m (fun l => (l, q.2)) _
  rw [← he]
  exact MatrixLinearNs1664.coeff_mem_lem_30 m _ k q hk

theorem witt_subspace_eq_lem_2960 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) -
            IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K (X (.inr (.inl 0), i)) *
              IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
                (rename (fun l => injDef_80 (μ := μ) i (Sum.inl l)) (map (wittCoeffDef_14 K m) (den i))) ∈
      Arithmetic2.submoduleAbsDef_20 p K (m + 1) k (wittMvpolyDef_28 p K (m + 1) den num e u a E mon) := by
  simpa only [mvpolyPolyAbsDef_8, map_sub, map_mul, map_X, map_rename, rename_rename, rename_X,
    Function.comp_def, injDef_80] using
    witt_subspace_mem_lem_514 den num e u a E mon m k hk (.inr (.inl false), i)

theorem witt_subspace_mem_lem_508 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K (X (.inr (.inl 2), i)) -
            IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K (X (.inl (.inl u), i)) ^ a *
              IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) ^ E ∈
      Arithmetic2.submoduleAbsDef_20 p K (m + 1) k (wittMvpolyDef_28 p K (m + 1) den num e u a E mon) := by
  simpa only [mvpolyPolyAbsDef_8, map_sub, map_mul, map_pow, map_X, rename_X] using
    witt_subspace_mem_lem_514 den num e u a E mon m k hk (.inr (.inl true), i)

theorem witt_subspace_eq_lem_1034 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) (b j : μ) :
    IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b, j, true))), i)) -
            (IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl b)), i)) *
                IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
                  (rename (fun s => injDef_80 (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) +
              IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K (X (.inr (.inl 3), i)) *
                IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
                        (X (.inr (.inr (.inr (b, j, false))), i))) ∈
      Arithmetic2.submoduleAbsDef_20 p K (m + 1) k (wittMvpolyDef_28 p K (m + 1) den num e u a E mon) := by
  simpa only [mvpolyPolyAbsDef_8, map_sub, map_mul, map_add, map_X, map_rename, map_monomial, map_one,
    rename_rename, rename_X, Function.comp_def, injDef_80] using
    witt_subspace_mem_lem_514 den num e u a E mon m k hk (.inr (.inr (b, j)), i)

omit [CharP K p] in
private theorem witt_eq_lem_184 {σ ι : Type} (n : ℕ) (e : σ → ι) (s : σ) :
    WittVector.map (WittSubspaceNs940.matrixLinearDef_40 p K n e).toRingHom (threeSiteGhzOrWittVar p (fun _ : σ => n) K s) =
      threeSiteGhzOrWittVar p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [threeSiteGhzOrWittVar, WittSubspaceNs940.matrixLinearDef_40, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [threeSiteGhzOrWittVar, h]

omit [CharP K p] in
private theorem witt_eq_of_mvpoly_lem_42 {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (WittSubspaceNs940.matrixLinearDef_40 p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
  · funext l
    exact witt_eq_lem_184 n e (y l)

omit [CharP K p] in
theorem witt_eq_lem_94 (n : ℕ) (i : Fin d) (l : β) :
    WittVector.map (WittSubspaceNs940.matrixLinearDef_40 p K n (injDef_80 (μ := μ) i)).toRingHom
        (WittSubspaceNs940.wittSubspaceDef_40 p K n (den i) (num i) l) =
      wittMvpolyDef_28 p K n den num e u a E mon (.inl l, i) := by
  simp only [WittSubspaceNs940.wittSubspaceDef_40, wittMvpolyDef_28, WittSubspaceNs940.wittMvpolyPolyDef_6, MvPolynomial.algebraMap_eq,
    coe_eval₂Hom, map_sub, map_mul, witt_eq_of_mvpoly_lem_42, witt_eq_lem_184, mvpolyPolyAbsDef_8, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def, injDef_80]

variable [Finite α] [Finite β] [Finite μ]

omit [CharP K p] in
theorem witt_subspace_prop_lem_378 (n k : ℕ) (h_step_hyp_56518 : WittSubspaceNs940.InjStruct38 p K n) (i : Fin d) :
    (Arithmetic2.submoduleAbsDef_20 p K n k (WittSubspaceNs940.wittSubspaceDef_40 p K n (den i) (num i))).map
        (WittSubspaceNs940.matrixLinearDef_40 p K n (injDef_80 (μ := μ) i)).toLinearMap ≤
      Arithmetic2.submoduleAbsDef_20 p K n k (wittMvpolyDef_28 p K n den num e u a E mon) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  exact (h_step_hyp_56518 (injDef_80 i) (inj_prop_lem_128 i)).2.2.2.2
    (fun l => ((Sum.inl l : β ⊕ Bool ⊕ μ × μ), i)) _ _ k
    (fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1) fun l _ _ => by
      rw [witt_eq_lem_94 den num e u a E mon n i l]

omit [CharP K p] in
theorem witt_subspace_prop_of_mvpoly_poly_lem_62 (n : ℕ) (h_step_hyp_56518 : WittSubspaceNs940.InjStruct38 p K n) (i : Fin d) {γ : Type}
    (g : γ → α ⊕ β) (P : MvPolynomial γ K) :
    WittSubspaceNs940.matrixLinearDef_40 p K n (injDef_80 (μ := μ) i) (IsPolynomialRingsExistsPred102 p _ K (rename g P)) =
      IsPolynomialRingsExistsPred102 p _ K (rename (fun x => injDef_80 (μ := μ) i (g x)) P) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  rw [(h_step_hyp_56518 (injDef_80 i) (inj_prop_lem_128 i)).2.2.2.1, rename_rename]
  rfl

end relations

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
theorem coeff_eq_of_mvpoly_poly_lem_286 (m : ℕ) {ι : Type} (x : ArtinGaloisNs1088 p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K P) =
      eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hX : IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) = X ⟨(l, 0), Nat.succ_pos m⟩ ^ p ^ m := by
      rw [IsPolynomialRingsExistsPred102, aeval_X]
      simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, Nat.succ_pos m, Nat.add_sub_cancel]
      rfl
    rw [AlgHom.comp_apply, hX, map_pow, aeval_X, ev]
    exact congrArg (· ^ p ^ m) (aeval_X _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem coeff_eq_of_witt_mvpoly_lem_12 (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (wittCoeffDef_14 K m) P) := by
  rw [← coeff_eq_of_witt_lem_76, ← eval₂_id, eval₂_comp_left, eval_map]
  rfl

theorem coeff_sum_eq_of_mvpoly_poly_lem_2 {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (h_step_hyp_18768 : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  ext s
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (h_step_hyp_18768 h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))

end values

end ExplicitBounds.WittSubspaceNs86.WittSubspaceRelationsNs2
