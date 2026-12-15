import Proofs.WittSubspace.FixedDegreeDefsWittMvpoly2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6 IsConvexMeasureLePred100)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

namespace WittSubspaceNs384

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem coeff_eq_zero_lem_174 {Γ T : ℕ} {κ S : Type} [CommRing S]
    {P : CoreArithmeticNs16 S fun _ : κ => m + 1} (hP : P ∈ idealDef_16 p m Γ T κ S) {I : CombinatoricsGraphNs4 fun _ : κ => m + 1}
    (hI : index p m Γ I ≤ T) : P.coeff I = 0 := by
  by_contra h
  exact absurd (hP I (mem_support_iff.2 h)) (not_lt.2 hI)

omit [Fact p.Prime] in
private theorem witt_subspace_le_lem_358 {Γ : ℕ} {κ : Type} {I J : CombinatoricsGraphNs4 fun _ : κ => m + 1} (h : I ≤ J) :
    index p m Γ I ≤ index p m Γ J := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold index; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem abs_le_lem_1406 {κ : Type} [DecidableEq κ] {I J : CombinatoricsGraphNs4 fun _ : κ => m + 1} (h : I ≤ J)
    (l : κ) : absDef_436 p I l ≤ absDef_436 p J l := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold absDef_436; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem coeff_mem_lem_92 {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (P P' : CoreArithmeticNs16 S fun _ : κ => m + 1) (J : CombinatoricsGraphNs4 fun _ : κ => m + 1) (𝔄 𝔅 : Submodule K S)
    (hP : ∀ I ≤ J, P.coeff I ∈ 𝔄) (hP' : ∀ I ≤ J, P'.coeff I ∈ 𝔅) : (P * P').coeff J ∈ 𝔄 * 𝔅 := by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  exact Submodule.mul_mem_mul (hP _ (hq ▸ le_self_add)) (hP' _ (hq ▸ le_add_self))

private theorem coeff_eq_of_witt_mvpoly_lem {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : ArtinGaloisNs1088 p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

private theorem coeff_eq_of_witt_mvpoly_lem_4 {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : ArtinGaloisNs1088 p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) f).coeff j) =
      (wittMvpolyPolyDef_6 p K x f).coeff j := by
  set φ := PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have mvpoly_poly_coeff_eq_lem_106 : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (CoreArithmeticNs16 K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((wittMvpolyPolyDef_6 p K (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (wittMvpolyPolyDef_6 p K (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.wittMvpolyPolyDef_6, coe_eval₂Hom]
  rw [eval₂_comp_left, mvpoly_poly_coeff_eq_lem_106]
  refine coeff_eq_of_witt_mvpoly_lem _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar,
    WittVector.coeff_mk]
  split
  · rw [hφ, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev]
    exact MvPolynomial.aeval_X _ _
  · omega

private theorem witt_subspace_eq_of_witt_mvpoly_lem_4 {K ι ν S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : ArtinGaloisNs1088 p ι S) (ρ : ν → MvPolynomial ι (WittVector p K)) (M : MatrixLinearNs166 K (m + 1) ν) :
    ev K (fun _ : ι => m + 1) x
        (ev K (fun _ : ν => m + 1) (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) (ρ i)) M) =
      ev K (fun _ : ν => m + 1) (fun i => wittMvpolyPolyDef_6 p K x (ρ i)) M := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  exact coeff_eq_of_witt_mvpoly_lem_4 x (ρ v.1.1) (Nat.lt_succ_iff.mp v.2)

end WittSubspaceNs384

open WittSubspaceNs384 in
theorem witt_subspace_prop_lem_150 : WittSubspaceNs552 → IsWittPrimeSumLePred →
    WittSubspaceGradedNs → MatrixLinearSlopeNs → WittSubspaceNs384 := by
  intro InfPlacePrimeCardStruct h_step_hyp_42678 h_step_hyp_56208 hJI val_fld_5846 hSub p _ m Γ t c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I hΓ hk hT hρ hQ h_mem_hyp_1406 hx hu hg
    hI h_step_hyp_57022
  obtain ⟨E, hE, hmem⟩ := h_mem_hyp_1406
  set z := wittMvpolyDef_2 p m x g with hz
  set U := (wittMvpolyPolyDef_6 p K z (matrixDetDerivDef ρ)).coeff 0 ^ (E * p ^ m) with hU
  obtain ⟨V, hV, hVU⟩ := hJI val_fld_5846 hSub p m Γ c k T E K S σ ν η ρ x g w hΓ hk hT hE hρ hx hu hg
  have hN : wittMvpolyDef_30 p m x g Q = ev K _ z Q := rfl
  set 𝔐 := submodulePrimeDef_6 p K (m + 1) k (fun i : ν => wittMvpolyPolyDef_6 p K x (ρ i)) *
    wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) with h_le_hyp_10618
  let W' : Submodule K (CoreArithmeticNs16 S fun _ : σ ⊕ ν => m + 1) :=
    { carrier := {P | ∀ J, index p m Γ J ≤ T → ∑ i, absDef_436 p J (Sum.inr i) + p ^ m ≤ t * p ^ m →
        P.coeff J ∈ 𝔐}
      add_mem' := fun ha hb J h1 h2 => by rw [AddMonoidAlgebra.coeff_add]; exact 𝔐.add_mem (ha J h1 h2) (hb J h1 h2)
      zero_mem' := fun J _ _ => by rw [AddMonoidAlgebra.coeff_zero]; exact 𝔐.zero_mem
      smul_mem' := fun a P hP J h1 h2 => by rw [MvPolynomial.coeff_smul]; exact 𝔐.smul_mem a (hP J h1 h2) }
  have h_step_hyp_34514 : ∀ P ∈ idealDef_16 p m Γ T (σ ⊕ ν) S, P ∈ W' := fun P hP J h1 _ => by
    rw [coeff_eq_zero_lem_174 hP h1]; exact 𝔐.zero_mem
  obtain ⟨-, -, h_step_hyp_29086, -⟩ := val_fld_5846 p K (m + 1) η S w
  have h_step_hyp_38906 : wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ) *
      wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ) ≤ wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) := by
    have : (((c + k + 2) ^ 6 : ℕ) : ℝ) =
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) + (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    exact Submodule.mul_le.2 fun a ha b hb => h_step_hyp_29086 _ _ a b ha hb
  have matrix_linear_le_lem_796 : submodulePrimeDef_6 p K (m + 1) k (fun i : ν => wittMvpolyPolyDef_6 p K x (ρ i)) ≤
      submodulePrimeDef_6 p K (m + 1) k (fun i : ν => wittMvpolyPolyDef_6 p K x (ρ i)) * ⊤ := by
    intro a ha; simpa using Submodule.mul_mem_mul ha (Submodule.mem_top (x := (1 : S)))
  have h_abs_hyp_36 : ∀ M ∈ IsSubmoduleAbsLePred4 p (fun _ : ν => m + 1) K 1 (t : ℝ) ⊓ IsSubmoduleAbsLePred p (fun _ : ν => m + 1) K 1 k,
      ∀ B ∈ IsSubmoduleAbsLePred p (fun _ : σ ⊕ ν => m + 1) K 1 k,
      V * ev K _ z (ev K (fun _ : ν => m + 1)
        (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) M * B) ∈ W' := by
    intro M hM B hB
    rw [map_mul, witt_subspace_eq_of_witt_mvpoly_lem_4]
    set A := ev K _ (fun i => WittVector.map C (wittMvpolyPolyDef_6 p K x (ρ i)) +
      threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M
    have hH := InfPlacePrimeCardStruct hSub p m Γ c k T K S σ ν η ρ x g w M hΓ hg
    have hsplit : V * (ev K _ (fun i => wittMvpolyPolyDef_6 p K z (ρ i)) M * ev K _ z B) =
        A * (V * ev K _ z B) +
          (ev K _ (fun i => wittMvpolyPolyDef_6 p K z (ρ i)) M - A) * (V * ev K _ z B) := by ring
    rw [hsplit]
    refine W'.add_mem ?_ (h_step_hyp_34514 _ (Ideal.mul_mem_right _ _ hH))
    intro J matrix_eq_zero_lem_168 hJt
    have h1 := coeff_mem_lem_92 (m := m) A (V * ev K _ z B) J
      (submodulePrimeDef_6 p K (m + 1) k (fun i : ν => wittMvpolyPolyDef_6 p K x (ρ i)))
      (wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ))
      (fun I' hI' => h_step_hyp_42678 p m t k K S σ ν _ M I' hM
        (le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => abs_le_lem_1406 hI' _) _) hJt))
      (fun I' hI' => h_step_hyp_38906 (coeff_mem_lem_92 (m := m) V (ev K _ z B) I' _ _
        (fun I'' h_step_hyp_60338 => hV I'' ((witt_subspace_le_lem_358 h_step_hyp_60338).trans ((witt_subspace_le_lem_358 hI').trans matrix_eq_zero_lem_168)))
        (fun I'' h_step_hyp_60338 => h_step_hyp_56208 val_fld_5846 hSub p m Γ c k T K S σ ν η ρ x g w B I'' hΓ hk hT hx hg hB
          ((witt_subspace_le_lem_358 h_step_hyp_60338).trans ((witt_subspace_le_lem_358 hI').trans matrix_eq_zero_lem_168)))))
    exact h1
  have core_arithmetic_eq_lem_7230 : ∀ P ∈ IsConvexMeasureLePred100 p K (m + 1) (t : ℝ) k
      (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * IsSubmoduleAbsLePred p _ K 1 k,
      V * ev K _ z P ∈ W' := by
    intro P hP
    refine Submodule.mul_induction_on hP (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨M, hM, rfl⟩ := ha
      exact h_abs_hyp_36 M hM b hb
    · rw [map_add, mul_add]; exact W'.add_mem ha hb
  have h_lt_hyp_1466 : ev K _ z ((wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) K) (matrixDetDerivDef ρ)).coeff 0) =
      (wittMvpolyPolyDef_6 p K z (matrixDetDerivDef ρ)).coeff 0 := coeff_eq_of_witt_mvpoly_lem_4 z _ (Nat.zero_le _)
  have hfin : V * U * wittMvpolyDef_30 p m x g Q ∈ W' := by
    have := core_arithmetic_eq_lem_7230 _ hmem
    rwa [map_mul, map_pow, h_lt_hyp_1466, ← hU, ← hN, ← mul_assoc] at this
  have h_prod_mem_hyp_4 : (V * U - 1) * wittMvpolyDef_30 p m x g Q ∈ W' :=
    h_step_hyp_34514 _ (Ideal.mul_mem_right _ _ hVU)
  have := W'.sub_mem hfin h_prod_mem_hyp_4
  rw [show V * U * wittMvpolyDef_30 p m x g Q - (V * U - 1) * wittMvpolyDef_30 p m x g Q =
    wittMvpolyDef_30 p m x g Q by ring] at this
  exact this I hI h_step_hyp_57022

end Arithmetic2.FixedDegree
