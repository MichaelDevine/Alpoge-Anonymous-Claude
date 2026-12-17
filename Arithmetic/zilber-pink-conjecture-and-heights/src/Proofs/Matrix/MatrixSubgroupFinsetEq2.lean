import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix5
import Proofs.MvPolynomial.MvpolyMatrixSubgroupMem4
import Proofs.Complex.SubgroupComplexIUnion4
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_9078.AuxNs2023

variable {g : ℕ}

private theorem aux_sym_2869 (A B : AuxNs196 g ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B := by
  simpa [aux_sym_345] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem aux_eq_lem_2299 (hL2 : AuxNs459) (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  rw [(hL2 g).1, show aux_sym_345 ((1 : aux_sym_5458 g) : AuxNs196 g ℤ) = 1 by simp [aux_sym_345]]
  exact ((hL2 g).2.2.1 τ).1

private theorem aux_sym_9938 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨hq, aux_sym_2720, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (aux_sym_2720 γ).1).2 τ hτ).1

private theorem aux_eq_lem_2185 (hL2 : AuxNs459) (δ γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (δ * γ).1 τ = aux_sym_47 δ.1 (aux_sym_47 γ.1 τ) := by
  obtain ⟨hq, aux_sym_2720, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, aux_sym_2869]
  exact ((hα _ (aux_sym_2720 γ).1).2 τ hτ).2.2 _ (aux_sym_2720 δ).1

private theorem aux_eq_lem_9749 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (-γ.1) τ = aux_sym_47 γ.1 τ := by
  obtain ⟨hq, aux_sym_2720, h1, hα⟩ := hL2 g
  have hm : (-1 : AuxNs196 g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : aux_sym_345 (-γ.1) = -1 * aux_sym_345 γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (aux_sym_2720 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem eq_of_subgroup_finset_lem_3 (hL2 : AuxNs459) {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hl : AuxNs5727 g M 𝒯)
    {Γ : Subgroup (aux_sym_5458 g)} (hΓ : aux_sym_472 g M ≤ Γ) {D : Set (aux_sym_3628 g)} (hD : D ⊆ aux_sym_5808 g) :
    aux_sym_1032 Γ (aux_sym_1032 (aux_sym_472 g M) D) = aux_sym_1032 Γ D := by
  ext
  constructor
  · rintro ⟨γ, hγ, _, ⟨δ, hδ, τ, hτ, rfl⟩, rfl⟩
    exact ⟨γ * δ, mul_mem hγ (hΓ hδ), τ, hτ, (aux_eq_lem_2185 hL2 γ δ (hD hτ)).symm⟩
  · rintro ⟨γ, hγ, τ, hτ, rfl⟩
    exact ⟨γ, hγ, τ, ⟨1, one_mem _, τ, hτ, (aux_eq_lem_2299 hL2 τ).symm⟩, rfl⟩

private theorem eq_of_subgroup_lem_24 (hL2 : AuxNs459) {M : ℕ} (hst : (aux_sym_472 g M).FiniteIndex)
    (hinv : ∀ W, aux_sym_223 (complexDef_327 M) W → aux_sym_1032 (aux_sym_472 g M) W = W) (Γ : Subgroup (aux_sym_5458 g))
    {W : Set (aux_sym_3628 g)} (hW : aux_sym_223 (complexDef_327 M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => aux_sym_47 γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ aux_sym_5808 g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ aux_sym_472 g M, (fun τ => aux_sym_47 s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ aux_sym_472 g M, (fun τ => aux_sym_47 s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨aux_sym_47 (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show aux_sym_47 s.1 (aux_sym_47 (s⁻¹).1 τ) = τ
    rw [← aux_eq_lem_2185 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, aux_eq_lem_2299 hL2]
  have := hst
  refine (Set.finite_range fun q : aux_sym_5458 g ⧸ aux_sym_472 g M => (fun τ => aux_sym_47 q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (aux_sym_472 g M) γ
  refine ⟨(γ : aux_sym_5458 g ⧸ aux_sym_472 g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => aux_eq_lem_2185 hL2 γ s (hWs hτ)

private theorem iff_of_subgroup_finset_lem (hL2 : AuxNs459) {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
    (hl : AuxNs5727 g M 𝒯) {Γ : Subgroup (aux_sym_5458 g)} (hΓ : aux_sym_472 g M ≤ Γ) (S' : Set (aux_sym_3628 g)) :
    AuxNs5216 Γ S' ↔ ∃ S, AuxNs5216 (aux_sym_472 g M) S ∧ S' = F.aux_decl_279 (fun (γ : aux_sym_5458 g) τ => aux_sym_47 γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, aux_sym_108 𝔥 ⊆ aux_sym_5808 g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, aux_sym_8036, rfl⟩
    exact ⟨aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔥), ⟨𝔥, aux_sym_8036, rfl⟩, (eq_of_subgroup_finset_lem_3 hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, aux_sym_8036, rfl⟩, rfl⟩
    exact ⟨𝔥, aux_sym_8036, eq_of_subgroup_finset_lem_3 hL2 hl hΓ (hdom 𝔥)⟩

open aux_sym_3620 aux_sym_3620.U in
theorem aux_eq_lem_14567 (x : aux_sym_3620.aux_sym_4831) (aux_sym_6329 : aux_sym_6087) (aux_sym_5344 : matrixNormDef) (aux_sym_8772 : complexDef_527) (nm : auxDef_12942) (int : AuxNs2474) {M M' : ℕ} (l : AuxNs34 g M)
    (l' : AuxNs34 g M') (d : M ∣ M') {W V' : Set (aux_sym_3628 g)} (hW : Sub M W) (hV : aux_sym_223 (complexDef_327 M') V' ∨ V' = W)
    (h : W ⊆ aux_sym_1032 (aux_sym_472 g M) V') : ∃ W', Sub M' W' ∧ W' ⊆ V' ∧ aux_sym_1032 (aux_sym_472 g M) W' = W ∧ aux_sym_3558 M' W' = aux_sym_3558 M W ∧
      aux_sym_3724 M' W' = aux_sym_3724 M W := by
  obtain ⟨a1, -, -, -, -, a2, -⟩ := x.fld_1605 g M _ l.1
  obtain ⟨aux_sym_8407, -, aux_sym_6691, -, aux_sym_5404, aux_sym_9087, -⟩ := x.fld_1605 g M' _ l'.1
  choose ι hι using (int g M M' l'.1.1 (dvd_trans (by norm_num) l.1.2.1) d).1
  have le : aux_sym_472 g M' ≤ aux_sym_472 g M := fun γ hγ => (a1 γ).2 fun τ hτ => ((aux_sym_8407 γ).1 hγ τ hτ).imp fun s hs =>
    ⟨hs.1, funext fun c => by rw [hι, hs.2, Pi.smul_apply, Pi.smul_apply, hι]⟩
  have st := aux_sym_9078.AuxNs2023.subgroup_iff_lem_4 x.fld_1768 x.fld_1605 x.fld_560 aux_sym_6329 aux_sym_5344 aux_sym_8772 nm g
  have m := x.fld_1549 g M' _ l'.1
  exact F.aux_eq_lem_15692 (a := fun (γ : aux_sym_5458 g) τ => aux_sym_47 γ.1 τ) x.fld_1254 (x.fld_1818 _ _ _ _ _ m).1
    (fun τ hτ => ⟨aux_eq_lem_2299 x.fld_1768 τ, fun γ _ => ⟨aux_sym_9938 x.fld_1768 γ hτ, fun δ _ => aux_eq_lem_2185 x.fld_1768 δ γ hτ⟩⟩)
    (fun W hW => ⟨eq_of_subgroup_lem_24 x.fld_1768 aux_sym_6691 aux_sym_9087 _ hW, fun γ _ => aux_sym_5404 γ W hW⟩)
    (fun W => ((and_iff_left_of_imp (a2 W)).symm.trans (st M _ l.1 _ le_rfl W).symm).trans (st M' _ l'.1 _ le W))
    (fun S hS γ _ => (x.fld_2350 g M' _ l'.1).2.1 S hS γ) (iff_of_subgroup_finset_lem x.fld_1768 l'.1 le)
    (x.fld_2746 _ _ _ _ _ _ _ _ _ m (x.fld_438 g M' _ l'.1 l'.2)).1 hW hV h

open aux_sym_3620 aux_sym_3620.U in
theorem _root_.aux_sym_3620.U.AuxNs4880.aux_decl_157 (x : aux_sym_3620.aux_sym_4831) (aux_sym_6329 : aux_sym_6087) (aux_sym_5344 : matrixNormDef) (aux_sym_8772 : complexDef_527) (nm : auxDef_12942) : aux_decl_899 :=
  fun int g M _ V l l' d hV => (aux_eq_lem_14567 x aux_sym_6329 aux_sym_5344 aux_sym_8772 nm int l l' d hV (.inr rfl)
    ((x.fld_1605 g M _ l.1).2.2.2.2.2.1 V hV.1).ge).imp fun _ h => ⟨h.1, h.2.2⟩

end aux_sym_9078.AuxNs2023
