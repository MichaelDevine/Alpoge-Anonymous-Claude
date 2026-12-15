import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

namespace WittSubspaceUniversalNs4

variable {p : ℕ} {K : Type} [Field K]

theorem witt_subspace_eq_lem_746 [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K dep) :
    ev K dep (ArtinGaloisNs1088.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [ArtinGaloisNs1088.map, WittVector.map_coeff]

theorem combinatorics_graph_eq_of_supp_zmod_lem_2 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : ArtinGaloisNs1088 p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2

theorem witt_eq_of_mvpoly_lem_10 [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : ArtinGaloisNs1088 p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (wittMvpolyPolyDef_6 p K z P) = WittVector.truncate n (wittMvpolyPolyDef_6 p K z' P) := by
  unfold wittMvpolyPolyDef_6
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l

theorem witt_eq_of_mvpoly_lem_50 [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : ArtinGaloisNs1088 p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (wittMvpolyPolyDef_6 p K z P) = wittMvpolyPolyDef_6 p K (ArtinGaloisNs1088.map f.toRingHom z) P := by
  unfold wittMvpolyPolyDef_6
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl

theorem ideal_eq_lem_354 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : ArtinGaloisNs1088 p ι S) (v : ConvexMeasureNs106 dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem witt_eq_lem_228 [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : ArtinGaloisNs1088 p ι S) (l : ι) :
    WittVector.truncate n
        (ArtinGaloisNs1088.map (ev K (fun _ : ι => n) z).toRingHom (threeSiteGhzOrWittVar p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, ArtinGaloisNs1088.map, WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk, j.2,
    dite_true]
  exact ideal_eq_lem_354 _ z _

section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def coeffDef_72 : MatrixLinearNs166 K n α := (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α => n) K) den).coeff 0

abbrev WittSubspaceStruct98 : Type := Localization.Away (coeffDef_72 p K n den)

def wittDef_108 : ArtinGaloisNs1088 p α (WittSubspaceStruct98 p K n den) :=
  ArtinGaloisNs1088.map (IsScalarTower.toAlgHom K (MatrixLinearNs166 K n α) (WittSubspaceStruct98 p K n den)).toRingHom
    (threeSiteGhzOrWittVar p (fun _ : α => n) K)

theorem coeff_eq_lem_676 :
    (wittMvpolyPolyDef_6 p K (wittDef_108 p K n den) den).coeff 0 =
      algebraMap _ (WittSubspaceStruct98 p K n den) (coeffDef_72 p K n den) := by
  rw [wittDef_108, ← witt_eq_of_mvpoly_lem_50, WittVector.map_coeff]
  rfl

def wittDef_4 [CharP (WittSubspaceStruct98 p K n den) p] : (WittVector p (WittSubspaceStruct98 p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (coeffDef_72 p K n den)).unit)
    (A := wittMvpolyPolyDef_6 p K (wittDef_108 p K n den) den) (by
      rw [coeff_eq_lem_676, IsUnit.unit_spec])

def wittSubspaceDef_876 [CharP (WittSubspaceStruct98 p K n den) p] : ArtinGaloisNs1088 p (α ⊕ β) (WittSubspaceStruct98 p K n den) :=
  Sum.elim (wittDef_108 p K n den) fun l =>
    ↑(wittDef_4 p K n den)⁻¹ * wittMvpolyPolyDef_6 p K (wittDef_108 p K n den) (num l)

theorem coeff_eq_lem_966 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p α S) :
    ev K (fun _ : α => n) x (coeffDef_72 p K n den) = (wittMvpolyPolyDef_6 p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (witt_eq_of_mvpoly_lem_10 n _ x (witt_eq_lem_228 (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← witt_eq_of_mvpoly_lem_50, WittVector.map_coeff]
  rfl

def coeffDef_12 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p α S)
    (h : IsUnit ((wittMvpolyPolyDef_6 p K x den).coeff 0)) : WittSubspaceStruct98 p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (coeffDef_72 p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, coeff_eq_lem_966 p K n den hn]
    exact h.pow k)

theorem witt_subspace_eq_of_coeff_lem_10 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p α S)
    (h : IsUnit ((wittMvpolyPolyDef_6 p K x den).coeff 0)) (r : MatrixLinearNs166 K n α) :
    coeffDef_12 p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [coeffDef_12, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem witt_subspace_eq_of_coeff_lem_8 [CharP (WittSubspaceStruct98 p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : ArtinGaloisNs1088 p (α ⊕ β) S) (h : IsUnit ((wittMvpolyPolyDef_6 p K (x ∘ .inl) den).coeff 0))
    (h_step_hyp_20072 : ∀ l, wittMvpolyPolyDef_6 p K (x ∘ .inl) den * x (.inr l) = wittMvpolyPolyDef_6 p K (x ∘ .inl) (num l))
    (A : MatrixLinearNs166 K n (α ⊕ β)) :
    ev K _ x A = coeffDef_12 p K n den hn (x ∘ .inl) h (ev K _ (wittSubspaceDef_876 p K n den num) A) := by
  set ψ := coeffDef_12 p K n den hn (x ∘ .inl) h
  have h_supp_mem_hyp_54 : ∀ a, WittVector.truncate n (ArtinGaloisNs1088.map ψ.toRingHom (wittDef_108 p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : ArtinGaloisNs1088.map ψ.toRingHom (wittDef_108 p K n den) a =
        ArtinGaloisNs1088.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (threeSiteGhzOrWittVar p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [ArtinGaloisNs1088.map, wittDef_108, WittVector.map_coeff]
      exact witt_subspace_eq_of_coeff_lem_10 p K n den hn _ h _
    rw [e, witt_eq_lem_228]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (wittMvpolyPolyDef_6 p K (wittDef_108 p K n den) P)) =
      WittVector.truncate n (wittMvpolyPolyDef_6 p K (x ∘ .inl) P) := fun P => by
    rw [witt_eq_of_mvpoly_lem_50]
    exact witt_eq_of_mvpoly_lem_10 n _ _ h_supp_mem_hyp_54 P
  have key : ∀ l, WittVector.truncate n (ArtinGaloisNs1088.map ψ.toRingHom (wittSubspaceDef_876 p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact h_supp_mem_hyp_54 a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(wittDef_4 p K n den)⁻¹) *
          WittVector.truncate n (wittMvpolyPolyDef_6 p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(wittDef_4 p K n den) : WittVector p (WittSubspaceStruct98 p K n den)) =
            wittMvpolyPolyDef_6 p K (wittDef_108 p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : ArtinGaloisNs1088.map ψ.toRingHom (wittSubspaceDef_876 p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(wittDef_4 p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (wittMvpolyPolyDef_6 p K (wittDef_108 p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← h_step_hyp_20072 l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← witt_subspace_eq_lem_746, combinatorics_graph_eq_of_supp_zmod_lem_2 n x (ArtinGaloisNs1088.map ψ.toRingHom (wittSubspaceDef_876 p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm

end Universal

theorem polynomial_rings_eq_lem_6460 : PolynomialRingsNs1424 := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 h_step_hyp_20072 hA
  have hu : IsUnit ((wittMvpolyPolyDef_6 p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (WittSubspaceStruct98 p K n den) :=
    (coeffDef_12 p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (WittSubspaceStruct98 p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have witt_subspace_eq_zero_lem_174 : ev K _ (wittSubspaceDef_876 p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (coeffDef_72 p K n den))
      (ev K _ (wittSubspaceDef_876 p K n den num) A)
    have h1 := congrArg (coeffDef_12 p K n den hn _ hu) hrm
    rw [map_mul, ← witt_subspace_eq_of_coeff_lem_8 p K n den num hn x hu h_step_hyp_20072 A, hA, zero_mul, witt_subspace_eq_of_coeff_lem_10] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' h_deriv_hyp_28 h_step_hyp_39478
  rw [witt_subspace_eq_of_coeff_lem_8 p K n den num hn x' (isUnit_iff_ne_zero.mpr h_deriv_hyp_28) h_step_hyp_39478 A, witt_subspace_eq_zero_lem_174, map_zero]

end WittSubspaceUniversalNs4

open WittSubspaceUniversalNs4 in
theorem witt_subspace_eq_lem_3546 : WittSubspaceUniversalNs4 := fun _ => polynomial_rings_eq_lem_6460

end Arithmetic2.FixedDegree
