import Proofs.WittSubspace.FixedDegreeDefsWittMvpolyPoly

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs682
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

abbrev WittMvpolyPolyStruct18 (m : ℕ) (S ν κ : Type) [CommRing S] (A : Finset κ) : Type :=
  CoreArithmeticNs16 (CoreArithmeticNs16 S fun _ : ν × A => m + 1) fun _ : κ => m + 1

def wittWittMvpolyDef_14 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector p (CoreArithmeticNs16 S fun _ : ν × A => m + 1) :=
  WittVector.mk p fun j => if h : j < m + 1 then X ⟨(q, j), h⟩ else C ((wittMvpolyDef_48 p ρ x v A q).coeff j)

def specialise (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (CoreArithmeticNs16 S fun _ : ν × A => m + 1) →ₐ[S] S :=
  aeval fun q => (wittMvpolyDef_48 p ρ x v A q.1.1).coeff q.1.2

def wittWittMatrixDef (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector p (WittMvpolyPolyStruct18 m S ν κ A) :=
  ∑ a, WittVector.map (algebraMap S _) (v l a) * threeSiteGhzOrWittVar p (fun _ : κ => m + 1) _ a

def wittMvpolyDef_36 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    ArtinGaloisNs1088 p (σ ⊕ ν) (WittMvpolyPolyStruct18 m S ν κ A) :=
  Sum.elim (fun s => wittWittMatrixDef v A (.inl s)) fun i =>
    (eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l) +
        wittWittMatrixDef v A l) (ρ i) -
      eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l)) (ρ i) -
      ∑ l, eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l))
        (pderiv l (ρ i)) * wittWittMatrixDef v A l) +
    ∑ a ∈ Aᶜ, (∑ l, eval₂ (WittVector.map (algebraMap K _))
        (fun l => WittVector.map (algebraMap S _) (x l)) (pderiv l (ρ i)) *
          WittVector.map (algebraMap S _) (v l a)) * threeSiteGhzOrWittVar p (fun _ : κ => m + 1) _ a +
    ∑ a : A, WittVector.map C (wittWittMvpolyDef_14 (m := m) ρ x v A (i, a)) *
      threeSiteGhzOrWittVar p (fun _ : κ => m + 1) _ a


private theorem map_eval₂ {R T U ι : Type} [CommRing R] [CommRing T] [CommRing U] (f : R →+* T)
    (g : T →+* U) (z : ι → WittVector p T) (P : MvPolynomial ι (WittVector p R)) :
    WittVector.map g (eval₂ (WittVector.map f) z P) =
      eval₂ (WittVector.map (g.comp f)) (fun l => WittVector.map g (z l)) P := by
  rw [eval₂_comp_left]
  congr 1

private theorem witt_subspace_eq_lem_2288 :
    (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1).comp (algebraMap K S) =
      algebraMap K (CoreArithmeticNs16 S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  simp [MvPolynomial.algebraMap_apply]

private theorem witt_subspace_prop_of_witt_mvpoly_lem_16 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (s : S) :
    (specialise (m := m) ρ x v A).toRingHom (C s) = s := by
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, specialise, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

private theorem mvpoly_poly_prop_of_witt_lem_2 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom).comp
        (algebraMap K (WittMvpolyPolyStruct18 m S ν κ A)) = algebraMap K (CoreArithmeticNs16 S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, map_C,
    witt_subspace_prop_of_witt_mvpoly_lem_16, MvPolynomial.algebraMap_apply]

private theorem witt_mvpoly_poly_prop_lem (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (s : WittVector p S) :
    WittVector.map (MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom)
      (WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) s) = WittVector.map C s := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq, map_C, witt_subspace_prop_of_witt_mvpoly_lem_16, WittVector.map_coeff]

private theorem witt_mvpoly_poly_prop_lem_12 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (a : κ) :
    WittVector.map (MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom)
      (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (CoreArithmeticNs16 S fun _ : ν × A => m + 1) a) =
        threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S a := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

private theorem witt_mvpoly_poly_prop_lem_4 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector.map (MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom)
      (WittVector.map (C : (CoreArithmeticNs16 S fun _ : ν × A => m + 1) →+* WittMvpolyPolyStruct18 m S ν κ A)
        (wittWittMvpolyDef_14 (m := m) ρ x v A q)) =
        WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1) (wittMvpolyDef_48 p ρ x v A q) := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, wittWittMvpolyDef_14, WittVector.coeff_mk, map_C]
  congr 1
  split_ifs with h
  · rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, specialise]
    exact aeval_X _ _
  · rw [witt_subspace_prop_of_witt_mvpoly_lem_16]

private theorem witt_mvpoly_poly_prop_lem_10 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom)
      (wittWittMatrixDef (m := m) v A l) = wittMvpolyPolyDef_24 p m v l := by
  simp only [wittWittMatrixDef, wittMvpolyPolyDef_24, map_sum, map_mul, witt_mvpoly_poly_prop_lem, witt_mvpoly_poly_prop_lem_12]

private theorem witt_eq_of_mvpoly_lem_60 (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (P : MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1) (wittMvpolyPolyDef_6 p K x P) =
      eval₂ (WittVector.map (algebraMap K (CoreArithmeticNs16 S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l)) P := by
  rw [Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.wittMvpolyPolyDef_6, coe_eval₂Hom, map_eval₂, witt_subspace_eq_lem_2288]

private theorem witt_subspace_eq_of_witt_mvpoly_lem_20 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (s : σ) :
    wittMvpolyDef_8 p m ρ x v (.inl s) = wittMvpolyPolyDef_24 p m v (.inl s) := by
  simp [wittMvpolyDef_8, wittMvpolyPolyDef_8]

private theorem witt_eq_of_mvpoly_lem_12 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (i : ν) :
    wittMvpolyDef_8 p m ρ x v (.inr i) =
      eval₂ (WittVector.map (algebraMap K (CoreArithmeticNs16 S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + wittMvpolyPolyDef_24 p m v l) (ρ i) -
      WittVector.map C (wittMvpolyPolyDef_6 p K x (ρ i)) := by
  have key := congrArg (fun f => f (ρ i)) (MvPolynomial.ringHom_ext
      (f := (eval₂Hom (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1)) (wittMvpolyPolyDef_24 p m v)).comp
        ((aeval (fun l => C (x l) + X l)).toRingHom.comp
          (MvPolynomial.map (WittVector.map (algebraMap K S)))))
      (g := eval₂Hom (WittVector.map (algebraMap K (CoreArithmeticNs16 S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + wittMvpolyPolyDef_24 p m v l)) ?_ ?_)
  · simp only [wittMvpolyDef_8, wittMvpolyPolyDef_8, Sum.elim_inr, eval₂_sub, eval₂_C]
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom] at key
    rw [key]
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, map_C, AlgHom.coe_toRingHom, aeval_C,
      coe_eval₂Hom, eval₂_C, algebraMap_eq]
    refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  · intro l
    simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, aeval_X,
      coe_eval₂Hom, eval₂_X, eval₂_add, eval₂_C]

private theorem witt_subspace_eq_lem_3036 {ι : Type} (d : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    deg_ne_lem p (1 : ι → ℝ) d =
      ((Finsupp.weight (fun q : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ q.1.2) d : ℕ) : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, val_iff_lem_160, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

theorem witt_mvpoly_poly_prop_lem_8 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom)
      (wittMvpolyDef_36 ρ x v A l) = wittMvpolyDef_8 p m ρ x v l := by
  cases l with
  | inl s =>
    simp only [wittMvpolyDef_36, Sum.elim_inl]
    rw [witt_mvpoly_poly_prop_lem_10, witt_subspace_eq_of_witt_mvpoly_lem_20]
  | inr i =>
    rw [witt_eq_of_mvpoly_lem_12]
    simp only [wittMvpolyDef_36, Sum.elim_inr, map_add, map_sub, map_sum, map_mul, map_eval₂,
      mvpoly_poly_prop_of_witt_lem_2, witt_mvpoly_poly_prop_lem, witt_mvpoly_poly_prop_lem_10, witt_mvpoly_poly_prop_lem_12, witt_mvpoly_poly_prop_lem_4,
      ← witt_eq_of_mvpoly_lem_60, wittMvpolyDef_48]
    have hsum : ∑ l, WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1)
          (wittMvpolyPolyDef_6 p K x (pderiv l (ρ i))) * wittMvpolyPolyDef_24 p m v l =
        ∑ a ∈ Aᶜ, (∑ l, WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1)
          (wittMvpolyPolyDef_6 p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S a +
        ∑ a : A, (∑ l, WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1)
          (wittMvpolyPolyDef_6 p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S a := by
      rw [Finset.sum_coe_sort A (fun a => (∑ l, WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1)
          (wittMvpolyPolyDef_6 p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S a), Finset.sum_compl_add_sum]
      simp only [wittMvpolyPolyDef_24, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hsum]
    abel

theorem coeff_eq_of_mvpoly_poly_lem_176 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    (ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyDef_8 p m ρ x v) (monomial I' 1)).coeff I =
      specialise ρ x v A ((ev (CoreArithmeticNs16 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1)
        (wittMvpolyDef_36 ρ x v A) (monomial I' 1)).coeff I) := by
  have hN := funext (witt_mvpoly_poly_prop_lem_8 (m := m) ρ x v A)
  rw [← hN]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev S (fun _ : σ ⊕ ν => m + 1) (fun l =>
      WittVector.map (MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom)
        (wittMvpolyDef_36 (m := m) ρ x v A l)) (monomial I' 1) =
      MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom
        (ev (CoreArithmeticNs16 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (wittMvpolyDef_36 ρ x v A)
          (monomial I' 1)) := by
    simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_pow,
      WittVector.map_coeff]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, coeff_map]
  rfl

theorem witt_subspace_mem_of_witt_mvpoly_lem (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (P : ℕ → Prop) (J : Submodule K S) (f : CoreArithmeticNs16 S fun _ : ν × A => m + 1)
    (hf : ∀ d, f.coeff d ≠ 0 →
      P (Finsupp.weight (fun q : ConvexMeasureNs106 fun _ : ν × A => m + 1 => p ^ q.1.2) d) ∧ f.coeff d ∈ J) :
    specialise ρ x v A f ∈ ⨆ (U : ℕ) (_ : P U), submoduleWittMvpolyDef_2 p m ρ x v A U * J := by
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨hP, matrix_eq_zero_lem_168⟩ := hf d (mem_support_iff.1 hd)
  refine Submodule.mem_iSup_of_mem
    (Finsupp.weight (fun q : ConvexMeasureNs106 fun _ : ν × A => m + 1 => p ^ q.1.2) d)
    (Submodule.mem_iSup_of_mem hP ?_)
  have h_step_hyp_18768 : specialise ρ x v A (monomial d (f.coeff d)) =
      ev K (fun _ : ν × A => m + 1) (wittMvpolyDef_48 p ρ x v A) (monomial d 1) * f.coeff d := by
    simp only [specialise, ev, aeval_monomial, map_one, one_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [h_step_hyp_18768]
  refine Submodule.mul_mem_mul (Submodule.mem_map_of_mem ?_) matrix_eq_zero_lem_168
  have IsPolyCoeffNatDegLePred6 := witt_subspace_eq_lem_3036 (p := p) d
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [IsSubmoduleAbsLePred4, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, IsPolyCoeffNatDegLePred6]
  · rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, IsPolyCoeffNatDegLePred6]
end Frame

end Arithmetic2.FixedDegree.WittSubspaceNs682
