import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodulePart2
import Proofs.WittSubspace.WittSubspaceNs682SubmoduleStruct36Part2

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
  WittVector.mk p fun j => if h : j < m + 1 then X ⟨(q, j), h⟩ else C
      ((wittMvpolyDef_48 p ρ x v A q).coeff j)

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
      eval₂ (WittVector.map (algebraMap K _))
          (fun l => WittVector.map (algebraMap S _) (x l)) (ρ i) -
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
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, specialise, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]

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

end

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs682
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

private def submoduleDef_274 (K S : Type) [Field K] [CommRing S] [Algebra K S] (n : ℤ) (U : ℕ) :
    Submodule K S :=
  if 0 ≤ n + (U : ℤ) then ⊤ else ⊥

section h_step_hyp_29062
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

private theorem witt_subspace_prop_lem_516 (p m : ℕ) (μ : Type) :
    SubmoduleStruct36 (mvpolyPolyDef_1098 (μ := μ) p m (submoduleDef_274 K S)) := by
  apply witt_subspace_prop_of_submodule_lem_6
  · intro U a b hab
    unfold submoduleDef_274
    by_cases h : 0 ≤ a + (U : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · simp [submoduleDef_274]
  · intro a b U U'
    unfold submoduleDef_274
    by_cases h : 0 ≤ a + b + ((U + U' : ℕ) : ℤ)
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      by_cases ha : 0 ≤ a + (U : ℤ)
      · have hb : ¬ 0 ≤ b + (U' : ℤ) := by push_cast at h; omega
        rw [if_neg hb, Submodule.mul_bot]
      · rw [if_neg ha, Submodule.bot_mul]

private theorem witt_subspace_mem_lem_338 {p m : ℕ} {μ : Type} {n : ℤ} (hn : 0 ≤ n)
    (f : CoreArithmeticNs16 S fun _ : μ => m + 1) : f ∈ mvpolyPolyDef_1098 p m (submoduleDef_274 K S) n := by
  refine fun d => ?_
  unfold submoduleDef_274
  rw [if_pos (by positivity)]
  exact Submodule.mem_top

private theorem witt_subspace_le_of_coeff_lem {p m : ℕ} {μ : Type} {n : ℤ} {f : CoreArithmeticNs16 S fun _ : μ => m + 1}
    (hf : f ∈ mvpolyPolyDef_1098 p m (submoduleDef_274 K S) n) {d : CombinatoricsGraphNs4 fun _ : μ => m + 1} (hd : f.coeff d ≠ 0) :
    0 ≤ n + (Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : μ => m + 1 => p ^ v.1.2) d : ℤ) := by
  have h := hf d
  unfold submoduleDef_274 at h
  split_ifs at h with h'
  · exact h'
  · exact absurd ((Submodule.mem_bot K).1 h) hd
private theorem witt_subspace_mem_lem_120 {p m : ℕ} {μ : Type} (w : ConvexMeasureNs106 fun _ : μ => m + 1) {n : ℤ}
    (hn : 0 ≤ n + (p : ℤ) ^ w.1.2) :
    (X w : CoreArithmeticNs16 S fun _ : μ => m + 1) ∈ mvpolyPolyDef_1098 p m (submoduleDef_274 K S) n := by
  classical
  refine fun e => ?_
  by_cases he : Finsupp.single w 1 = e
  · subst he
    unfold submoduleDef_274
    rw [if_pos]
    · exact Submodule.mem_top
    · simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hn
  · rw [MvPolynomial.coeff_X, if_neg he]
    exact zero_mem _
end h_step_hyp_29062

private theorem sum_mem_lem_690 {p m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (A : Finset κ) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    Finsupp.weight (fun w : ConvexMeasureNs106 fun _ : κ => m + 1 =>
        (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2) I =
      (index p m Γ I : ℤ) + ((∑ a ∈ Aᶜ, absDef_436 p I a : ℕ) : ℤ) := by
  simp only [index, absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Aᶜ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  by_cases ha : w.1.1 ∈ A
  · rw [if_pos ha, if_neg (by simpa using ha)]
    push_cast
    ring
  · rw [if_neg ha, if_pos (by simpa using ha)]
    push_cast
    ring

private theorem sum_eq_lem_1312 {p m : ℕ} {σ ν : Type} [Fintype ν] [DecidableEq σ]
    [DecidableEq ν] {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1) :
    Finsupp.weight (fun w : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 *
        ((Sum.elim (fun _ => (Γ : ℤ)) (fun _ => (Γ : ℤ) + 1) : σ ⊕ ν → ℤ) w.1.1 - 2 * w.1.2)) I' =
      (index p m Γ I' : ℤ) + ((∑ i, absDef_436 p I' (Sum.inr i) : ℕ) : ℤ) := by
  simp only [index, absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  obtain ⟨⟨l, j⟩, hj⟩ := w
  cases l with
  | inl s => simp
  | inr i =>
    simp only [Sum.elim_inr, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

theorem sum_prop_of_witt_mvpoly_lem [DecidableEq σ] [DecidableEq ν] (hSub : CoreArithmeticNs160) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1)
    (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) (d : CombinatoricsGraphNs4 fun _ : ν × A => m + 1)
    (h : ((ev (CoreArithmeticNs16 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (wittMvpolyDef_36 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    index p m Γ I' + ∑ i, absDef_436 p I' (Sum.inr i) ≤ index p m Γ I + ∑ a ∈ Aᶜ, absDef_436 p I a +
      Finsupp.weight (fun q : ConvexMeasureNs106 fun _ : ν × A => m + 1 => p ^ q.1.2) d := by
  let Φ : ℤ → Submodule K (CoreArithmeticNs16 S fun _ : ν × A => m + 1) := mvpolyPolyDef_1098 p m (submoduleDef_274 K S)
  have hΦ : SubmoduleStruct36 Φ := witt_subspace_prop_lem_516 p m (ν × A)
  let ω : (ConvexMeasureNs106 fun _ : κ => m + 1) → ℤ := fun w =>
    (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2
  let γ : σ ⊕ ν → ℤ := Sum.elim (fun _ => (Γ : ℤ)) fun _ => (Γ : ℤ) + 1
  have hC : ∀ s : WittVector p (CoreArithmeticNs16 S fun _ : ν × A => m + 1),
      PolynomialRingsNs712 p m Φ ω 0 (WittVector.map (C : _ →+* WittMvpolyPolyStruct18 m S ν κ A) s) := fun s =>
    PolynomialRingsNs712.witt_eq_of_coeff_lem s fun j _ => witt_subspace_mem_lem_338 (by
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      linarith) _
  have hS : ∀ s : WittVector p S, PolynomialRingsNs712 p m Φ ω 0
      (WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (CoreArithmeticNs16 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, PolynomialRingsNs712 p m Φ ω 0
      (WittVector.map (algebraMap K (WittMvpolyPolyStruct18 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (WittMvpolyPolyStruct18 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (CoreArithmeticNs16 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have h_mem_hyp_1450 : ∀ a ∈ A, PolynomialRingsNs712 p m Φ ω Γ (threeSiteGhzOrWittVar p (fun _ : κ => m + 1)
      (CoreArithmeticNs16 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine PolynomialRingsNs712.threeSiteGhzOrWittVar hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have h_step_hyp_39092 : ∀ a ∉ A, PolynomialRingsNs712 p m Φ ω (Γ + 1)
      (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (CoreArithmeticNs16 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine PolynomialRingsNs712.threeSiteGhzOrWittVar hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_neg ha]
    exact le_of_eq (by ring)
  have h_step_hyp_37278 : ∀ a, PolynomialRingsNs712 p m Φ ω Γ (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (CoreArithmeticNs16 S fun _ : ν × A => m + 1) a) := by
    intro a
    by_cases ha : a ∈ A
    · exact h_mem_hyp_1450 a ha
    · exact PolynomialRingsNs712.mono hΦ (by omega) (h_step_hyp_39092 a ha)
  have h_step_hyp_48474 : ∀ l, PolynomialRingsNs712 p m Φ ω Γ (wittWittMatrixDef v A l) := by
    intro l
    refine PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun a _ => ?_
    exact PolynomialRingsNs712.mono hΦ (by omega) (PolynomialRingsNs712.mul hSub hΦ (hS (v l a)) (h_step_hyp_37278 a))
  have hx : ∀ l, PolynomialRingsNs712 p m Φ ω 0 (WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) (x l)) :=
      fun l => hS _
  have h_step_hyp_43010 : ∀ q, PolynomialRingsNs712 p m Φ ω 1 (WittVector.map (C : _ →+* WittMvpolyPolyStruct18 m S ν κ A)
      (wittWittMvpolyDef_14 (m := m) ρ x v A q)) := by
    intro q
    refine PolynomialRingsNs712.witt_eq_of_coeff_lem _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp only [wittWittMvpolyDef_14, WittVector.coeff_mk, dif_pos hj']
    refine witt_subspace_mem_lem_120 _ ?_
    show (0 : ℤ) ≤ _ + (p : ℤ) ^ j
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    nlinarith
  have h_step_hyp_29500 : ∀ l, PolynomialRingsNs712 p m Φ ω (γ l) (wittMvpolyDef_36 ρ x v A l) := by
    rintro (s | i)
    · exact h_step_hyp_48474 (.inl s)
    · have hT := (PolynomialRingsNs712.deriv_sum_eq_of_mvpoly_poly_lem_4 hSub hΦ (WittVector.map (algebraMap K (WittMvpolyPolyStruct18 m S ν κ A)))
        (fun l => WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) (x l)) (wittWittMatrixDef v A) hK hx
        (Int.natCast_nonneg Γ) h_step_hyp_48474 (ρ i)).2
      show PolynomialRingsNs712 p m Φ ω ((Γ : ℤ) + 1) (_ + _ + _)
      refine (PolynomialRingsNs712.add hSub hΦ (PolynomialRingsNs712.add hSub hΦ (PolynomialRingsNs712.mono hΦ (by omega) hT) ?_).1 ?_).1
      · refine PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun a ha => ?_
        have h0 : PolynomialRingsNs712 p m Φ ω 0 (∑ l, eval₂ (WittVector.map (algebraMap K (WittMvpolyPolyStruct18 m S ν κ A)))
            (fun l => WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) (x l)) (pderiv l (ρ i)) *
              WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) (v l a)) :=
          PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun l _ =>
            PolynomialRingsNs712.mono hΦ (by omega) (PolynomialRingsNs712.mul hSub hΦ (PolynomialRingsNs712.eval hSub hΦ _ _ hK hx _) (hS _))
        exact PolynomialRingsNs712.mono hΦ (by omega) (PolynomialRingsNs712.mul hSub hΦ h0 (h_step_hyp_39092 a (Finset.mem_compl.1 ha)))
      · refine PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun a _ => ?_
        exact PolynomialRingsNs712.mono hΦ (by omega) (PolynomialRingsNs712.mul hSub hΦ (h_step_hyp_43010 (i, a)) (h_mem_hyp_1450 a a.2))
  have hM := PolynomialRingsNs712.mvpoly_poly_supp_le_lem hSub hΦ γ (wittMvpolyDef_36 ρ x v A) h_step_hyp_29500 I' I
  have h0 := witt_subspace_le_of_coeff_lem hM h
  rw [sum_mem_lem_690 hΓ A I, sum_eq_lem_1312 hΓ I'] at h0
  omega

end Arithmetic2.FixedDegree.WittSubspaceNs682

end
