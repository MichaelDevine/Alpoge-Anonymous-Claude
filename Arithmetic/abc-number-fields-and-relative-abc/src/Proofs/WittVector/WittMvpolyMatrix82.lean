import Proofs.WittVector.WittMvpolyMatrix91
import Proofs.WittVector.WittDerivationMvpolyDefs2

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs4026
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

abbrev auxDef_6098 (m : ℕ) (S ν κ : Type) [CommRing S] (A : Finset κ) : Type :=
  AuxStruct4 (AuxStruct4 S fun _ : ν × A => m + 1) fun _ : κ => m + 1

def wittMvpolyMatrixDef_13 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector p (AuxStruct4 S fun _ : ν × A => m + 1) :=
  WittVector.mk p fun j => if h : j < m + 1 then X ⟨(q, j), h⟩ else C
      ((aux_sym_10816 p ρ x v A q).coeff j)

def aux_sym_9076 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (AuxStruct4 S fun _ : ν × A => m + 1) →ₐ[S] S :=
  aeval fun q => (aux_sym_10816 p ρ x v A q.1.1).coeff q.1.2

def wittMatrixAlgHomDef_2 (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector p (auxDef_6098 m S ν κ A) :=
  ∑ a, WittVector.map (algebraMap S _) (v l a) * aux_sym_3790 p (fun _ : κ => m + 1) _ a

def wittMvpolyMatrixDef_15 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    aux_sym_3628 p (σ ⊕ ν) (auxDef_6098 m S ν κ A) :=
  Sum.elim (fun s => wittMatrixAlgHomDef_2 v A (.inl s)) fun i =>
    (eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l) +
        wittMatrixAlgHomDef_2 v A l) (ρ i) -
      eval₂ (WittVector.map (algebraMap K _))
          (fun l => WittVector.map (algebraMap S _) (x l)) (ρ i) -
      ∑ l, eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l))
        (pderiv l (ρ i)) * wittMatrixAlgHomDef_2 v A l) +
    ∑ a ∈ Aᶜ, (∑ l, eval₂ (WittVector.map (algebraMap K _))
        (fun l => WittVector.map (algebraMap S _) (x l)) (pderiv l (ρ i)) *
          WittVector.map (algebraMap S _) (v l a)) * aux_sym_3790 p (fun _ : κ => m + 1) _ a +
    ∑ a : A, WittVector.map C (wittMvpolyMatrixDef_13 (m := m) ρ x v A (i, a)) *
      aux_sym_3790 p (fun _ : κ => m + 1) _ a

private theorem map_eval₂ {R T U ι : Type} [CommRing R] [CommRing T] [CommRing U] (f : R →+* T)
    (g : T →+* U) (z : ι → WittVector p T) (P : MvPolynomial ι (WittVector p R)) :
    WittVector.map g (eval₂ (WittVector.map f) z P) =
      eval₂ (WittVector.map (g.comp f)) (fun l => WittVector.map g (z l)) P := by
  rw [eval₂_comp_left]
  congr 1

private theorem ring_hom_alg_hom_lem_5 :
    (C : S →+* AuxStruct4 S fun _ : κ => m + 1).comp (algebraMap K S) =
      algebraMap K (AuxStruct4 S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  simp [MvPolynomial.algebraMap_apply]

private theorem eq_of_witt_mvpoly_lem (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : aux_sym_3628 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (s : S) :
    (aux_sym_9076 (m := m) ρ x v A).toRingHom (C s) = s := by
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aux_sym_9076, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]

private theorem mvpoly_alg_hom_eq_of_witt_lem (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : aux_sym_3628 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (MvPolynomial.map (aux_sym_9076 (m := m) ρ x v A).toRingHom).comp
        (algebraMap K (auxDef_6098 m S ν κ A)) = algebraMap K (AuxStruct4 S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, map_C,
    eq_of_witt_mvpoly_lem, MvPolynomial.algebraMap_apply]

private theorem witt_alg_hom_lem_2 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : aux_sym_3628 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (s : WittVector p S) :
    WittVector.map (MvPolynomial.map (aux_sym_9076 (m := m) ρ x v A).toRingHom)
      (WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) s) = WittVector.map C s := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq, map_C, eq_of_witt_mvpoly_lem, WittVector.map_coeff]

private theorem witt_lem_55 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : aux_sym_3628 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (a : κ) :
    WittVector.map (MvPolynomial.map (aux_sym_9076 (m := m) ρ x v A).toRingHom)
      (aux_sym_3790 p (fun _ : κ => m + 1) (AuxStruct4 S fun _ : ν × A => m + 1) a) =
        aux_sym_3790 p (fun _ : κ => m + 1) S a := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

private theorem witt_mvpoly_of_matrix_lem (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : aux_sym_3628 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector.map (MvPolynomial.map (aux_sym_9076 (m := m) ρ x v A).toRingHom)
      (WittVector.map (C : (AuxStruct4 S fun _ : ν × A => m + 1) →+* auxDef_6098 m S ν κ A)
        (wittMvpolyMatrixDef_13 (m := m) ρ x v A q)) =
        WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1) (aux_sym_10816 p ρ x v A q) := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, wittMvpolyMatrixDef_13, WittVector.coeff_mk, map_C]
  congr 1
  split_ifs with h
  · rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aux_sym_9076]
    exact aeval_X _ _
  · rw [eq_of_witt_mvpoly_lem]

private theorem witt_mvpoly_eq_of_matrix_lem_2 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : aux_sym_3628 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (aux_sym_9076 (m := m) ρ x v A).toRingHom)
      (wittMatrixAlgHomDef_2 (m := m) v A l) = wittMatrixSumDef p m v l := by
  simp only [wittMatrixAlgHomDef_2, wittMatrixSumDef, map_sum, map_mul, witt_alg_hom_lem_2, witt_lem_55]

private theorem witt_ring_hom_of_mvpoly_lem_8 (x : aux_sym_3628 p (σ ⊕ ν) S) (P : MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1) (wittMvpolyRingHomDef p K x P) =
      eval₂ (WittVector.map (algebraMap K (AuxStruct4 S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l)) P := by
  rw [aux_sym_5167.aux_sym_10678.AuxNs243.wittMvpolyRingHomDef, coe_eval₂Hom, map_eval₂, ring_hom_alg_hom_lem_5]

private theorem eq_of_witt_mvpoly_lem_5 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : aux_sym_3628 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (s : σ) :
    wittMvpolyMatrixDef_3 p m ρ x v (.inl s) = wittMatrixSumDef p m v (.inl s) := by
  simp [wittMvpolyMatrixDef_3, wittMvpolyAlgHomDef]

private theorem witt_alg_hom_of_mvpoly_lem (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : aux_sym_3628 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (i : ν) :
    wittMvpolyMatrixDef_3 p m ρ x v (.inr i) =
      eval₂ (WittVector.map (algebraMap K (AuxStruct4 S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + wittMatrixSumDef p m v l) (ρ i) -
      WittVector.map C (wittMvpolyRingHomDef p K x (ρ i)) := by
  have key := congrArg (fun f => f (ρ i)) (MvPolynomial.ringHom_ext
      (f := (eval₂Hom (WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1)) (wittMatrixSumDef p m v)).comp
        ((aeval (fun l => C (x l) + X l)).toRingHom.comp
          (MvPolynomial.map (WittVector.map (algebraMap K S)))))
      (g := eval₂Hom (WittVector.map (algebraMap K (AuxStruct4 S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + wittMatrixSumDef p m v l)) ?_ ?_)
  · simp only [wittMvpolyMatrixDef_3, wittMvpolyAlgHomDef, Sum.elim_inr, eval₂_sub, eval₂_C]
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

private theorem finsupp_lem_62 {ι : Type} (d : aux_sym_87 fun _ : ι => m + 1) :
    aux_sym_377 p (1 : ι → ℝ) d =
      ((Finsupp.weight (fun q : aux_sym_384 fun _ : ι => m + 1 => p ^ q.1.2) d : ℕ) : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, aux_sym_3308, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

theorem witt_mvpoly_eq_of_matrix_lem (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : aux_sym_3628 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (aux_sym_9076 (m := m) ρ x v A).toRingHom)
      (wittMvpolyMatrixDef_15 ρ x v A l) = wittMvpolyMatrixDef_3 p m ρ x v l := by
  cases l with
  | inl s =>
    simp only [wittMvpolyMatrixDef_15, Sum.elim_inl]
    rw [witt_mvpoly_eq_of_matrix_lem_2, eq_of_witt_mvpoly_lem_5]
  | inr i =>
    rw [witt_alg_hom_of_mvpoly_lem]
    simp only [wittMvpolyMatrixDef_15, Sum.elim_inr, map_add, map_sub, map_sum, map_mul, map_eval₂,
      mvpoly_alg_hom_eq_of_witt_lem, witt_alg_hom_lem_2, witt_mvpoly_eq_of_matrix_lem_2, witt_lem_55, witt_mvpoly_of_matrix_lem,
      ← witt_ring_hom_of_mvpoly_lem_8, aux_sym_10816]
    have hsum : ∑ l, WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1)
          (wittMvpolyRingHomDef p K x (pderiv l (ρ i))) * wittMatrixSumDef p m v l =
        ∑ a ∈ Aᶜ, (∑ l, WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1)
          (wittMvpolyRingHomDef p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            aux_sym_3790 p (fun _ : κ => m + 1) S a +
        ∑ a : A, (∑ l, WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1)
          (wittMvpolyRingHomDef p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            aux_sym_3790 p (fun _ : κ => m + 1) S a := by
      rw [Finset.sum_coe_sort A (fun a => (∑ l, WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1)
          (wittMvpolyRingHomDef p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            aux_sym_3790 p (fun _ : κ => m + 1) S a), Finset.sum_compl_add_sum]
      simp only [wittMatrixSumDef, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hsum]
    abel

theorem coeff_of_mvpoly_lem_12 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : aux_sym_3628 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1) (I : aux_sym_87 fun _ : κ => m + 1) :
    (ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyMatrixDef_3 p m ρ x v) (monomial I' 1)).coeff I =
      aux_sym_9076 ρ x v A ((ev (AuxStruct4 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1)
        (wittMvpolyMatrixDef_15 ρ x v A) (monomial I' 1)).coeff I) := by
  have hN := funext (witt_mvpoly_eq_of_matrix_lem (m := m) ρ x v A)
  rw [← hN]
  have aux_sym_398 : ev S (fun _ : σ ⊕ ν => m + 1) (fun l =>
      WittVector.map (MvPolynomial.map (aux_sym_9076 (m := m) ρ x v A).toRingHom)
        (wittMvpolyMatrixDef_15 (m := m) ρ x v A l)) (monomial I' 1) =
      MvPolynomial.map (aux_sym_9076 (m := m) ρ x v A).toRingHom
        (ev (AuxStruct4 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (wittMvpolyMatrixDef_15 ρ x v A)
          (monomial I' 1)) := by
    simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_pow,
      WittVector.map_coeff]
  rw [aux_sym_398, coeff_map]
  rfl

theorem i_sup_mem_of_witt_mvpoly_lem (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : aux_sym_3628 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (P : ℕ → Prop) (J : Submodule K S) (f : AuxStruct4 S fun _ : ν × A => m + 1)
    (hf : ∀ d, f.coeff d ≠ 0 →
      P (Finsupp.weight (fun q : aux_sym_384 fun _ : ν × A => m + 1 => p ^ q.1.2) d) ∧ f.coeff d ∈ J) :
    aux_sym_9076 ρ x v A f ∈ ⨆ (U : ℕ) (_ : P U), wittMvpolyMatrixDef_9 p m ρ x v A U * J := by
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨hP, aux_sym_5952⟩ := hf d (mem_support_iff.1 hd)
  refine Submodule.mem_iSup_of_mem
    (Finsupp.weight (fun q : aux_sym_384 fun _ : ν × A => m + 1 => p ^ q.1.2) d)
    (Submodule.mem_iSup_of_mem hP ?_)
  have h_step_16576 : aux_sym_9076 ρ x v A (monomial d (f.coeff d)) =
      ev K (fun _ : ν × A => m + 1) (aux_sym_10816 p ρ x v A) (monomial d 1) * f.coeff d := by
    simp only [aux_sym_9076, ev, aeval_monomial, map_one, one_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [h_step_16576]
  refine Submodule.mul_mem_mul (Submodule.mem_map_of_mem ?_) aux_sym_5952
  have aux_sym_8921 := finsupp_lem_62 (p := p) d
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [submoduleDef_52, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, aux_sym_8921]
  · rw [submoduleDef_45, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, aux_sym_8921]
end Frame

end aux_sym_5167.AuxNs1036.AuxNs4026

end

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs4026
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

private def aux_sym_8490 (K S : Type) [Field K] [CommRing S] [Algebra K S] (n : ℤ) (U : ℕ) :
    Submodule K S :=
  if 0 ≤ n + (U : ℤ) then ⊤ else ⊥

section h_step_25690
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

private theorem aux_lem_17083 (p m : ℕ) (μ : Type) :
    SubmoduleStruct3 (auxDef_10656 (μ := μ) p m (aux_sym_8490 K S)) := by
  apply of_submodule_lem_21
  · intro U a b hab
    unfold aux_sym_8490
    by_cases h : 0 ≤ a + (U : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · simp [aux_sym_8490]
  · intro a b U U'
    unfold aux_sym_8490
    by_cases h : 0 ≤ a + b + ((U + U' : ℕ) : ℤ)
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      by_cases ha : 0 ≤ a + (U : ℤ)
      · have hb : ¬ 0 ≤ b + (U' : ℤ) := by push_cast at h; omega
        rw [if_neg hb, Submodule.mul_bot]
      · rw [if_neg ha, Submodule.bot_mul]

private theorem aux_mem_lem_1459 {p m : ℕ} {μ : Type} {n : ℤ} (hn : 0 ≤ n)
    (f : AuxStruct4 S fun _ : μ => m + 1) : f ∈ auxDef_10656 p m (aux_sym_8490 K S) n := by
  refine fun d => ?_
  unfold aux_sym_8490
  rw [if_pos (by positivity)]
  exact Submodule.mem_top

private theorem le_of_coeff_lem_5 {p m : ℕ} {μ : Type} {n : ℤ} {f : AuxStruct4 S fun _ : μ => m + 1}
    (hf : f ∈ auxDef_10656 p m (aux_sym_8490 K S) n) {d : aux_sym_87 fun _ : μ => m + 1} (hd : f.coeff d ≠ 0) :
    0 ≤ n + (Finsupp.weight (fun v : aux_sym_384 fun _ : μ => m + 1 => p ^ v.1.2) d : ℤ) := by
  have h := hf d
  unfold aux_sym_8490 at h
  split_ifs at h with h'
  · exact h'
  · exact absurd ((Submodule.mem_bot K).1 h) hd
private theorem aux_mem_lem_650 {p m : ℕ} {μ : Type} (w : aux_sym_384 fun _ : μ => m + 1) {n : ℤ}
    (hn : 0 ≤ n + (p : ℤ) ^ w.1.2) :
    (X w : AuxStruct4 S fun _ : μ => m + 1) ∈ auxDef_10656 p m (aux_sym_8490 K S) n := by
  classical
  refine fun e => ?_
  by_cases he : Finsupp.single w 1 = e
  · subst he
    unfold aux_sym_8490
    rw [if_pos]
    · exact Submodule.mem_top
    · simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hn
  · rw [MvPolynomial.coeff_X, if_neg he]
    exact zero_mem _
end h_step_25690

private theorem finsupp_sum_mem_of_finset_lem {p m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (A : Finset κ) (I : aux_sym_87 fun _ : κ => m + 1) :
    Finsupp.weight (fun w : aux_sym_384 fun _ : κ => m + 1 =>
        (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2) I =
      (index p m Γ I : ℤ) + ((∑ a ∈ Aᶜ, aux_sym_8248 p I a : ℕ) : ℤ) := by
  simp only [index, aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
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

private theorem finsupp_sum_lem_6 {p m : ℕ} {σ ν : Type} [Fintype ν] [DecidableEq σ]
    [DecidableEq ν] {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1) :
    Finsupp.weight (fun w : aux_sym_384 fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 *
        ((Sum.elim (fun _ => (Γ : ℤ)) (fun _ => (Γ : ℤ) + 1) : σ ⊕ ν → ℤ) w.1.1 - 2 * w.1.2)) I' =
      (index p m Γ I' : ℤ) + ((∑ i, aux_sym_8248 p I' (Sum.inr i) : ℕ) : ℤ) := by
  simp only [index, aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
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

theorem aux_le_lem_3293 [DecidableEq σ] [DecidableEq ν] (hSub : AuxNs312) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1)
    (I : aux_sym_87 fun _ : κ => m + 1) (d : aux_sym_87 fun _ : ν × A => m + 1)
    (h : ((ev (AuxStruct4 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (wittMvpolyMatrixDef_15 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    index p m Γ I' + ∑ i, aux_sym_8248 p I' (Sum.inr i) ≤ index p m Γ I + ∑ a ∈ Aᶜ, aux_sym_8248 p I a +
      Finsupp.weight (fun q : aux_sym_384 fun _ : ν × A => m + 1 => p ^ q.1.2) d := by
  let Φ : ℤ → Submodule K (AuxStruct4 S fun _ : ν × A => m + 1) := auxDef_10656 p m (aux_sym_8490 K S)
  have hΦ : SubmoduleStruct3 Φ := aux_lem_17083 p m (ν × A)
  let ω : (aux_sym_384 fun _ : κ => m + 1) → ℤ := fun w =>
    (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2
  let γ : σ ⊕ ν → ℤ := Sum.elim (fun _ => (Γ : ℤ)) fun _ => (Γ : ℤ) + 1
  have hC : ∀ s : WittVector p (AuxStruct4 S fun _ : ν × A => m + 1),
      AuxStruct114 p m Φ ω 0 (WittVector.map (C : _ →+* auxDef_6098 m S ν κ A) s) := fun s =>
    AuxStruct114.aux_lem_390 s fun j _ => aux_mem_lem_1459 (by
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      linarith) _
  have hS : ∀ s : WittVector p S, AuxStruct114 p m Φ ω 0
      (WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (AuxStruct4 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, AuxStruct114 p m Φ ω 0
      (WittVector.map (algebraMap K (auxDef_6098 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (auxDef_6098 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (AuxStruct4 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have h_step_17950 : ∀ a ∈ A, AuxStruct114 p m Φ ω Γ (aux_sym_3790 p (fun _ : κ => m + 1)
      (AuxStruct4 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine AuxStruct114.aux_sym_3790 hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have h_step_34546 : ∀ a ∉ A, AuxStruct114 p m Φ ω (Γ + 1)
      (aux_sym_3790 p (fun _ : κ => m + 1) (AuxStruct4 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine AuxStruct114.aux_sym_3790 hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_neg ha]
    exact le_of_eq (by ring)
  have h_step_32912 : ∀ a, AuxStruct114 p m Φ ω Γ (aux_sym_3790 p (fun _ : κ => m + 1) (AuxStruct4 S fun _ : ν × A => m + 1) a) := by
    intro a
    by_cases ha : a ∈ A
    · exact h_step_17950 a ha
    · exact AuxStruct114.mono hΦ (by omega) (h_step_34546 a ha)
  have h_step_42902 : ∀ l, AuxStruct114 p m Φ ω Γ (wittMatrixAlgHomDef_2 v A l) := by
    intro l
    refine AuxStruct114.aux_sym_39 hSub hΦ _ _ fun a _ => ?_
    exact AuxStruct114.mono hΦ (by omega) (AuxStruct114.mul hSub hΦ (hS (v l a)) (h_step_32912 a))
  have hx : ∀ l, AuxStruct114 p m Φ ω 0 (WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) (x l)) :=
      fun l => hS _
  have h_step_37986 : ∀ q, AuxStruct114 p m Φ ω 1 (WittVector.map (C : _ →+* auxDef_6098 m S ν κ A)
      (wittMvpolyMatrixDef_13 (m := m) ρ x v A q)) := by
    intro q
    refine AuxStruct114.aux_lem_390 _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp only [wittMvpolyMatrixDef_13, WittVector.coeff_mk, dif_pos hj']
    refine aux_mem_lem_650 _ ?_
    show (0 : ℤ) ≤ _ + (p : ℤ) ^ j
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    nlinarith
  have h_step_26073 : ∀ l, AuxStruct114 p m Φ ω (γ l) (wittMvpolyMatrixDef_15 ρ x v A l) := by
    rintro (s | i)
    · exact h_step_42902 (.inl s)
    · have hT := (AuxStruct114.aux_decl_174 hSub hΦ (WittVector.map (algebraMap K (auxDef_6098 m S ν κ A)))
        (fun l => WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) (x l)) (wittMatrixAlgHomDef_2 v A) hK hx
        (Int.natCast_nonneg Γ) h_step_42902 (ρ i)).2
      show AuxStruct114 p m Φ ω ((Γ : ℤ) + 1) (_ + _ + _)
      refine (AuxStruct114.add hSub hΦ (AuxStruct114.add hSub hΦ (AuxStruct114.mono hΦ (by omega) hT) ?_).1 ?_).1
      · refine AuxStruct114.aux_sym_39 hSub hΦ _ _ fun a ha => ?_
        have h0 : AuxStruct114 p m Φ ω 0 (∑ l, eval₂ (WittVector.map (algebraMap K (auxDef_6098 m S ν κ A)))
            (fun l => WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) (x l)) (pderiv l (ρ i)) *
              WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) (v l a)) :=
          AuxStruct114.aux_sym_39 hSub hΦ _ _ fun l _ =>
            AuxStruct114.mono hΦ (by omega) (AuxStruct114.mul hSub hΦ (AuxStruct114.eval hSub hΦ _ _ hK hx _) (hS _))
        exact AuxStruct114.mono hΦ (by omega) (AuxStruct114.mul hSub hΦ h0 (h_step_34546 a (Finset.mem_compl.1 ha)))
      · refine AuxStruct114.aux_sym_39 hSub hΦ _ _ fun a _ => ?_
        exact AuxStruct114.mono hΦ (by omega) (AuxStruct114.mul hSub hΦ (h_step_37986 (i, a)) (h_step_17950 a a.2))
  have hM := AuxStruct114.aux_decl_206 hSub hΦ γ (wittMvpolyMatrixDef_15 ρ x v A) h_step_26073 I' I
  have h0 := le_of_coeff_lem_5 hM h
  rw [finsupp_sum_mem_of_finset_lem hΓ A I, finsupp_sum_lem_6 hΓ I'] at h0
  omega

end aux_sym_5167.AuxNs1036.AuxNs4026

end
