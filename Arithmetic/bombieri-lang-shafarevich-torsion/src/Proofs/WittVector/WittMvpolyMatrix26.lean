import Proofs.WittVector.WittDerivationMvpolyDefs
import Proofs.WittVector.WittMvpolyMatrix15

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs4026
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

section AuxNs896
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]

def submoduleDef_132 (L : ℤ) (n : ℤ) (U : ℕ) : Submodule K S :=
  if L * U ≤ n then ⊤ else ⊥

private theorem aux_sym_665 {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S} {n : ℤ}
    {f : AuxStruct4 S fun _ : μ => m + 1} :
    f ∈ auxDef_10656 p m Ψ n ↔
      ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight (fun v : aux_sym_384 fun _ : μ => m + 1 => p ^ v.1.2) d) :=
  Iff.rfl

theorem aux_lem_26511 (p m : ℕ) (L : ℤ) :
    SubmoduleStruct3 (auxDef_10656 (μ := μ) p m (submoduleDef_132 (K := K) (S := S) L)) := by
  refine of_submodule_lem_21 (fun U a b hab => ?_) ?_ (fun a b U U' => ?_)
  · unfold submoduleDef_132
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · exact bot_le
    · exact le_rfl
  · simp [submoduleDef_132]
  · unfold submoduleDef_132
    split_ifs with h1 h2 h3 <;> simp_all
    push_cast
    linarith

theorem aux_mem_lem_2498 {p m : ℕ} {L n : ℤ} (hn : 0 ≤ n) (s : S) :
    (C s : AuxStruct4 S fun _ : μ => m + 1) ∈ auxDef_10656 p m (submoduleDef_132 (K := K) L) n := by
  classical
  rw [aux_sym_665]
  intro d
  rw [coeff_C]
  split_ifs with h
  · subst h
    simp [submoduleDef_132, hn]
  · exact zero_mem _

theorem aux_mem_lem_874 {p m : ℕ} {L n : ℤ} (v : aux_sym_384 fun _ : μ => m + 1)
    (hn : L * p ^ v.1.2 ≤ n) :
    (X v : AuxStruct4 S fun _ : μ => m + 1) ∈ auxDef_10656 p m (submoduleDef_132 (K := K) L) n := by
  classical
  rw [aux_sym_665]
  intro d
  rw [coeff_X']
  split_ifs with h
  · subst h
    simp [submoduleDef_132, Finsupp.weight_single, hn]
  · exact zero_mem _
end AuxNs896

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

def finsetDef_375 (A : Finset κ) (L : ℤ) (v : aux_sym_384 fun _ : κ => m + 1) : ℤ :=
  if v.1.1 ∈ A then L * p ^ v.1.2 else 0

theorem finsupp_sum_eq_of_finset_lem_6 (A : Finset κ) (L : ℤ) (I : aux_sym_87 fun _ : κ => m + 1) :
    Finsupp.weight (finsetDef_375 (p := p) A L) I = L * ∑ a ∈ A, (aux_sym_8248 p I a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, aux_sym_8248, Nat.cast_sum, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [finsetDef_375, Nat.cast_mul, Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, mul_ite,
    mul_zero]
  rw [Finset.sum_ite_eq, nsmul_eq_mul]
  split_ifs <;> ring

theorem witt_of_ring_hom_finset_lem {R : Type} [CommRing R] {L : ℤ} {A : Finset κ}
    (f : R →+* auxDef_6098 m S ν κ A) (hf : ∀ r, ∃ s : S, f r = C (C s)) (y : WittVector p R) :
    AuxStruct114 p m (auxDef_10656 (μ := ν × A) p m (submoduleDef_132 (K := K) L)) (finsetDef_375 (p := p) A L) 0
      (WittVector.map f y) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff]
  obtain ⟨s, hs⟩ := hf (y.coeff j)
  rw [hs, coeff_C]
  split_ifs with h
  · subst h
    refine aux_mem_lem_2498 ?_ s
    simp only [map_zero, zero_sub]
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    linarith
  · exact zero_mem _

theorem of_witt_mvpoly_lem_11 (hSub : AuxNs312) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : aux_sym_3628 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) {L : ℤ}
    (hL : 0 ≤ L) (l : σ ⊕ ν) :
    AuxStruct114 p m (auxDef_10656 (μ := ν × A) p m (submoduleDef_132 (K := K) L)) (finsetDef_375 (p := p) A L) 0
      (wittMvpolyMatrixDef_15 ρ x v A l) := by
  have hΦ := aux_lem_26511 (K := K) (S := S) (μ := ν × A) p m L
  have h_step_27184 : ∀ {a b : WittVector p (auxDef_6098 m S ν κ A)},
      AuxStruct114 p m (auxDef_10656 (μ := ν × A) p m (submoduleDef_132 (K := K) L)) (finsetDef_375 (p := p) A L) 0 a →
      AuxStruct114 p m (auxDef_10656 (μ := ν × A) p m (submoduleDef_132 (K := K) L)) (finsetDef_375 (p := p) A L) 0 b →
      AuxStruct114 p m (auxDef_10656 (μ := ν × A) p m (submoduleDef_132 (K := K) L)) (finsetDef_375 (p := p) A L) 0
        (a * b) := fun ha hb => by
    have := AuxStruct114.mul hSub hΦ ha hb
    rwa [zero_add] at this
  have hK : ∀ b : WittVector p K, AuxStruct114 p m (auxDef_10656 (μ := ν × A) p m (submoduleDef_132 (K := K) L))
      (finsetDef_375 (p := p) A L) 0 (WittVector.map (algebraMap K (auxDef_6098 m S ν κ A)) b) :=
    witt_of_ring_hom_finset_lem _ fun r => ⟨algebraMap K S r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hS : ∀ s : WittVector p S, AuxStruct114 p m (auxDef_10656 (μ := ν × A) p m (submoduleDef_132 (K := K) L))
      (finsetDef_375 (p := p) A L) 0 (WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) s) :=
    witt_of_ring_hom_finset_lem _ fun r => ⟨r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hu : ∀ a : κ, AuxStruct114 p m (auxDef_10656 (μ := ν × A) p m (submoduleDef_132 (K := K) L))
      (finsetDef_375 (p := p) A L) 0 (aux_sym_3790 p (fun _ : κ => m + 1) (AuxStruct4 S fun _ : ν × A => m + 1) a) :=
    fun a => AuxStruct114.aux_sym_3790 hΦ a fun j hj => by
      have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j * L := by positivity
      simp only [finsetDef_375]
      split_ifs <;> nlinarith
  have hfr : ∀ l, AuxStruct114 p m (auxDef_10656 (μ := ν × A) p m (submoduleDef_132 (K := K) L))
      (finsetDef_375 (p := p) A L) 0 (wittMatrixAlgHomDef_2 (m := m) v A l) := fun l =>
    AuxStruct114.aux_sym_39 hSub hΦ _ _ fun a _ => h_step_27184 (hS _) (hu a)
  have aux_sym_398 : ∀ z : σ ⊕ ν → WittVector p (auxDef_6098 m S ν κ A),
      (∀ l, AuxStruct114 p m (auxDef_10656 (μ := ν × A) p m (submoduleDef_132 (K := K) L)) (finsetDef_375 (p := p) A L) 0
        (z l)) → ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K),
      AuxStruct114 p m (auxDef_10656 (μ := ν × A) p m (submoduleDef_132 (K := K) L)) (finsetDef_375 (p := p) A L) 0
        (eval₂ (WittVector.map (algebraMap K (auxDef_6098 m S ν κ A))) z F) :=
    fun z hz F => AuxStruct114.eval hSub hΦ _ z hK hz F
  have hx : ∀ l, AuxStruct114 p m (auxDef_10656 (μ := ν × A) p m (submoduleDef_132 (K := K) L))
      (finsetDef_375 (p := p) A L) 0 (WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) (x l)) :=
    fun l => hS _
  cases l with
  | inl s => exact hfr _
  | inr i =>
    have hT : ∀ a : A, AuxStruct114 p m (auxDef_10656 (μ := ν × A) p m (submoduleDef_132 (K := K) L))
        (finsetDef_375 (p := p) A L) (-L)
        (WittVector.map C (wittMvpolyMatrixDef_13 (m := m) ρ x v A (i, a))) := fun a =>
      AuxStruct114.aux_lem_390 _ fun j hj => by
        simp only [wittMvpolyMatrixDef_13, WittVector.coeff_mk, dif_pos (show j < m + 1 by omega)]
        refine aux_mem_lem_874 _ ?_
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        nlinarith
    have h_step_33724 : ∀ a : A, AuxStruct114 p m (auxDef_10656 (μ := ν × A) p m (submoduleDef_132 (K := K) L))
        (finsetDef_375 (p := p) A L) L
        (aux_sym_3790 p (fun _ : κ => m + 1) (AuxStruct4 S fun _ : ν × A => m + 1) a) := fun a =>
      AuxStruct114.aux_sym_3790 hΦ (a : κ) fun j hj => by
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        simp only [finsetDef_375, if_pos a.2]
        nlinarith
    show AuxStruct114 _ _ _ _ _ (_ + _ + _)
    refine (AuxStruct114.add hSub hΦ (AuxStruct114.add hSub hΦ ?_ ?_).1 ?_).1
    · exact AuxStruct114.aux_sym_60 hSub hΦ (AuxStruct114.aux_sym_60 hSub hΦ (aux_sym_398 _ (fun l => (AuxStruct114.add hSub hΦ (hx l) (hfr l)).1) _)
        (aux_sym_398 _ hx _)) (AuxStruct114.aux_sym_39 hSub hΦ _ _ fun l _ => h_step_27184 (aux_sym_398 _ hx _) (hfr l))
    · exact AuxStruct114.aux_sym_39 hSub hΦ _ _ fun a _ =>
        h_step_27184 (AuxStruct114.aux_sym_39 hSub hΦ _ _ fun l _ => h_step_27184 (aux_sym_398 _ hx _) (hS _)) (hu a)
    · refine AuxStruct114.aux_sym_39 hSub hΦ _ _ fun a _ => ?_
      have := AuxStruct114.mul hSub hΦ (hT a) (h_step_33724 a)
      rwa [neg_add_cancel] at this

theorem finsupp_sum_le_of_witt_lem (hSub : AuxNs312)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1)
    (I : aux_sym_87 fun _ : κ => m + 1) (d : aux_sym_87 fun _ : ν × A => m + 1)
    (h : ((ev (AuxStruct4 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (wittMvpolyMatrixDef_15 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    Finsupp.weight (fun q : aux_sym_384 fun _ : ν × A => m + 1 => p ^ q.1.2) d ≤ ∑ a ∈ A, aux_sym_8248 p I a := by
  set E : ℤ := Finsupp.weight (fun w : aux_sym_384 fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 * (2 * w.1.2)) I'
    with hE
  have h_step_4308 : 0 ≤ E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have h_step_42058 : Finsupp.weight (fun w : aux_sym_384 fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * ((fun _ => (0 : ℤ)) w.1.1 - 2 * w.1.2)) I' = -E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hΦ := aux_lem_26511 (K := K) (S := S) (μ := ν × A) p m (E + 1)
  have hmem := AuxStruct114.aux_decl_206 hSub hΦ (fun _ => (0 : ℤ)) (wittMvpolyMatrixDef_15 ρ x v A)
    (of_witt_mvpoly_lem_11 hSub ρ x v A (by linarith)) I' I
  rw [aux_sym_665] at hmem
  have hd := hmem d
  rw [h_step_42058, finsupp_sum_eq_of_finset_lem_6] at hd
  unfold submoduleDef_132 at hd
  split_ifs at hd with hc
  · have hT : (0 : ℤ) ≤ ∑ a ∈ A, (aux_sym_8248 p I a : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    have key : ((Finsupp.weight (fun q : aux_sym_384 fun _ : ν × A => m + 1 => p ^ q.1.2) d  : ℕ) : ℤ) ≤
        ∑ a ∈ A, (aux_sym_8248 p I a : ℤ) := by
      by_contra hlt
      push_neg at hlt
      have h1 : ∑ a ∈ A, (aux_sym_8248 p I a : ℤ) + 1 ≤
          ((Finsupp.weight (fun q : aux_sym_384 fun _ : ν × A => m + 1 => p ^ q.1.2) d : ℕ) : ℤ) := by
        omega
      nlinarith
    exact_mod_cast key
  · exact absurd (by simpa using hd) h
end Frame

end aux_sym_5167.AuxNs1036.AuxNs4026
