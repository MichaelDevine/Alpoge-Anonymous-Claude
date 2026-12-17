import Proofs.WittVector.WittDerivationMvpolyDefs2
import Proofs.WittVector.WittMvpolyMatrix82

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
  set E : ℤ := Finsupp.weight (fun w : aux_sym_384 fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * (2 * w.1.2)) I'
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

end

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs4026
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

private theorem aux_sym_6705 {ι R : Type} [CommRing R] (i : ι) (f : MvPolynomial ι R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  classical
  refine Finset.sup_le fun a ha => ?_
  rw [mem_support_iff, coeff_pderiv] at ha
  have h1 : a + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul ha)
  refine le_trans ?_ (le_totalDegree h1)
  show a.degree ≤ (a + Finsupp.single i 1).degree
  rw [map_add]; exact Nat.le_add_right _ _

section Span
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η μ : Type} [CommRing S] [Algebra K S]

def auxDef_8255 (w : η → WittVector p S) (c : ℕ) : ℤ → Submodule K (AuxStruct4 S fun _ : μ => m + 1) :=
  auxDef_10656 p m fun n _ => submoduleDef_114 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)

variable {p m K}

theorem coeff_iff_of_witt_lem {w : η → WittVector p S} {c : ℕ} {n : ℤ} {f : AuxStruct4 S fun _ : μ => m + 1} :
    f ∈ auxDef_8255 p m K w c n ↔ ∀ d, f.coeff d ∈ submoduleDef_114 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m) :=
  Iff.rfl

theorem of_witt_lem_34 [CharP K p] (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S) (c : ℕ) :
    SubmoduleStruct3 (auxDef_8255 p m K (μ := μ) w c) := by
  obtain ⟨hmono, h1, hmul, -⟩ := aux_sym_9614 p K (m + 1) η S w
  refine of_submodule_lem_21 (fun U a b hab => hmono ?_) ?_ (fun a b U U' => ?_)
  · have : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  · simpa using h1
  · rw [Submodule.mul_le]
    intro y hy z hz
    have := hmul _ _ y z hy hz
    convert this using 2
    push_cast
    ring

theorem mem_of_witt_lem_4 {w : η → WittVector p S} {c : ℕ} {n : ℤ} {s : S}
    (hs : s ∈ submoduleDef_114 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)) :
    (C s : AuxStruct4 S fun _ : μ => m + 1) ∈ auxDef_8255 p m K w c n := by
  classical
  rw [coeff_iff_of_witt_lem]
  intro d
  rw [coeff_C]
  split_ifs
  · exact hs
  · exact zero_mem _

theorem mem_of_witt_lem_8 [CharP K p] (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) {w : η → WittVector p S} {c : ℕ} {n : ℤ}
    (hn : 0 ≤ n) (v : aux_sym_384 fun _ : μ => m + 1) :
        (X v : AuxStruct4 S fun _ : μ => m + 1) ∈ auxDef_8255 p m K w c n := by
  classical
  obtain ⟨hmono, h1, -⟩ := aux_sym_9614 p K (m + 1) η S w
  rw [coeff_iff_of_witt_lem]
  intro d
  rw [coeff_X']
  split_ifs
  · refine hmono ?_ h1
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  · exact zero_mem _
end Span

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ] {η : Type}

theorem witt_of_ring_hom_finset_lem_2 (w : η → WittVector p S) (c : ℕ) (A : Finset κ) {R : Type} [CommRing R]
    (f : R →+* auxDef_6098 m S ν κ A) (g : R → S) (hf : ∀ r, f r = C (C (g r))) {γ : ℤ}
    (y : WittVector p R) (hy : ∀ j ≤ m, g (y.coeff j) ∈
      submoduleDef_114 p K (m + 1) w ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - γ)) / (p : ℝ) ^ m)) :
    AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 γ (WittVector.map f y) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, hf, coeff_C]
  split_ifs with h
  · subst h
    refine mem_of_witt_lem_4 ?_
    convert hy j hj using 3
    simp only [map_zero, zero_sub]
    push_cast
    ring
  · exact zero_mem _

theorem coeff_mem_of_witt_lem_8 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (ha : AuxNs1362 p K (m + 1) w c a) {j : ℕ} (hj : j ≤ m) :
    a.coeff j ∈ submoduleDef_114 p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m) := by
  obtain ⟨hmono, -⟩ := aux_sym_9614 p K (m + 1) η S w
  refine hmono ?_ (ha j (Nat.lt_succ_of_le hj))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = c * p ^ j * p ^ m * p * 1 := by ring
    _ ≤ c * p ^ j * p ^ m * p * (2 * j + 1) := by gcongr; linarith
    _ = c * (p ^ j * (2 * j - ((-1 : ℤ) : ℝ))) * p ^ (m + 1) := by push_cast; ring

theorem coeff_mem_lem_59 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (hSub : AuxNs312) {η : Type}
    (w : η → WittVector p S) {c k : ℕ}
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1)
    (I : aux_sym_87 fun _ : κ => m + 1) (d : aux_sym_87 fun _ : ν × A => m + 1)
    (hk : m + 2 ≤ k) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hx : ∀ l, AuxNs1362 p K (m + 1) w c (x l) ∧ ∀ a, AuxNs1362 p K (m + 1) w c (v l a))
    (hI : Finsupp.weight (fun q : aux_sym_384 fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' ≤ k * p ^ m) :
    ((ev (AuxStruct4 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (wittMvpolyMatrixDef_15 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ∈ submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 4 : ℕ) := by
  classical
  have hΦ : SubmoduleStruct3 (auxDef_8255 p m K (μ := ν × A) w c) := of_witt_lem_34 aux_sym_9614 w c
  obtain ⟨hmono, h1, -⟩ := aux_sym_9614 p K (m + 1) η S w
  have h_step_32930 : ∀ {γ γ' δ : ℤ} {a b : WittVector p (auxDef_6098 m S ν κ A)}, δ ≤ γ + γ' →
      AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 γ a →
      AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 γ' b →
      AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 δ (a * b) :=
    fun h ha hb => AuxStruct114.mono hΦ h (AuxStruct114.mul hSub hΦ ha hb)
  have hK : ∀ b : WittVector p K, AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 0
      (WittVector.map (algebraMap K (auxDef_6098 m S ν κ A)) b) := fun b =>
    witt_of_ring_hom_finset_lem_2 w c A _ (algebraMap K S) (fun r => by simp [MvPolynomial.algebraMap_apply]) b
      fun j _ => by
        refine hmono ?_ (by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ h1)
        simp only [Int.cast_zero, sub_zero]
        positivity
  have hS : ∀ s : WittVector p S, (∀ j ≤ m, s.coeff j ∈ submoduleDef_114 p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m)) →
      AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 (-1)
        (WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) s) := fun s hs =>
    witt_of_ring_hom_finset_lem_2 w c A _ id (fun r => by simp [MvPolynomial.algebraMap_apply]) s hs
  have hX : ∀ l, AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) (x l)) := fun l =>
    hS _ fun j hj => coeff_mem_of_witt_lem_8 aux_sym_9614 (hx l).1 hj
  have hV : ∀ l a, AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) (v l a)) := fun l a =>
    hS _ fun j hj => coeff_mem_of_witt_lem_8 aux_sym_9614 ((hx l).2 a) hj
  have hu : ∀ a : κ, AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 0
      (aux_sym_3790 p (fun _ : κ => m + 1) (AuxStruct4 S fun _ : ν × A => m + 1) a) := fun a =>
    AuxStruct114.aux_sym_3790 hΦ a fun j _ => by
      change (p : ℤ) ^ j * ((0 : ℤ) - 2 * j) ≤ 0
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hT : ∀ q, AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 0
      (WittVector.map C (wittMvpolyMatrixDef_13 (m := m) ρ x v A q)) := fun q =>
    AuxStruct114.aux_lem_390 (κ := κ) (ω := 0) _ fun j hj => by
      rw [wittMvpolyMatrixDef_13, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj)]
      refine mem_of_witt_lem_8 aux_sym_9614 ?_ _
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hfr : ∀ l, AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 (-1) (wittMatrixAlgHomDef_2 (m := m) v A l) :=
    fun l => AuxStruct114.aux_sym_39 hSub hΦ _ _ fun a _ => h_step_32930 (by norm_num) (hV l a) (hu a)
  have hE : ∀ z : σ ⊕ ν → WittVector p (auxDef_6098 m S ν κ A),
      (∀ l, AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 (-1) (z l)) →
      ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K), F.totalDegree ≤ k →
      AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 (-(k : ℤ))
        (eval₂ (WittVector.map (algebraMap K (auxDef_6098 m S ν κ A))) z F) :=
    fun z hz F hF => AuxStruct114.eval_of_witt_mvpoly_lem_2 hSub hΦ _ z hK hz F hF
  have hsum : ∀ l, AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) (x l) + wittMatrixAlgHomDef_2 (m := m) v A l) :=
    fun l => (AuxStruct114.add hSub hΦ (hX l) (hfr l)).1
  have aux_sym_2202 : ∀ l, AuxStruct114 p m (auxDef_8255 p m K (μ := ν × A) w c) 0 (-((k : ℤ) + 1))
      (wittMvpolyMatrixDef_15 ρ x v A l) := by
    intro l
    cases l with
    | inl s =>
      simp only [wittMvpolyMatrixDef_15, Sum.elim_inl]
      exact AuxStruct114.mono hΦ (by linarith) (hfr (.inl s))
    | inr i =>
      simp only [wittMvpolyMatrixDef_15, Sum.elim_inr]
      refine (AuxStruct114.add hSub hΦ (AuxStruct114.add hSub hΦ (AuxStruct114.aux_sym_60 hSub hΦ (AuxStruct114.aux_sym_60 hSub hΦ ?_ ?_) ?_) ?_).1 ?_).1
      · exact AuxStruct114.mono hΦ (by linarith) (hE _ hsum _ (hρ i))
      · exact AuxStruct114.mono hΦ (by linarith) (hE _ hX _ (hρ i))
      · exact AuxStruct114.aux_sym_39 hSub hΦ _ _ fun l _ =>
          h_step_32930 (by linarith) (hE _ hX _ ((aux_sym_6705 _ _).trans (hρ i))) (hfr l)
      · exact AuxStruct114.aux_sym_39 hSub hΦ _ _ fun a _ => h_step_32930 (δ := -((k : ℤ) + 1)) (by linarith)
          (AuxStruct114.aux_sym_39 hSub hΦ _ _ fun l _ => h_step_32930 (δ := -((k : ℤ) + 1)) (by linarith)
            (hE _ hX _ ((aux_sym_6705 _ _).trans (hρ i))) (hV l a)) (hu a)
      · exact AuxStruct114.aux_sym_39 hSub hΦ _ _ fun a _ => h_step_32930 (by linarith) (hT _) (hu a)
  have h_step_16576 := AuxStruct114.aux_decl_206 hSub hΦ (fun _ => -((k : ℤ) + 1)) (wittMvpolyMatrixDef_15 ρ x v A) aux_sym_2202 I' I
  rw [coeff_iff_of_witt_lem] at h_step_16576
  refine hmono ?_ (h_step_16576 d)
  beta_reduce
  have h0 : Finsupp.weight (0 : (aux_sym_384 fun _ : κ => m + 1) → ℤ) I = 0 := by
    simp [Finsupp.weight_apply]
  have hN : -Finsupp.weight (fun v : aux_sym_384 fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I' ≤
      ((k : ℤ) + 1 + 2 * m) *
        ((Finsupp.weight (fun q : aux_sym_384 fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hq : (q.1.2 : ℤ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ q.2
    have hIP : (0 : ℤ) ≤ (I' q : ℤ) * (p : ℤ) ^ q.1.2 := by positivity
    nlinarith [mul_nonneg hIP (sub_nonneg.mpr hq)]
  have hW : ((Finsupp.weight (fun q : aux_sym_384 fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) ≤
      k * p ^ m := by exact_mod_cast hI
  have aux_sym_8159 : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) ^ 4 := by
    have e1 : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := by
      gcongr <;> omega
    have h3 : 3 ≤ c + k + 2 := by omega
    calc c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := e1
      _ = 3 * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := by ring
      _ ≤ (c + k + 2) * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h3
      _ = (c + k + 2) ^ 4 := by ring
  have aux_sym_5944 : (c : ℤ) * (Finsupp.weight (0 : (aux_sym_384 fun _ : κ => m + 1) → ℤ) I -
      Finsupp.weight (fun v : aux_sym_384 fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I') ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * (p : ℤ) ^ m := by
    rw [h0, zero_sub]
    have hc : (0 : ℤ) ≤ c := by positivity
    have aux_sym_6142 : (0 : ℤ) ≤ (k : ℤ) + 1 + 2 * m := by positivity
    have h_step_17013 : (c : ℤ) * (k + 1 + 2 * m) * k ≤ (((c + k + 2) ^ 4 : ℕ) : ℤ) := by
      exact_mod_cast aux_sym_8159
    have aux_sym_6094 : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    calc (c : ℤ) * -Finsupp.weight (fun v : aux_sym_384 fun _ : σ ⊕ ν => m + 1 =>
          (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I'
        ≤ c * (((k : ℤ) + 1 + 2 * m) * (k * p ^ m)) :=
          mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_left hW aux_sym_6142)) hc
      _ = (c * (k + 1 + 2 * m) * k) * p ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h_step_17013 aux_sym_6094
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [div_le_iff₀ hp]
  have := (Int.cast_le (R := ℝ)).mpr aux_sym_5944
  push_cast at this ⊢
  linarith

end Frame

end aux_sym_5167.AuxNs1036.AuxNs4026

end
