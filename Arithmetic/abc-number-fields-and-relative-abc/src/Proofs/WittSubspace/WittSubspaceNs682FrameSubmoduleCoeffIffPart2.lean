import Proofs.WittSubspace.WittSubspaceNs682SubmoduleStruct36Part2
import Proofs.WittSubspace.WittSubspaceNs682FrameWittMvpolyPolyPart2

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs682
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

section WittSubspaceNs138
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]

def IsSubmoduleCoeffIffPred4 (L : ℤ) (n : ℤ) (U : ℕ) : Submodule K S :=
  if L * U ≤ n then ⊤ else ⊥

private theorem coeff_iff_of_mvpoly_poly_lem {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S} {n : ℤ}
    {f : CoreArithmeticNs16 S fun _ : μ => m + 1} :
    f ∈ mvpolyPolyDef_1098 p m Ψ n ↔
      ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : μ => m + 1 => p ^ v.1.2) d) :=
  Iff.rfl

theorem witt_subspace_prop_lem_794 (p m : ℕ) (L : ℤ) :
    SubmoduleStruct36 (mvpolyPolyDef_1098 (μ := μ) p m (IsSubmoduleCoeffIffPred4 (K := K) (S := S) L)) := by
  refine witt_subspace_prop_of_submodule_lem_6 (fun U a b hab => ?_) ?_ (fun a b U U' => ?_)
  · unfold IsSubmoduleCoeffIffPred4
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · exact bot_le
    · exact le_rfl
  · simp [IsSubmoduleCoeffIffPred4]
  · unfold IsSubmoduleCoeffIffPred4
    split_ifs with h1 h2 h3 <;> simp_all
    push_cast
    linarith

theorem combinatorics_graph_mem_lem_356 {p m : ℕ} {L n : ℤ} (hn : 0 ≤ n) (s : S) :
    (C s : CoreArithmeticNs16 S fun _ : μ => m + 1) ∈ mvpolyPolyDef_1098 p m (IsSubmoduleCoeffIffPred4 (K := K) L) n := by
  classical
  rw [coeff_iff_of_mvpoly_poly_lem]
  intro d
  rw [coeff_C]
  split_ifs with h
  · subst h
    simp [IsSubmoduleCoeffIffPred4, hn]
  · exact zero_mem _

theorem combinatorics_graph_mem_lem_132 {p m : ℕ} {L n : ℤ} (v : ConvexMeasureNs106 fun _ : μ => m + 1)
    (hn : L * p ^ v.1.2 ≤ n) :
    (X v : CoreArithmeticNs16 S fun _ : μ => m + 1) ∈ mvpolyPolyDef_1098 p m (IsSubmoduleCoeffIffPred4 (K := K) L) n := by
  classical
  rw [coeff_iff_of_mvpoly_poly_lem]
  intro d
  rw [coeff_X']
  split_ifs with h
  · subst h
    simp [IsSubmoduleCoeffIffPred4, Finsupp.weight_single, hn]
  · exact zero_mem _
end WittSubspaceNs138

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

def wittSubspaceDef_874 (A : Finset κ) (L : ℤ) (v : ConvexMeasureNs106 fun _ : κ => m + 1) : ℤ :=
  if v.1.1 ∈ A then L * p ^ v.1.2 else 0

theorem witt_subspace_prop_lem_506 (A : Finset κ) (L : ℤ) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    Finsupp.weight (wittSubspaceDef_874 (p := p) A L) I = L * ∑ a ∈ A, (absDef_436 p I a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, absDef_436, Nat.cast_sum, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [wittSubspaceDef_874, Nat.cast_mul, Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, mul_ite,
    mul_zero]
  rw [Finset.sum_ite_eq, nsmul_eq_mul]
  split_ifs <;> ring

theorem witt_subspace_prop_of_witt_lem_88 {R : Type} [CommRing R] {L : ℤ} {A : Finset κ}
    (f : R →+* WittMvpolyPolyStruct18 m S ν κ A) (hf : ∀ r, ∃ s : S, f r = C (C s)) (y : WittVector p R) :
    PolynomialRingsNs712 p m (mvpolyPolyDef_1098 (μ := ν × A) p m (IsSubmoduleCoeffIffPred4 (K := K) L)) (wittSubspaceDef_874 (p := p) A L) 0
      (WittVector.map f y) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff]
  obtain ⟨s, hs⟩ := hf (y.coeff j)
  rw [hs, coeff_C]
  split_ifs with h
  · subst h
    refine combinatorics_graph_mem_lem_356 ?_ s
    simp only [map_zero, zero_sub]
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    linarith
  · exact zero_mem _

theorem witt_subspace_prop_of_witt_mvpoly_lem_38 (hSub : CoreArithmeticNs160) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) {L : ℤ}
    (hL : 0 ≤ L) (l : σ ⊕ ν) :
    PolynomialRingsNs712 p m (mvpolyPolyDef_1098 (μ := ν × A) p m (IsSubmoduleCoeffIffPred4 (K := K) L)) (wittSubspaceDef_874 (p := p) A L) 0
      (wittMvpolyDef_36 ρ x v A l) := by
  have hΦ := witt_subspace_prop_lem_794 (K := K) (S := S) (μ := ν × A) p m L
  have h_step_hyp_30796 : ∀ {a b : WittVector p (WittMvpolyPolyStruct18 m S ν κ A)},
      PolynomialRingsNs712 p m (mvpolyPolyDef_1098 (μ := ν × A) p m (IsSubmoduleCoeffIffPred4 (K := K) L)) (wittSubspaceDef_874 (p := p) A L) 0 a →
      PolynomialRingsNs712 p m (mvpolyPolyDef_1098 (μ := ν × A) p m (IsSubmoduleCoeffIffPred4 (K := K) L)) (wittSubspaceDef_874 (p := p) A L) 0 b →
      PolynomialRingsNs712 p m (mvpolyPolyDef_1098 (μ := ν × A) p m (IsSubmoduleCoeffIffPred4 (K := K) L)) (wittSubspaceDef_874 (p := p) A L) 0
        (a * b) := fun ha hb => by
    have := PolynomialRingsNs712.mul hSub hΦ ha hb
    rwa [zero_add] at this
  have hK : ∀ b : WittVector p K, PolynomialRingsNs712 p m (mvpolyPolyDef_1098 (μ := ν × A) p m (IsSubmoduleCoeffIffPred4 (K := K) L))
      (wittSubspaceDef_874 (p := p) A L) 0 (WittVector.map (algebraMap K (WittMvpolyPolyStruct18 m S ν κ A)) b) :=
    witt_subspace_prop_of_witt_lem_88 _ fun r => ⟨algebraMap K S r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hS : ∀ s : WittVector p S, PolynomialRingsNs712 p m (mvpolyPolyDef_1098 (μ := ν × A) p m (IsSubmoduleCoeffIffPred4 (K := K) L))
      (wittSubspaceDef_874 (p := p) A L) 0 (WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) s) :=
    witt_subspace_prop_of_witt_lem_88 _ fun r => ⟨r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hu : ∀ a : κ, PolynomialRingsNs712 p m (mvpolyPolyDef_1098 (μ := ν × A) p m (IsSubmoduleCoeffIffPred4 (K := K) L))
      (wittSubspaceDef_874 (p := p) A L) 0 (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (CoreArithmeticNs16 S fun _ : ν × A => m + 1) a) :=
    fun a => PolynomialRingsNs712.threeSiteGhzOrWittVar hΦ a fun j hj => by
      have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j * L := by positivity
      simp only [wittSubspaceDef_874]
      split_ifs <;> nlinarith
  have hfr : ∀ l, PolynomialRingsNs712 p m (mvpolyPolyDef_1098 (μ := ν × A) p m (IsSubmoduleCoeffIffPred4 (K := K) L))
      (wittSubspaceDef_874 (p := p) A L) 0 (wittWittMatrixDef (m := m) v A l) := fun l =>
    PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun a _ => h_step_hyp_30796 (hS _) (hu a)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ z : σ ⊕ ν → WittVector p (WittMvpolyPolyStruct18 m S ν κ A),
      (∀ l, PolynomialRingsNs712 p m (mvpolyPolyDef_1098 (μ := ν × A) p m (IsSubmoduleCoeffIffPred4 (K := K) L)) (wittSubspaceDef_874 (p := p) A L) 0
        (z l)) → ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K),
      PolynomialRingsNs712 p m (mvpolyPolyDef_1098 (μ := ν × A) p m (IsSubmoduleCoeffIffPred4 (K := K) L)) (wittSubspaceDef_874 (p := p) A L) 0
        (eval₂ (WittVector.map (algebraMap K (WittMvpolyPolyStruct18 m S ν κ A))) z F) :=
    fun z hz F => PolynomialRingsNs712.eval hSub hΦ _ z hK hz F
  have hx : ∀ l, PolynomialRingsNs712 p m (mvpolyPolyDef_1098 (μ := ν × A) p m (IsSubmoduleCoeffIffPred4 (K := K) L))
      (wittSubspaceDef_874 (p := p) A L) 0 (WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) (x l)) :=
    fun l => hS _
  cases l with
  | inl s => exact hfr _
  | inr i =>
    have hT : ∀ a : A, PolynomialRingsNs712 p m (mvpolyPolyDef_1098 (μ := ν × A) p m (IsSubmoduleCoeffIffPred4 (K := K) L))
        (wittSubspaceDef_874 (p := p) A L) (-L)
        (WittVector.map C (wittWittMvpolyDef_14 (m := m) ρ x v A (i, a))) := fun a =>
      PolynomialRingsNs712.witt_eq_of_coeff_lem _ fun j hj => by
        simp only [wittWittMvpolyDef_14, WittVector.coeff_mk, dif_pos (show j < m + 1 by omega)]
        refine combinatorics_graph_mem_lem_132 _ ?_
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        nlinarith
    have h_abs_le_hyp_170 : ∀ a : A, PolynomialRingsNs712 p m (mvpolyPolyDef_1098 (μ := ν × A) p m (IsSubmoduleCoeffIffPred4 (K := K) L))
        (wittSubspaceDef_874 (p := p) A L) L
        (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (CoreArithmeticNs16 S fun _ : ν × A => m + 1) a) := fun a =>
      PolynomialRingsNs712.threeSiteGhzOrWittVar hΦ (a : κ) fun j hj => by
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        simp only [wittSubspaceDef_874, if_pos a.2]
        nlinarith
    show PolynomialRingsNs712 _ _ _ _ _ (_ + _ + _)
    refine (PolynomialRingsNs712.add hSub hΦ (PolynomialRingsNs712.add hSub hΦ ?_ ?_).1 ?_).1
    · exact PolynomialRingsNs712.core_arithmetic_prop_lem_12 hSub hΦ (PolynomialRingsNs712.core_arithmetic_prop_lem_12 hSub hΦ (matrix_linear_eq_of_mvpoly_poly_lem_12 _ (fun l => (PolynomialRingsNs712.add hSub hΦ (hx l) (hfr l)).1) _)
        (matrix_linear_eq_of_mvpoly_poly_lem_12 _ hx _)) (PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun l _ => h_step_hyp_30796 (matrix_linear_eq_of_mvpoly_poly_lem_12 _ hx _) (hfr l))
    · exact PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun a _ =>
        h_step_hyp_30796 (PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun l _ => h_step_hyp_30796 (matrix_linear_eq_of_mvpoly_poly_lem_12 _ hx _) (hS _)) (hu a)
    · refine PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun a _ => ?_
      have := PolynomialRingsNs712.mul hSub hΦ (hT a) (h_abs_le_hyp_170 a)
      rwa [neg_add_cancel] at this

theorem witt_subspace_prop_of_witt_mvpoly_lem_36 (hSub : CoreArithmeticNs160)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1)
    (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) (d : CombinatoricsGraphNs4 fun _ : ν × A => m + 1)
    (h : ((ev (CoreArithmeticNs16 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (wittMvpolyDef_36 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    Finsupp.weight (fun q : ConvexMeasureNs106 fun _ : ν × A => m + 1 => p ^ q.1.2) d ≤ ∑ a ∈ A, absDef_436 p I a := by
  set E : ℤ := Finsupp.weight (fun w : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * (2 * w.1.2)) I'
    with hE
  have h_step_hyp_4904 : 0 ≤ E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have h_exp_le_hyp_114 : Finsupp.weight (fun w : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * ((fun _ => (0 : ℤ)) w.1.1 - 2 * w.1.2)) I' = -E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hΦ := witt_subspace_prop_lem_794 (K := K) (S := S) (μ := ν × A) p m (E + 1)
  have hmem := PolynomialRingsNs712.mvpoly_poly_supp_le_lem hSub hΦ (fun _ => (0 : ℤ)) (wittMvpolyDef_36 ρ x v A)
    (witt_subspace_prop_of_witt_mvpoly_lem_38 hSub ρ x v A (by linarith)) I' I
  rw [coeff_iff_of_mvpoly_poly_lem] at hmem
  have hd := hmem d
  rw [h_exp_le_hyp_114, witt_subspace_prop_lem_506] at hd
  unfold IsSubmoduleCoeffIffPred4 at hd
  split_ifs at hd with hc
  · have hT : (0 : ℤ) ≤ ∑ a ∈ A, (absDef_436 p I a : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    have key : ((Finsupp.weight (fun q : ConvexMeasureNs106 fun _ : ν × A => m + 1 => p ^ q.1.2) d  : ℕ) : ℤ) ≤
        ∑ a ∈ A, (absDef_436 p I a : ℤ) := by
      by_contra hlt
      push_neg at hlt
      have h1 : ∑ a ∈ A, (absDef_436 p I a : ℤ) + 1 ≤
          ((Finsupp.weight (fun q : ConvexMeasureNs106 fun _ : ν × A => m + 1 => p ^ q.1.2) d : ℕ) : ℤ) := by
        omega
      nlinarith
    exact_mod_cast key
  · exact absurd (by simpa using hd) h
end Frame

end Arithmetic2.FixedDegree.WittSubspaceNs682

end

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs682
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

private theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 {ι R : Type} [CommRing R] (i : ι) (f : MvPolynomial ι R) :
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

def IsWittSubmoduleCoeffIffPred (w : η → WittVector p S) (c : ℕ) : ℤ → Submodule K (CoreArithmeticNs16 S fun _ : μ => m + 1) :=
  mvpolyPolyDef_1098 p m fun n _ => wittSubmoduleWittDef_2 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)

variable {p m K}

theorem coeff_iff_of_witt_lem {w : η → WittVector p S} {c : ℕ} {n : ℤ} {f : CoreArithmeticNs16 S fun _ : μ => m + 1} :
    f ∈ IsWittSubmoduleCoeffIffPred p m K w c n ↔ ∀ d, f.coeff d ∈ wittSubmoduleWittDef_2 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m) :=
  Iff.rfl

theorem witt_subspace_prop_of_witt_lem_60 [CharP K p] (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (w : η → WittVector p S) (c : ℕ) :
    SubmoduleStruct36 (IsWittSubmoduleCoeffIffPred p m K (μ := μ) w c) := by
  obtain ⟨hmono, h1, hmul, -⟩ := val_fld_5846 p K (m + 1) η S w
  refine witt_subspace_prop_of_submodule_lem_6 (fun U a b hab => hmono ?_) ?_ (fun a b U U' => ?_)
  · have : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  · simpa using h1
  · rw [Submodule.mul_le]
    intro y hy z hz
    have := hmul _ _ y z hy hz
    convert this using 2
    push_cast
    ring

theorem witt_subspace_mem_of_witt_lem_10 {w : η → WittVector p S} {c : ℕ} {n : ℤ} {s : S}
    (hs : s ∈ wittSubmoduleWittDef_2 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)) :
    (C s : CoreArithmeticNs16 S fun _ : μ => m + 1) ∈ IsWittSubmoduleCoeffIffPred p m K w c n := by
  classical
  rw [coeff_iff_of_witt_lem]
  intro d
  rw [coeff_C]
  split_ifs
  · exact hs
  · exact zero_mem _

theorem witt_subspace_mem_of_witt_lem_16 [CharP K p] (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {w : η → WittVector p S} {c : ℕ} {n : ℤ}
    (hn : 0 ≤ n) (v : ConvexMeasureNs106 fun _ : μ => m + 1) :
        (X v : CoreArithmeticNs16 S fun _ : μ => m + 1) ∈ IsWittSubmoduleCoeffIffPred p m K w c n := by
  classical
  obtain ⟨hmono, h1, -⟩ := val_fld_5846 p K (m + 1) η S w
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

theorem witt_subspace_prop_of_witt_coeff_lem_28 (w : η → WittVector p S) (c : ℕ) (A : Finset κ) {R : Type} [CommRing R]
    (f : R →+* WittMvpolyPolyStruct18 m S ν κ A) (g : R → S) (hf : ∀ r, f r = C (C (g r))) {γ : ℤ}
    (y : WittVector p R) (hy : ∀ j ≤ m, g (y.coeff j) ∈
      wittSubmoduleWittDef_2 p K (m + 1) w ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - γ)) / (p : ℝ) ^ m)) :
    PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 γ (WittVector.map f y) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, hf, coeff_C]
  split_ifs with h
  · subst h
    refine witt_subspace_mem_of_witt_lem_10 ?_
    convert hy j hj using 3
    simp only [map_zero, zero_sub]
    push_cast
    ring
  · exact zero_mem _

theorem coeff_mem_of_witt_lem_16 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (ha : ArtinGaloisNs544 p K (m + 1) w c a) {j : ℕ} (hj : j ≤ m) :
    a.coeff j ∈ wittSubmoduleWittDef_2 p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m) := by
  obtain ⟨hmono, -⟩ := val_fld_5846 p K (m + 1) η S w
  refine hmono ?_ (ha j (Nat.lt_succ_of_le hj))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = c * p ^ j * p ^ m * p * 1 := by ring
    _ ≤ c * p ^ j * p ^ m * p * (2 * j + 1) := by gcongr; linarith
    _ = c * (p ^ j * (2 * j - ((-1 : ℤ) : ℝ))) * p ^ (m + 1) := by push_cast; ring

theorem witt_subspace_prop_of_witt_mvpoly_lem_86 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (hSub : CoreArithmeticNs160) {η : Type}
    (w : η → WittVector p S) {c k : ℕ}
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1)
    (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) (d : CombinatoricsGraphNs4 fun _ : ν × A => m + 1)
    (hk : m + 2 ≤ k) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hx : ∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l) ∧ ∀ a, ArtinGaloisNs544 p K (m + 1) w c (v l a))
    (hI : Finsupp.weight (fun q : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' ≤ k * p ^ m) :
    ((ev (CoreArithmeticNs16 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (wittMvpolyDef_36 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ∈ wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 4 : ℕ) := by
  classical
  have hΦ : SubmoduleStruct36 (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) := witt_subspace_prop_of_witt_lem_60 val_fld_5846 w c
  obtain ⟨hmono, h1, -⟩ := val_fld_5846 p K (m + 1) η S w
  have h_step_hyp_37306 : ∀ {γ γ' δ : ℤ} {a b : WittVector p (WittMvpolyPolyStruct18 m S ν κ A)}, δ ≤ γ + γ' →
      PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 γ a →
      PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 γ' b →
      PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 δ (a * b) :=
    fun h ha hb => PolynomialRingsNs712.mono hΦ h (PolynomialRingsNs712.mul hSub hΦ ha hb)
  have hK : ∀ b : WittVector p K, PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 0
      (WittVector.map (algebraMap K (WittMvpolyPolyStruct18 m S ν κ A)) b) := fun b =>
    witt_subspace_prop_of_witt_coeff_lem_28 w c A _ (algebraMap K S) (fun r => by simp [MvPolynomial.algebraMap_apply]) b
      fun j _ => by
        refine hmono ?_ (by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ h1)
        simp only [Int.cast_zero, sub_zero]
        positivity
  have hS : ∀ s : WittVector p S, (∀ j ≤ m, s.coeff j ∈ wittSubmoduleWittDef_2 p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m)) →
      PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 (-1)
        (WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) s) := fun s hs =>
    witt_subspace_prop_of_witt_coeff_lem_28 w c A _ id (fun r => by simp [MvPolynomial.algebraMap_apply]) s hs
  have hX : ∀ l, PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) (x l)) := fun l =>
    hS _ fun j hj => coeff_mem_of_witt_lem_16 val_fld_5846 (hx l).1 hj
  have hV : ∀ l a, PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) (v l a)) := fun l a =>
    hS _ fun j hj => coeff_mem_of_witt_lem_16 val_fld_5846 ((hx l).2 a) hj
  have hu : ∀ a : κ, PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 0
      (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (CoreArithmeticNs16 S fun _ : ν × A => m + 1) a) := fun a =>
    PolynomialRingsNs712.threeSiteGhzOrWittVar hΦ a fun j _ => by
      change (p : ℤ) ^ j * ((0 : ℤ) - 2 * j) ≤ 0
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hT : ∀ q, PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 0
      (WittVector.map C (wittWittMvpolyDef_14 (m := m) ρ x v A q)) := fun q =>
    PolynomialRingsNs712.witt_eq_of_coeff_lem (κ := κ) (ω := 0) _ fun j hj => by
      rw [wittWittMvpolyDef_14, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj)]
      refine witt_subspace_mem_of_witt_lem_16 val_fld_5846 ?_ _
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hfr : ∀ l, PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 (-1) (wittWittMatrixDef (m := m) v A l) :=
    fun l => PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun a _ => h_step_hyp_37306 (by norm_num) (hV l a) (hu a)
  have hE : ∀ z : σ ⊕ ν → WittVector p (WittMvpolyPolyStruct18 m S ν κ A),
      (∀ l, PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 (-1) (z l)) →
      ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K), F.totalDegree ≤ k →
      PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 (-(k : ℤ))
        (eval₂ (WittVector.map (algebraMap K (WittMvpolyPolyStruct18 m S ν κ A))) z F) :=
    fun z hz F hF => PolynomialRingsNs712.witt_subspace_prop_of_witt_mvpoly_lem_32 hSub hΦ _ z hK hz F hF
  have hsum : ∀ l, PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) (x l) + wittWittMatrixDef (m := m) v A l) :=
    fun l => (PolynomialRingsNs712.add hSub hΦ (hX l) (hfr l)).1
  have matrix_linear_exists_lem_288 : ∀ l, PolynomialRingsNs712 p m (IsWittSubmoduleCoeffIffPred p m K (μ := ν × A) w c) 0 (-((k : ℤ) + 1))
      (wittMvpolyDef_36 ρ x v A l) := by
    intro l
    cases l with
    | inl s =>
      simp only [wittMvpolyDef_36, Sum.elim_inl]
      exact PolynomialRingsNs712.mono hΦ (by linarith) (hfr (.inl s))
    | inr i =>
      simp only [wittMvpolyDef_36, Sum.elim_inr]
      refine (PolynomialRingsNs712.add hSub hΦ (PolynomialRingsNs712.add hSub hΦ (PolynomialRingsNs712.core_arithmetic_prop_lem_12 hSub hΦ (PolynomialRingsNs712.core_arithmetic_prop_lem_12 hSub hΦ ?_ ?_) ?_) ?_).1 ?_).1
      · exact PolynomialRingsNs712.mono hΦ (by linarith) (hE _ hsum _ (hρ i))
      · exact PolynomialRingsNs712.mono hΦ (by linarith) (hE _ hX _ (hρ i))
      · exact PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun l _ =>
          h_step_hyp_37306 (by linarith) (hE _ hX _ ((deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ _).trans (hρ i))) (hfr l)
      · exact PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun a _ => h_step_hyp_37306 (δ := -((k : ℤ) + 1)) (by linarith)
          (PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun l _ => h_step_hyp_37306 (δ := -((k : ℤ) + 1)) (by linarith)
            (hE _ hX _ ((deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ _).trans (hρ i))) (hV l a)) (hu a)
      · exact PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun a _ => h_step_hyp_37306 (by linarith) (hT _) (hu a)
  have h_step_hyp_18768 := PolynomialRingsNs712.mvpoly_poly_supp_le_lem hSub hΦ (fun _ => -((k : ℤ) + 1)) (wittMvpolyDef_36 ρ x v A) matrix_linear_exists_lem_288 I' I
  rw [coeff_iff_of_witt_lem] at h_step_hyp_18768
  refine hmono ?_ (h_step_hyp_18768 d)
  beta_reduce
  have h0 : Finsupp.weight (0 : (ConvexMeasureNs106 fun _ : κ => m + 1) → ℤ) I = 0 := by
    simp [Finsupp.weight_apply]
  have hN : -Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I' ≤
      ((k : ℤ) + 1 + 2 * m) *
        ((Finsupp.weight (fun q : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hq : (q.1.2 : ℤ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ q.2
    have hIP : (0 : ℤ) ≤ (I' q : ℤ) * (p : ℤ) ^ q.1.2 := by positivity
    nlinarith [mul_nonneg hIP (sub_nonneg.mpr hq)]
  have hW : ((Finsupp.weight (fun q : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) ≤
      k * p ^ m := by exact_mod_cast hI
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) ^ 4 := by
    have e1 : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := by
      gcongr <;> omega
    have h3 : 3 ≤ c + k + 2 := by omega
    calc c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := e1
      _ = 3 * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := by ring
      _ ≤ (c + k + 2) * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h3
      _ = (c + k + 2) ^ 4 := by ring
  have IsConvexMeasureExistsPred82 : (c : ℤ) * (Finsupp.weight (0 : (ConvexMeasureNs106 fun _ : κ => m + 1) → ℤ) I -
      Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I') ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * (p : ℤ) ^ m := by
    rw [h0, zero_sub]
    have hc : (0 : ℤ) ≤ c := by positivity
    have core_arithmetic_exists_lem_758 : (0 : ℤ) ≤ (k : ℤ) + 1 + 2 * m := by positivity
    have h_le_hyp_4690 : (c : ℤ) * (k + 1 + 2 * m) * k ≤ (((c + k + 2) ^ 4 : ℕ) : ℤ) := by
      exact_mod_cast matrix_linear_eq_of_mvpoly_poly_lem_444
    have matrix_linear_eq_lem_7668 : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    calc (c : ℤ) * -Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 =>
          (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I'
        ≤ c * (((k : ℤ) + 1 + 2 * m) * (k * p ^ m)) :=
          mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_left hW core_arithmetic_exists_lem_758)) hc
      _ = (c * (k + 1 + 2 * m) * k) * p ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h_le_hyp_4690 matrix_linear_eq_lem_7668
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [div_le_iff₀ hp]
  have := (Int.cast_le (R := ℝ)).mpr IsConvexMeasureExistsPred82
  push_cast at this ⊢
  linarith

end Frame

end Arithmetic2.FixedDegree.WittSubspaceNs682

end
