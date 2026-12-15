import Proofs.WittSubspace.FixedDegreeDefsIndexPart2
import Proofs.WittSubspace.WittSubspaceHelpersNsHelpersSumEq2014Part3
import Proofs.WittSubspace.FixedDegreeDefsWittMvpoly2Part2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

namespace WittSubspaceNs1142

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def polynomialRingsDef_672 {ι : Type} (l : ι) (v : ConvexMeasureNs106 fun _ : Fin 1 => m + 1) : ConvexMeasureNs106 fun _ : ι => m + 1 :=
  ⟨(l, v.1.2), v.2⟩

lemma inj_eq_lem_526 {ι : Type} (l : ι) : Function.Injective (polynomialRingsDef_672 (m := m) l) := by
  intro v w h
  have h' := congrArg (fun z => z.1.2) h
  apply Subtype.ext
  exact Prod.ext (Subsingleton.elim _ _) h'

def wittSubspaceDef_24 {ι : Type} (l : ι) (b : CombinatoricsGraphNs4 fun _ : ι => m + 1) : CombinatoricsGraphNs4 fun _ : Fin 1 => m + 1 :=
  Finsupp.comapDomain (polynomialRingsDef_672 l) b (inj_eq_lem_526 l).injOn

def wittSubspaceDef_126 {ι : Type} [DecidableEq ι] (l : ι) (b : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    CombinatoricsGraphNs4 fun _ : ι => m + 1 :=
  b.filter fun v => v.1.1 ≠ l

def wittSubspaceDef_404 {ι : Type} [DecidableEq ι] (l : ι) (v : ConvexMeasureNs106 fun _ : ι => m + 1) : ℕ :=
  if v.1.1 = l then 0 else p ^ v.1.2

def wittSubspaceDef_680 {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : CombinatoricsGraphNs4 fun _ : ι => m + 1)
    (Q : MatrixLinearNs166 K (m + 1) ι) : MatrixLinearNs166 K (m + 1) (Fin 1) :=
  ∑ b ∈ Q.support.filter (fun b => wittSubspaceDef_126 l b = α), monomial (wittSubspaceDef_24 l b) (Q.coeff b)

lemma witt_subspace_eq_lem_1894 {ι : Type} [DecidableEq ι] (l : ι)
    (b : CombinatoricsGraphNs4 fun _ : ι => m + 1) : Finsupp.mapDomain (polynomialRingsDef_672 l) (wittSubspaceDef_24 l b) + wittSubspaceDef_126 l b = b := by
  ext v
  rw [Finsupp.add_apply]
  by_cases core_arithmetic_eq_lem_15176 : v.1.1 = l
  · rw [wittSubspaceDef_126, Finsupp.filter_apply]
    simp only [ne_eq, core_arithmetic_eq_lem_15176, not_true_eq_false, ↓reduceIte, add_zero]
    let w : ConvexMeasureNs106 fun _ : Fin 1 => m + 1 := ⟨((0 : Fin 1), v.1.2), v.2⟩
    have hw : polynomialRingsDef_672 l w = v := Subtype.ext (Prod.ext core_arithmetic_eq_lem_15176.symm rfl)
    rw [← hw, Finsupp.mapDomain_apply_of_injective (inj_eq_lem_526 l), wittSubspaceDef_24,
        Finsupp.comapDomain_apply]
  · rw [wittSubspaceDef_126, Finsupp.filter_apply]
    simp only [ne_eq, core_arithmetic_eq_lem_15176, not_false_eq_true, ↓reduceIte]
    rw [Finsupp.mapDomain_of_notMem_range, zero_add]
    rintro ⟨w, rfl⟩
    exact core_arithmetic_eq_lem_15176 rfl

omit [Fact p.Prime] in
lemma witt_subspace_eq_lem_1726 {ι : Type} [DecidableEq ι] (a b : CombinatoricsGraphNs4 fun _ : ι => m + 1) (i : ι) :
    absDef_436 p (a + b) i = absDef_436 p a i + absDef_436 p b i := by
  unfold absDef_436
  exact map_add _ a b

omit [Fact p.Prime] in
lemma witt_subspace_eq_lem_1146 {ι : Type} [DecidableEq ι] (l : ι)
    (I : CombinatoricsGraphNs4 fun _ : Fin 1 => m + 1) (i : ι) :
    absDef_436 p (Finsupp.mapDomain (polynomialRingsDef_672 l) I) i = if i = l then absDef_436 p I 0 else 0 := by
  unfold absDef_436
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
    split_ifs <;> simp
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
    · by_cases h : i = l
      · subst h
        simp [polynomialRingsDef_672, Subsingleton.elim v.1.1 0]
      · simp [polynomialRingsDef_672, h, Ne.symm h]
    · simp
    · simp

omit [Fact p.Prime] in
lemma witt_subspace_eq_zero_lem_138 {ι : Type} [DecidableEq ι] (l : ι) (b : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    absDef_436 p (wittSubspaceDef_126 l b) l = 0 := by
  unfold absDef_436
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => ?_
  rw [wittSubspaceDef_126, Finsupp.support_filter, Finset.mem_filter] at core_arithmetic_eq_lem_15176
  simp [core_arithmetic_eq_lem_15176.2]

omit [Fact p.Prime] in
lemma witt_subspace_eq_lem_292 {ι : Type} [DecidableEq ι] (l : ι) (b : CombinatoricsGraphNs4 fun _ : ι => m + 1)
    {i : ι} (hi : i ≠ l) : absDef_436 p (wittSubspaceDef_126 l b) i = absDef_436 p b i := by
  have h := congrArg (fun a => absDef_436 p a i) (witt_subspace_eq_lem_1894 l b)
  simp only [witt_subspace_eq_lem_1726, witt_subspace_eq_lem_1146, hi, ↓reduceIte, zero_add] at h
  exact h

lemma witt_subspace_eq_zero_of_supp_lem_10 {σ : Type} (w : σ → ℕ) (f : σ →₀ ℕ)
    (h : ∀ v ∈ f.support, w v = 0) : Finsupp.weight w f = 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => by rw [h v core_arithmetic_eq_lem_15176, smul_zero]

omit [Fact p.Prime] in
lemma witt_subspace_eq_zero_of_supp_lem_14 {ι : Type} [DecidableEq ι] (a : CombinatoricsGraphNs4 fun _ : ι => m + 1) (i : ι)
    (h : ∀ v ∈ a.support, v.1.1 ≠ i) : absDef_436 p a i = 0 := by
  unfold absDef_436
  exact witt_subspace_eq_zero_of_supp_lem_10 _ _ fun v core_arithmetic_eq_lem_15176 => if_neg (h v core_arithmetic_eq_lem_15176)

lemma witt_subspace_eq_zero_lem_84 {ι : Type} [DecidableEq ι] (a : CombinatoricsGraphNs4 fun _ : ι => m + 1)
    (h : ∀ i, absDef_436 p a i = 0) : a = 0 := by
  ext v
  have h1 := WittSubspaceHelpersNs.core_arithmetic_le_lem_5336 (p := p) a v
  rw [h] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'

lemma witt_subspace_eq_of_supp_lem_12 {K ι : Type} [Field K] [DecidableEq ι]
    {q r a : CombinatoricsGraphNs4 fun _ : ι => m + 1} {c : K} (ha : a ∈ (D p K q (monomial r c)).support) :
    absDef_436 p r = absDef_436 p a + absDef_436 p q := by
  obtain ⟨b, hb, h⟩ := supp_exists_lem_6 ha
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)] at h
  exact h

lemma witt_subspace_eq_zero_lem_30 {K ι : Type} [Field K] [DecidableEq ι]
    {q r : CombinatoricsGraphNs4 fun _ : ι => m + 1} {c : K} (hD : D p K q (monomial r c) ≠ 0) {i : ι}
    (hr : absDef_436 p r i = 0) (v : ConvexMeasureNs106 fun _ : ι => m + 1) (core_arithmetic_eq_lem_15176 : v.1.1 = i) : q v = 0 := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  have h := congrFun (witt_subspace_eq_of_supp_lem_12 ha) i
  simp only [Pi.add_apply] at h
  have hq : absDef_436 p q v.1.1 = 0 := by rw [core_arithmetic_eq_lem_15176]; omega
  have h1 := WittSubspaceHelpersNs.core_arithmetic_le_lem_5336 (p := p) q v
  rw [hq] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'

lemma witt_subspace_eq_zero_lem_190 {ι : Type} [DecidableEq ι] (l : ι)
    (r : CombinatoricsGraphNs4 fun _ : Fin 1 => m + 1) {i : ι} (hi : i ≠ l) :
    absDef_436 p (Finsupp.mapDomain (polynomialRingsDef_672 l) r) i = 0 := by
  refine witt_subspace_eq_zero_of_supp_lem_14 _ _ fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support core_arithmetic_eq_lem_15176)
  exact fun h => hi (h ▸ rfl)

lemma witt_subspace_eq_zero_lem_216 {ι : Type} [DecidableEq ι] (l : ι) (b : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    absDef_436 p (wittSubspaceDef_126 l b) l = 0 := by
  refine witt_subspace_eq_zero_of_supp_lem_14 _ _ fun v core_arithmetic_eq_lem_15176 => ?_
  unfold wittSubspaceDef_126 at core_arithmetic_eq_lem_15176
  rw [Finsupp.support_filter, Finset.mem_filter] at core_arithmetic_eq_lem_15176
  exact core_arithmetic_eq_lem_15176.2

lemma witt_subspace_eq_lem_3538 {ι : Type} [DecidableEq ι] (l : ι) (b : CombinatoricsGraphNs4 fun _ : ι => m + 1) {i : ι}
    (hi : i ≠ l) : absDef_436 p (wittSubspaceDef_126 l b) i = absDef_436 p b i := by
  have e := Finsupp.filter_add_filter_not b fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => v.1.1 ≠ l
  have h0 : absDef_436 p (b.filter fun v => ¬ v.1.1 ≠ l) i = 0 := by
    refine witt_subspace_eq_zero_of_supp_lem_14 _ _ fun v core_arithmetic_eq_lem_15176 => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at core_arithmetic_eq_lem_15176
    intro h
    exact core_arithmetic_eq_lem_15176.2 (h ▸ hi)
  conv_rhs => rw [← e]
  unfold absDef_436 at h0 ⊢
  rw [map_add, h0, add_zero]
  rfl

omit [Fact p.Prime] in
lemma witt_subspace_prop_lem_936 {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (f : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    Finsupp.weight (wittSubspaceDef_404 (p := p) l) f = ∑ i ∈ Finset.univ.erase l, absDef_436 p f i := by
  rw [WittSubspaceHelpersNs.sum_eq_lem_90]
  refine congrArg (fun w => Finsupp.weight w f) (funext fun v => ?_)
  by_cases h : v.1.1 = l <;> simp [wittSubspaceDef_404, h]

lemma witt_subspace_prop_lem_542 {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (l : ι)
    (α b : CombinatoricsGraphNs4 fun _ : ι => m + 1)
    (hα : Finsupp.weight (wittSubspaceDef_404 (p := p) l) b ≤ Finsupp.weight (wittSubspaceDef_404 (p := p) l) α)
    (h_step_hyp_15086 : ∀ v : ConvexMeasureNs106 (fun _ : ι => m + 1), v.1.1 = l → α v = 0) :
    D p K α (monomial (wittSubspaceDef_126 l b) (1 : K)) = C (if wittSubspaceDef_126 l b = α then 1 else 0) := by
  have h_step_hyp_60966 : absDef_436 p α l = 0 := witt_subspace_eq_zero_of_supp_lem_14 _ _ fun v core_arithmetic_eq_lem_15176 h => (Finsupp.mem_support_iff.mp core_arithmetic_eq_lem_15176) (h_step_hyp_15086 v h)
  have witt_subspace_eq_zero_lem_174 : ∀ a ∈ (D p K α (monomial (wittSubspaceDef_126 l b) (1 : K))).support, a = 0 := by
    intro a ha
    have h := witt_subspace_eq_of_supp_lem_12 ha
    have hl : absDef_436 p a l = 0 := by
      have := congrFun h l
      simp only [Pi.add_apply, witt_subspace_eq_zero_lem_216] at this
      omega
    have hsum : ∑ i ∈ Finset.univ.erase l, absDef_436 p (wittSubspaceDef_126 l b) i =
        ∑ i ∈ Finset.univ.erase l, absDef_436 p a i + ∑ i ∈ Finset.univ.erase l, absDef_436 p α i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => congrFun h i
    have hb : ∑ i ∈ Finset.univ.erase l, absDef_436 p (wittSubspaceDef_126 l b) i = ∑ i ∈ Finset.univ.erase l, absDef_436 p b i :=
      Finset.sum_congr rfl fun i hi => witt_subspace_eq_lem_3538 l b (Finset.ne_of_mem_erase hi)
    rw [witt_subspace_prop_lem_936, witt_subspace_prop_lem_936] at hα
    have h0 : ∑ i ∈ Finset.univ.erase l, absDef_436 p a i = 0 := by omega
    refine witt_subspace_eq_zero_lem_84 (p := p) a fun i => ?_
    by_cases hi : i = l
    · rw [hi]; exact hl
    · exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  ext n
  rw [coeff_C]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, ← constantCoeff_eq, coeff_eq_lem_818, coeff_monomial]
  · rw [if_neg (Ne.symm hn)]
    by_contra coeff_ne_zero_of_val_lem
    exact hn (witt_subspace_eq_zero_lem_174 n (mem_support_iff.mpr coeff_ne_zero_of_val_lem))

lemma witt_subspace_eq_lem_3056 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : ArtinGaloisNs1088 p ι S) (g : MatrixLinearNs166 K (m + 1) (Fin 1)) :
    shift p m x (rename (polynomialRingsDef_672 l) g) = rename (polynomialRingsDef_672 l) (shift p m (fun _ => x l) g) := by
  unfold shift ev
  rw [aeval_rename]
  have h := MvPolynomial.comp_aeval (R := K)
    (fun v : ConvexMeasureNs106 (fun _ : Fin 1 => m + 1) =>
      (((ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S fun _ : Fin 1 => m + 1) (fun _ : Fin 1 => x l) +
        threeSiteGhzOrWittVar p (fun _ : Fin 1 => m + 1) S : ArtinGaloisNs1088 p (Fin 1) (CoreArithmeticNs16 S fun _ : Fin 1 => m + 1)) v.1.1).coeff
          v.1.2))
    ((rename (polynomialRingsDef_672 (m := m) l) : CoreArithmeticNs16 S (fun _ : Fin 1 => m + 1) →ₐ[S] CoreArithmeticNs16 S fun _ : ι =>
        m + 1).restrictScalars K)
  have h2 := congrArg (fun φ => φ g) h
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h2
  rw [h2]
  refine congrArg (fun f => aeval f g) (funext fun v => ?_)
  change (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : ι => m + 1) (x l) +
      threeSiteGhzOrWittVar p (fun _ : ι => m + 1) S l).coeff v.1.2 =
    rename (polynomialRingsDef_672 l) ((WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : Fin 1 => m + 1) (x l) +
      threeSiteGhzOrWittVar p (fun _ : Fin 1 => m + 1) S v.1.1).coeff v.1.2)
  have hw := WittVector.map_coeff (p := p)
    ((rename (polynomialRingsDef_672 (m := m) l) : CoreArithmeticNs16 S (fun _ : Fin 1 => m + 1) →ₐ[S] CoreArithmeticNs16 S fun _ : ι => m + 1) :
      CoreArithmeticNs16 S (fun _ : Fin 1 => m + 1) →+* CoreArithmeticNs16 S fun _ : ι => m + 1)
    (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : Fin 1 => m + 1) (x l) +
      threeSiteGhzOrWittVar p (fun _ : Fin 1 => m + 1) S v.1.1) v.1.2
  simp only [RingHom.coe_coe] at hw
  rw [← hw, map_add]
  congr 2
  · refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  · refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk]
    split_ifs with hn
    · simp only [RingHom.coe_coe]
      erw [rename_X]
      rfl
    · simp

lemma witt_subspace_eq_lem_1708 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : ArtinGaloisNs1088 p ι S) (g : MatrixLinearNs166 K (m + 1) (Fin 1)) (I : CombinatoricsGraphNs4 fun _ : Fin 1 => m + 1) :
    ev K _ x (D p K (Finsupp.mapDomain (polynomialRingsDef_672 l) I) (rename (polynomialRingsDef_672 l) g)) =
      ev K _ (fun _ => x l) (D p K I g) := by
  rw [← WittSubspaceHelpersNs.matrix_linear_eq_lem_4510, ← WittSubspaceHelpersNs.matrix_linear_eq_lem_4510, witt_subspace_eq_lem_3056,
    coeff_rename_mapDomain _ (inj_eq_lem_526 l)]

lemma witt_subspace_prop_lem_610 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : ArtinGaloisNs1088 p ι S) (α b : CombinatoricsGraphNs4 fun _ : ι => m + 1)
    (hα : Finsupp.weight (wittSubspaceDef_404 (p := p) l) b ≤ Finsupp.weight (wittSubspaceDef_404 (p := p) l) α)
    (h_step_hyp_15086 : ∀ v : ConvexMeasureNs106 (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : CombinatoricsGraphNs4 fun _ : Fin 1 => m + 1) (c : K) :
    ev K _ x (D p K (Finsupp.mapDomain (polynomialRingsDef_672 l) I + α) (monomial b c)) =
      if wittSubspaceDef_126 l b = α then ev K _ (fun _ => x l) (D p K I (monomial (wittSubspaceDef_24 l b) c)) else 0 := by
  have hb : monomial b c =
      monomial (Finsupp.mapDomain (polynomialRingsDef_672 l) (wittSubspaceDef_24 l b)) c * monomial (wittSubspaceDef_126 l b) (1 : K) := by
    rw [monomial_mul_monomial, mul_one, witt_subspace_eq_lem_1894]
  have hq : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (polynomialRingsDef_672 l) I + α),
      q ≠ (Finsupp.mapDomain (polynomialRingsDef_672 l) I, α) →
        D p K q.1 (monomial (Finsupp.mapDomain (polynomialRingsDef_672 l) (wittSubspaceDef_24 l b)) c) *
          D p K q.2 (monomial (wittSubspaceDef_126 l b) (1 : K)) = 0 := by
    intro q hq coeff_ne_zero_of_val_lem
    by_contra h0
    have h1 := left_ne_zero_of_mul h0
    have h2 := right_ne_zero_of_mul h0
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    apply coeff_ne_zero_of_val_lem
    refine Prod.ext (Finsupp.ext fun v => ?_) (Finsupp.ext fun v => ?_) <;>
    · have e := DFunLike.congr_fun hsum v
      simp only [Finsupp.coe_add, Pi.add_apply] at e
      by_cases core_arithmetic_eq_lem_15176 : v.1.1 = l
      · have h3 := witt_subspace_eq_zero_lem_30 h2 (witt_subspace_eq_zero_lem_216 l b) v core_arithmetic_eq_lem_15176
        have h4 := h_step_hyp_15086 v core_arithmetic_eq_lem_15176
        simp only
        omega
      · have h3 := witt_subspace_eq_zero_lem_30 h1 (witt_subspace_eq_zero_lem_190 l (wittSubspaceDef_24 l b) (Ne.symm
          (Ne.symm core_arithmetic_eq_lem_15176))) v rfl
        have h4 : Finsupp.mapDomain (polynomialRingsDef_672 l) I v = 0 := by
          refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨w, hw⟩ => core_arithmetic_eq_lem_15176 ?_
          rw [← hw]; rfl
        simp only
        omega
  have hmem : (Finsupp.mapDomain (polynomialRingsDef_672 l) I, α) ∈
      Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (polynomialRingsDef_672 l) I + α) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hr : monomial (Finsupp.mapDomain (polynomialRingsDef_672 l) (wittSubspaceDef_24 l b)) c =
      rename (polynomialRingsDef_672 l) (monomial (wittSubspaceDef_24 l b) c) := (rename_monomial _ _ _).symm
  rw [hb, sum_mem_lem_210, Finset.sum_eq_single (Finsupp.mapDomain (polynomialRingsDef_672 l) I, α) hq
      (fun h => absurd hmem h)]
  rw [witt_subspace_prop_lem_542 l α b hα h_step_hyp_15086, map_mul, hr, witt_subspace_eq_lem_1708]
  split_ifs <;> simp only [C_1, C_0, map_one, map_zero, mul_one, mul_zero]

lemma witt_subspace_prop_of_supp_lem {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : ArtinGaloisNs1088 p ι S) (Q : MatrixLinearNs166 K (m + 1) ι) (α : CombinatoricsGraphNs4 fun _ : ι => m + 1)
    (hα : ∀ b ∈ Q.support, Finsupp.weight (wittSubspaceDef_404 (p := p) l) b ≤
      Finsupp.weight (wittSubspaceDef_404 (p := p) l) α)
          (h_step_hyp_15086 : ∀ v : ConvexMeasureNs106 (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : CombinatoricsGraphNs4 fun _ : Fin 1 => m + 1) :
    ev K _ (fun _ => x l) (D p K I (wittSubspaceDef_680 l α Q)) =
      ev K _ x (D p K (Finsupp.mapDomain (polynomialRingsDef_672 l) I + α) Q) := by
  conv_rhs => rw [Q.as_sum]
  rw [wittSubspaceDef_680, map_sum, map_sum, map_sum, map_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b hb => (witt_subspace_prop_lem_610 l x α b (hα b hb) h_step_hyp_15086 I _).symm

lemma witt_subspace_ne_zero_of_supp_lem_2 {K ι : Type} [Field K] [DecidableEq ι] (l : ι)
    (Q : MatrixLinearNs166 K (m + 1) ι) {b : CombinatoricsGraphNs4 fun _ : ι => m + 1} (hb : b ∈ Q.support) :
    wittSubspaceDef_680 l (wittSubspaceDef_126 l b) Q ≠ 0 := by
  intro h
  have hc := congrArg (fun P : MatrixLinearNs166 K (m + 1) (Fin 1) => P.coeff (wittSubspaceDef_24 l b)) h
  simp only [wittSubspaceDef_680, coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
  rw [Finset.sum_eq_single b] at hc
  · simp only [coeff_monomial, ↓reduceIte] at hc
    exact (mem_support_iff.mp hb) hc
  · intro b' hb' coeff_ne_zero_of_val_lem
    rw [coeff_monomial, ite_eq_right_iff]
    intro hr
    refine absurd ?_ coeff_ne_zero_of_val_lem
    rw [Finset.mem_filter] at hb'
    rw [← witt_subspace_eq_lem_1894 l b', ← witt_subspace_eq_lem_1894 l b, hr, hb'.2]
  · intro core_arithmetic_prop_lem_3428
    exact absurd (Finset.mem_filter.mpr ⟨hb, rfl⟩ :
      b ∈ Q.support.filter (fun b' => wittSubspaceDef_126 l b' = wittSubspaceDef_126 l b)) core_arithmetic_prop_lem_3428

omit [Fact p.Prime] in
lemma supp_le_lem_46 {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : CombinatoricsGraphNs4 fun _ : ι => m + 1)
    (Q : MatrixLinearNs166 K (m + 1) ι) {d : ℕ} (hd : ∀ a ∈ Q.support, ∀ i, absDef_436 p a i ≤ d * p ^ m) :
    ∀ a ∈ (wittSubspaceDef_680 l α Q).support, absDef_436 p a 0 ≤ d * p ^ m := by
  classical
  intro a ha
  rw [wittSubspaceDef_680] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  have hab' := support_monomial_subset hab
  rw [Finset.mem_singleton] at hab'
  subst hab'
  have h_eq_hyp_9456 := (Finset.mem_filter.mp hb).1
  have h := congrArg (fun a => absDef_436 p a l) (witt_subspace_eq_lem_1894 l b)
  simp only [witt_subspace_eq_lem_1726, witt_subspace_eq_lem_1146, ↓reduceIte] at h
  have := hd b h_eq_hyp_9456 l
  omega

lemma witt_subspace_le_lem_290 {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (I : CombinatoricsGraphNs4 fun _ : Fin 1 => m + 1) (b : CombinatoricsGraphNs4 fun _ : ι => m + 1) {d : ℕ}
    (hb : ∀ i, absDef_436 p b i ≤ d * p ^ m) :
    deg_ne_lem p (1 : ι → ℝ) (Finsupp.mapDomain (polynomialRingsDef_672 l) I + wittSubspaceDef_126 l b) ≤
      deg_ne_lem p (1 : Fin 1 → ℝ) I + ((card ι - 1) * d : ℕ) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  rw [Arithmetic2.V.WittSubspaceNs66.WittSubspaceHelpersNs.sum_eq_lem_1924, Arithmetic2.V.WittSubspaceNs66.WittSubspaceHelpersNs.sum_eq_lem_1924, Fin.sum_univ_one]
  have hl : l ∈ Finset.univ := Finset.mem_univ l
  have hsum : ∑ i, absDef_436 p (Finsupp.mapDomain (polynomialRingsDef_672 l) I + wittSubspaceDef_126 l b) i =
      absDef_436 p I 0 + ∑ i ∈ Finset.univ.erase l, absDef_436 p b i := by
    rw [← Finset.add_sum_erase _ _ hl, witt_subspace_eq_lem_1726, witt_subspace_eq_lem_1146, witt_subspace_eq_zero_lem_138]
    simp only [↓reduceIte, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.ne_of_mem_erase hi
    rw [witt_subspace_eq_lem_1726, witt_subspace_eq_lem_1146, witt_subspace_eq_lem_292 l b hi']
    simp only [hi', ↓reduceIte, zero_add]
  have hle : ∑ i ∈ Finset.univ.erase l, absDef_436 p b i ≤ (card ι - 1) * d * p ^ m := by
    calc ∑ i ∈ Finset.univ.erase l, absDef_436 p b i ≤ ∑ _i ∈ Finset.univ.erase l, d * p ^ m :=
          Finset.sum_le_sum fun i _ => hb i
      _ = (card ι - 1) * d * p ^ m := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hl, Finset.card_univ, smul_eq_mul,
            mul_assoc]
  rw [hsum, Nat.cast_add, add_div]
  have h2 : ((∑ i ∈ Finset.univ.erase l, absDef_436 p b i : ℕ) : ℝ) / (p : ℝ) ^ m ≤
      (((card ι - 1) * d : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hle
  linarith

end WittSubspaceNs1142

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

namespace PolynomialRingsNs1490

theorem supp_sum_mem_lem_42 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : CombinatoricsGraphNs4 dep) :
    ∑ l, absDef_436 p b l = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem convex_measure_eq_lem_3452 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : CombinatoricsGraphNs4 fun _ : ι => m + 1) : deg_ne_lem p 1 b = ((∑ l, absDef_436 p b l : ℕ) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [supp_sum_mem_lem_42]
  simp only [deg_ne_lem, val_iff_lem_160, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end PolynomialRingsNs1490

theorem polynomial_rings_lt_lem_6 : PolynomialRingsNs1490 := by
  intro p _ m K ι _ _ _ P d h
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff]
  intro b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  show deg_ne_lem p 1 b ≤ d
  rw [PolynomialRingsNs1490.convex_measure_eq_lem_3452, div_le_iff₀ hp]
  exact_mod_cast h b hb

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

namespace CoreArithmeticNs1162

private theorem sum_eq_lem_90 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (b : CombinatoricsGraphNs4 dep) :
    ∑ l, absDef_436 p b l = Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) b := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

end CoreArithmeticNs1162

open CoreArithmeticNs1162 in
theorem core_arithmetic_ne_zero_lem_688 : CoreArithmeticNs1162 := by
  intro p hp m ι _ _ I
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [sum_eq_lem_90]
  simp only [deg_ne_lem, val_iff_lem_160, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
      one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66

theorem core_arithmetic_eq_lem_458 : IsPrimeLePred114 := by
  intro p _ m K ι _ _ Q D k k' e ε N hk hQ
  obtain ⟨R, hR, sumDef_264⟩ := hQ
  refine ⟨R, supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hR a ha).trans (by exact_mod_cast hk), sumDef_264⟩

end Arithmetic2.FixedDegree

end
