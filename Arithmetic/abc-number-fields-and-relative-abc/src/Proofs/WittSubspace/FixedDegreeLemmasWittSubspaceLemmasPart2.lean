import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodulePart2
import Proofs.CoreArithmetic.EffectiveFormTensorLiouvilleLe

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

namespace WittSubspaceLemmasNs2

private def WittSubspaceLemmasNs (p m : ℕ) {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (Φ : ℤ → Submodule K S)
    (ω : (ConvexMeasureNs106 fun _ : κ => m + 1) → ℤ) (γ : ℤ) (a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

section IsMvpolyPolyIdealExistsPred180
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (ConvexMeasureNs106 fun _ : κ => m + 1) → ℤ}

omit [Fact p.Prime] in
private theorem WittSubspaceLemmasNs.norm_sum_le_lem (hΦ : Monotone Φ) {γ γ' : ℤ}
    {a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)}
    (h : WittSubspaceLemmasNs p m Φ ω γ a) (hγ : γ' ≤ γ) : WittSubspaceLemmasNs p m Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (h j hj I)

private theorem WittSubspaceLemmasNs.mvpoly_poly_eq_lem_20 (γ : ℤ) :
    WittSubspaceLemmasNs p m Φ ω γ (0 : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) :=
  fun j _ I => by simp

private theorem WittSubspaceLemmasNs.mvpoly_poly_eq_lem (h1 : (1 : S) ∈ Φ 0) :
    WittSubspaceLemmasNs p m Φ ω 0 (1 : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero, MvPolynomial.coeff_one]
    split_ifs with h
    · subst h
      simpa using h1
    · exact zero_mem _
  · rw [WittVector.one_coeff_eq_of_pos p _ j hj]
    simp

private theorem WittSubspaceLemmasNs.pow (h1 : (1 : S) ∈ Φ 0)
    (hmul : ∀ γ γ' a b, WittSubspaceLemmasNs p m Φ ω γ a → WittSubspaceLemmasNs p m Φ ω γ' b →
        WittSubspaceLemmasNs p m Φ ω (γ + γ') (a * b))
    {γ : ℤ} {a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)} (ha : WittSubspaceLemmasNs p m Φ ω γ a) (n : ℕ) :
    WittSubspaceLemmasNs p m Φ ω (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using WittSubspaceLemmasNs.mvpoly_poly_eq_lem h1
  | succ n ih =>
    rw [pow_succ]
    convert hmul _ _ _ _ ih ha using 1
    push_cast
    ring

private theorem WittSubspaceLemmasNs.sum_prod_mem_of_mvpoly_poly_lem (h1 : (1 : S) ∈ Φ 0)
    (hmul : ∀ γ γ' a b, WittSubspaceLemmasNs p m Φ ω γ a → WittSubspaceLemmasNs p m Φ ω γ' b →
        WittSubspaceLemmasNs p m Φ ω (γ + γ') (a * b))
    {ι : Type} (s : Finset ι) (γ : ι → ℤ) (f : ι → WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, WittSubspaceLemmasNs p m Φ ω (γ i) (f i)) :
        WittSubspaceLemmasNs p m Φ ω (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WittSubspaceLemmasNs.mvpoly_poly_eq_lem h1
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact hmul _ _ _ _ (h i (Finset.mem_insert_self _ _))
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem WittSubspaceLemmasNs.core_arithmetic_prop_lem_8
    (matrix_linear_le_lem_250 : ∀ γ a b, WittSubspaceLemmasNs p m Φ ω γ a → WittSubspaceLemmasNs p m Φ ω γ b →
      WittSubspaceLemmasNs p m Φ ω γ (a + b) ∧ WittSubspaceLemmasNs p m Φ ω γ (-a))
    {ι : Type} (s : Finset ι) (γ : ℤ) (f : ι → WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, WittSubspaceLemmasNs p m Φ ω γ (f i)) : WittSubspaceLemmasNs p m Φ ω γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WittSubspaceLemmasNs.mvpoly_poly_eq_lem_20 γ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (matrix_linear_le_lem_250 _ _ _ (h i (Finset.mem_insert_self _ _))
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).1

private theorem WittSubspaceLemmasNs.eval₂ (hΦ : Monotone Φ) (h1 : (1 : S) ∈ Φ 0)
    (matrix_linear_le_lem_250 : ∀ γ a b, WittSubspaceLemmasNs p m Φ ω γ a → WittSubspaceLemmasNs p m Φ ω γ b →
      WittSubspaceLemmasNs p m Φ ω γ (a + b) ∧ WittSubspaceLemmasNs p m Φ ω γ (-a))
    (hmul : ∀ γ γ' a b, WittSubspaceLemmasNs p m Φ ω γ a → WittSubspaceLemmasNs p m Φ ω γ' b →
        WittSubspaceLemmasNs p m Φ ω (γ + γ') (a * b))
    {γ h_step_hyp_14652 : ℤ} (q : MvPolynomial κ (WittVector p S))
    (hε : ∀ l, WittSubspaceLemmasNs p m Φ ω h_step_hyp_14652 (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S l))
    (hq : ∀ a ∈ q.support, WittSubspaceLemmasNs p m Φ ω (γ - a.degree * h_step_hyp_14652)
      (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1) (q.coeff a))) :
    WittSubspaceLemmasNs p m Φ ω γ (eval₂Hom (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1))
      (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S) q) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine WittSubspaceLemmasNs.core_arithmetic_prop_lem_8 matrix_linear_le_lem_250 _ _ _ fun a ha => ?_
  have hp := WittSubspaceLemmasNs.sum_prod_mem_of_mvpoly_poly_lem h1 hmul a.support (fun i => (a i : ℤ) * h_step_hyp_14652) _ fun i _ =>
    WittSubspaceLemmasNs.pow h1 hmul (hε i) (a i)
  refine (hmul _ _ _ _ (hq a ha) hp).norm_sum_le_lem hΦ (le_of_eq ?_)
  rw [← Finset.sum_mul]
  have : (a.degree : ℤ) = ∑ i ∈ a.support, (a i : ℤ) := by
    rw [show (a.degree : ℤ) = ((∑ i ∈ a.support, a i : ℕ) : ℤ) from rfl]
    push_cast
    rfl
  rw [this]
  ring

end IsMvpolyPolyIdealExistsPred180

section Lemmas
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem witt_coeff_le_lem_6 {S κ : Type} [CommRing S] (l : κ) {j : ℕ} (hj : j < m + 1) :
    (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S l).coeff j = X (⟨(l, j), hj⟩ : ConvexMeasureNs106 fun _ : κ => m + 1) := by
  have h' : j ≤ m := by omega
  simp [threeSiteGhzOrWittVar, h']
  rfl

private theorem supp_sum_mem_lem_52 {V : Type} (f : V → ℕ) (I : V →₀ ℕ) :
    ((Finsupp.weight f I : ℕ) : ℤ) = Finsupp.weight (fun v => (f v : ℤ)) I := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem witt_subspace_le_lem_256 {V : Type} {f f' : V → ℕ} (h : ∀ v, f v ≤ f' v) (I : V →₀ ℕ) :
    Finsupp.weight f I ≤ Finsupp.weight f' I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

private theorem witt_subspace_eq_lem_1276 {V : Type} (c : ℕ) (f : V → ℕ) (I : V →₀ ℕ) :
    Finsupp.weight (fun v => c * f v) I = c * Finsupp.weight f I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

private theorem witt_subspace_eq_lem {V : Type} (f : V → ℤ) (v : V) :
    Finsupp.weight f (Finsupp.single v 1) = f v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_3278 {ι : Type} {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I =
      (index p m Γ I : ℤ) := by
  rw [index, supp_sum_mem_lem_52]
  congr 2
  funext v
  have core_arithmetic_eq_lem_15176 := v.2
  simp only at core_arithmetic_eq_lem_15176
  push_cast [Nat.cast_sub (show 2 * v.1.2 ≤ Γ by omega)]
  ring

omit [Fact p.Prime] in
private theorem witt_subspace_le_lem_82 {ι : Type} {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (I : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    2 * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  rw [← witt_subspace_eq_lem_1276, index]
  refine witt_subspace_le_lem_256 (fun v => ?_) I
  have core_arithmetic_eq_lem_15176 := v.2
  simp only at core_arithmetic_eq_lem_15176
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

omit [Fact p.Prime] in
private theorem witt_subspace_le_lem_1110 {ι : Type} (I : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) I ≤
      m * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) I := by
  rw [← witt_subspace_eq_lem_1276]
  refine witt_subspace_le_lem_256 (fun v => ?_) I
  have core_arithmetic_eq_lem_15176 := v.2
  simp only at core_arithmetic_eq_lem_15176
  exact Nat.mul_le_mul_right _ (by omega)

private theorem witt_eq_of_mvpoly_lem_22 {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) :
    wittMvpolyDef_30 p m x g Q = ev S (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S) (g l)) (shift p m x Q) := by
  have key := witt_eq_lem_238 (K := K) ((ev S (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S) (g l))).restrictScalars K) (ArtinGaloisNs1088.map C x + threeSiteGhzOrWittVar p _ S) Q
  rw [AlgHom.restrictScalars_apply] at key
  rw [shift, key, wittMvpolyDef_30]
  refine congrArg (fun f => f Q) (combinatorics_graph_eq_of_supp_zmod_lem_2 (p := p) (dep := fun _ : σ ⊕ ν => m + 1) (K := K)
      (S := CoreArithmeticNs16 S fun _ : σ ⊕ ν => m + 1) fun l => ?_)
  simp only [Pi.add_apply, ArtinGaloisNs1088.map, map_add]
  congr 1
  · congr 1
    ext n
    simp [WittVector.map_coeff, ev]
  · refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, witt_coeff_le_lem_6 l i.2]
    exact (ideal_eq_lem_354 (K := S) (dep := fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S) (g l)) ⟨(l, i), i.2⟩).symm

private theorem supp_coeff_mem_of_mvpoly_poly_lem_38 {V W R : Type} [CommRing R] (f : V → MvPolynomial W R)
    (P : MvPolynomial V R)
    (I : W →₀ ℕ) :
    (aeval f P).coeff I = ∑ I' ∈ P.support,
        P.coeff I' * (aeval f (monomial I' (1 : R))).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [show monomial I' (P.coeff I') = P.coeff I' • monomial I'
      (1 : R) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, coeff_smul, smul_eq_mul]

end Lemmas

section Core
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

private theorem witt_subspace_eq_lem_3252 {V R : Type} [CommSemiring R] (c : R) (f : V → R) (I : V →₀ ℕ) :
    Finsupp.weight (fun v => c * f v) I = c * Finsupp.weight f I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] [CharP K p] in
private theorem coeff_mem_of_mvpoly_poly_lem_84 (η : ArtinGaloisNs1088 p (σ ⊕ ν) (CoreArithmeticNs16 S fun _ : σ ⊕ ν => m + 1))
    (P : CoreArithmeticNs16 S fun _ : σ ⊕ ν => m + 1)
    (I : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1) :
    (ev S (fun _ : σ ⊕ ν => m + 1) η P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev K (fun _ : σ ⊕ ν => m + 1) η (monomial I' 1)).coeff I := by
  rw [ev, supp_coeff_mem_of_mvpoly_poly_lem_38]
  refine Finset.sum_congr rfl fun I' _ => ?_
  congr 2
  simp only [ev, aeval_monomial, map_one, one_mul]

private theorem witt_coeff_eq_zero_of_mvpoly_lem (hSub : CoreArithmeticNs160) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (hg : ∀ l, (g l).coeff 0 = 0)
    (I I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1) (h : index p m Γ I < index p m Γ I') :
    (ev K (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S) (g l)) (monomial I' 1)).coeff I = 0 := by
  classical
  let Φ : ℤ → Submodule K S := fun n => if n < 0 then ⊥ else ⊤
  have hΦ : Monotone Φ := by
    intro a b hab
    by_cases ha : a < 0
    · simp [Φ, ha]
    · simp [Φ, ha, show ¬ b < 0 by omega]
  have h1 : (1 : S) ∈ Φ 0 := by simp [Φ]
  have h_le_hyp_11106 : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ, ha]
    by_cases hb : b < 0
    · simp [Φ, hb]
    · simp [Φ, ha, hb, show ¬ a + b < 0 by omega]
  have hpos : ∀ {n : ℤ} (y : S), 0 ≤ n → y ∈ Φ n := fun y hn => by simp [Φ, not_lt.2 hn]
  let ω : (ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1) → ℤ := fun v => ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)
  have key := hSub p m K S (σ ⊕ ν) Φ ω hΦ h1 h_le_hyp_11106
  dsimp only at key
  obtain ⟨matrix_linear_le_lem_250, hmul, hsub⟩ := key
  have h_diff_on_diff_eventually_hyp : ∀ l, WittSubspaceLemmasNs p m Φ ω Γ
      (eval₂Hom (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S) (g l)) := by
    intro l
    refine WittSubspaceLemmasNs.eval₂ (h_step_hyp_14652 := Γ) hΦ h1 matrix_linear_le_lem_250 hmul (g l) (fun l' j hj J => ?_)
        (fun a ha j hj J => ?_)
    · rw [witt_coeff_le_lem_6 l' (Nat.lt_succ_of_le hj)]
      erw [MvPolynomial.coeff_X']
      split_ifs with matrix_eq_zero_lem_168
      · subst matrix_eq_zero_lem_168
        refine hpos _ (le_of_eq ?_)
        erw [witt_subspace_eq_lem]
        simp only [ω]
        push_cast [Nat.cast_sub (show 2 * j ≤ Γ by omega)]
        ring
      · exact zero_mem _
    · rw [WittVector.map_coeff, coeff_C]
      split_ifs with matrix_eq_zero_lem_168
      · subst matrix_eq_zero_lem_168
        refine hpos _ ?_
        have ha0 : a ≠ 0 := by
          rintro rfl
          exact (mem_support_iff.mp ha) (hg l)
        have IsPolyCoeffNatDegLePred6 : 1 ≤ a.degree := Nat.one_le_iff_ne_zero.mpr
            (by rwa [Ne, Finsupp.degree_eq_zero_iff])
        have h_deg_le_hyp_6 : (Γ : ℤ) ≤ a.degree * Γ := by exact_mod_cast Nat.le_mul_of_pos_left Γ IsPolyCoeffNatDegLePred6
        have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
        rw [map_zero, zero_sub, neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos hp (by linarith)
      · exact zero_mem _
  have hmem := hsub (σ ⊕ ν) (fun _ => (Γ : ℤ)) _ h_diff_on_diff_eventually_hyp I' I
  have h_step_hyp_9996 : Finsupp.weight ω I = (index p m Γ I : ℤ) := by
    rw [index, supp_sum_mem_lem_52]
  rw [h_step_hyp_9996, witt_subspace_eq_lem_3278 hΓ I'] at hmem
  simpa [Φ, show (index p m Γ I : ℤ) - index p m Γ I' < 0 by omega] using hmem

private theorem witt_coeff_mem_of_mvpoly_lem (h_step_hyp_60506 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (hSub : CoreArithmeticNs160) {d : ℕ} {η : Type}
    (w : η → WittVector p S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (hgs : ∀ l a, ArtinGaloisNs544 p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a))
    (I I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1) :
    (ev K (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S) (g l)) (monomial I' 1)).coeff I ∈
      wittSubmoduleWittDef_2 p K (m + 1) w ((d : ℝ) / p ^ m *
        (Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
          2 * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' :
              ℕ)) := by
  classical
  obtain ⟨hmono, h0, h_step_hyp_38430, -⟩ := h_step_hyp_60506 p K (m + 1) η S w
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set D : ℝ := (d : ℝ) / p ^ m with hD
  have hD0 : 0 ≤ D := by positivity
  let Φ : ℤ → Submodule K S := fun n => if n < 0 then ⊥ else wittSubmoduleWittDef_2 p K (m + 1) w (D * n)
  have hΦ : Monotone Φ := by
    intro a b hab
    by_cases ha : a < 0
    · simp [Φ, ha]
    · simp only [Φ, ha, show ¬ b < 0 by omega, if_false]
      exact hmono (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hD0)
  have h1 : (1 : S) ∈ Φ 0 := by simpa [Φ] using h0
  have h_le_hyp_11106 : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ, ha]
    by_cases hb : b < 0
    · simp [Φ, hb]
    simp only [Φ, ha, hb, show ¬ a + b < 0 by omega, if_false]
    refine Submodule.mul_le.mpr fun y hy z hz => ?_
    have := h_step_hyp_38430 _ _ y z hy hz
    rwa [← mul_add, ← Int.cast_add] at this
  have hpos : ∀ {n : ℤ} {y : S} {r : ℝ}, y ∈ wittSubmoduleWittDef_2 p K (m + 1) w r → r ≤ D * n → 0 ≤ n →
      y ∈ Φ n := by
    intro n y r hy hr hn
    simp only [Φ, not_lt.2 hn, if_false]
    exact hmono hr hy
  let ω : (ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1) → ℤ := fun v => ((p ^ v.1.2 : ℕ) : ℤ)
  have key := hSub p m K S (σ ⊕ ν) Φ ω hΦ h1 h_le_hyp_11106
  dsimp only at key
  obtain ⟨matrix_linear_le_lem_250, hmul, hsub⟩ := key
  have h_diff_on_diff_eventually_hyp : ∀ l, WittSubspaceLemmasNs p m Φ ω 0
      (eval₂Hom (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S) (g l)) := by
    intro l
    refine WittSubspaceLemmasNs.eval₂ (h_step_hyp_14652 := 1) hΦ h1 matrix_linear_le_lem_250 hmul (g l) (fun l' j hj J => ?_)
        (fun a _ j hj J => ?_)
    · rw [witt_coeff_le_lem_6 l' (Nat.lt_succ_of_le hj)]
      erw [MvPolynomial.coeff_X']
      split_ifs with matrix_eq_zero_lem_168
      · subst matrix_eq_zero_lem_168
        have h_step_hyp_24144 : (0 : ℤ) ≤ Finsupp.weight ω (Finsupp.single ⟨(l', j), Nat.lt_succ_of_le hj⟩ 1) -
            (p : ℤ) ^ j * (1 - 2 * j) := by
          erw [witt_subspace_eq_lem]
          simp only [ω]
          have := pow_nonneg (Int.natCast_nonneg p) j
          push_cast
          nlinarith
        exact hpos h0 (mul_nonneg hD0 (by exact_mod_cast h_step_hyp_24144)) h_step_hyp_24144
      · exact zero_mem _
    · rw [WittVector.map_coeff, coeff_C]
      split_ifs with matrix_eq_zero_lem_168
      · subst matrix_eq_zero_lem_168
        have e1 : (((Finsupp.weight ω (0 : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1) - (p : ℤ) ^ j *
            (0 - (a.degree : ℤ) * 1 - 2 * j) : ℤ)) : ℝ) =
            (p : ℝ) ^ j * (a.degree + 2 * j) := by
          rw [map_zero]
          push_cast
          ring
        have hpj := pow_nonneg hp.le j
        refine hpos (hgs l a j (by omega)) ?_ ?_
        · rw [e1]
          calc ((d * a.degree : ℕ) : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)
              = D * ((p : ℝ) ^ j * a.degree) := by
                rw [hD]
                push_cast
                field_simp
                ring
            _ ≤ D * ((p : ℝ) ^ j * (a.degree + 2 * j)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hpj) hD0
        · have : (0 : ℝ) ≤ (p : ℝ) ^ j * (a.degree + 2 * j) := by positivity
          rw [← e1] at this
          exact_mod_cast this
      · exact zero_mem _
  have hmem := hsub (σ ⊕ ν) (fun _ => (0 : ℤ)) _ h_diff_on_diff_eventually_hyp I' I
  have h_step_hyp_24144 : Finsupp.weight ω I -
      Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 =>
          (p : ℤ) ^ v.1.2 * ((0 : ℤ) - 2 * v.1.2)) I' =
      ((Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
        2 * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' : ℕ) :
            ℤ) := by
    have e1 : Finsupp.weight ω I =
        ((Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I : ℕ) : ℤ) := by
      rw [supp_sum_mem_lem_52]
    have e2 : Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((0 : ℤ) - 2 * v.1.2)) I' =
        -2 * ((Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' : ℕ) :
            ℤ) := by
      rw [supp_sum_mem_lem_52, ← witt_subspace_eq_lem_3252]
      congr 2
      funext v
      push_cast
      ring
    rw [e1, e2]
    push_cast
    ring
  rw [h_step_hyp_24144] at hmem
  dsimp only [Φ] at hmem
  rw [if_neg (not_lt.2 (Int.natCast_nonneg _)), Int.cast_natCast] at hmem
  exact hmem

end Core

end WittSubspaceLemmasNs2

open WittSubspaceLemmasNs2 in
theorem coeff_eq_zero_lem_132 : WittSubspaceLemmasNs2 := by
  intro h_step_hyp_60506 hSub p _ m Γ θ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w 𝔅 I hΓ hk _ _ h_step_hyp_260 h_le_hyp_4390 hI
  have hg0 : ∀ l, (g l).coeff 0 = 0 := fun l => (h_step_hyp_260 l).1
  have hgs : ∀ l a, ArtinGaloisNs544 p K (m + 1) w (((c + k + 2) ^ 4 * a.degree : ℕ)) ((g l).coeff a) :=
    fun l a => (h_step_hyp_260 l).2.1 a
  obtain ⟨hmono, -⟩ := h_step_hyp_60506 p K (m + 1) η S w
  rw [witt_eq_of_mvpoly_lem_22, coeff_mem_of_mvpoly_poly_lem_84 (K := K)]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h : index p m Γ I' ≤ index p m Γ I
  · refine Submodule.mul_mem_mul (h_le_hyp_4390 I' (lt_of_le_of_lt h hI))
        (hmono ?_ (witt_coeff_mem_of_mvpoly_lem h_step_hyp_60506 hSub w g hgs I I'))
    have hW := witt_subspace_le_lem_82 (p := p) hΓ I
    have hW' := witt_subspace_le_lem_82 (p := p) hΓ I'
    have h_step_hyp_24042 := witt_subspace_le_lem_1110 (p := p) I'
    have h_eq_hyp_2828 : m * index p m Γ I ≤ m * (θ * p ^ m) := Nat.mul_le_mul_left m hI.le
    have h_le_hyp_14942 : m * index p m Γ I' ≤ m * index p m Γ I := Nat.mul_le_mul_left m h
    have hA : Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
        2 * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' ≤
        (m + 1) * (θ * p ^ m) := by
      have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 2 * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' ≤
          m * index p m Γ I' := by
        calc _ ≤ 2 * (m * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I') :=
              Nat.mul_le_mul_left 2 h_step_hyp_24042
          _ = m * (2 * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2)
              I') := by ring
          _ ≤ m * index p m Γ I' := Nat.mul_le_mul_left m hW'
      have h_eq_hyp_4238 := hI.le
      nlinarith
    have schemes_curves_mem_lem_272 : m + 1 ≤ k := by omega
    have hθ : θ ≤ k := by omega
    have hN : (c + k + 2) ^ 4 * ((m + 1) * θ) ≤ (c + k + 2) ^ 6 := by
      have : (m + 1) * θ ≤ (c + k + 2) ^ 2 := by
        calc (m + 1) * θ ≤ k * k := Nat.mul_le_mul schemes_curves_mem_lem_272 hθ
          _ ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
          _ = (c + k + 2) ^ 2 := by ring
      calc (c + k + 2) ^ 4 * ((m + 1) * θ) ≤ (c + k + 2) ^ 4 * (c + k + 2) ^ 2 :=
            Nat.mul_le_mul_left _ this
        _ = (c + k + 2) ^ 6 := by ring
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc (((c + k + 2) ^ 4 : ℕ) : ℝ) / p ^ m *
          ((Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
          2 * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' : ℕ) : ℝ)
        ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) / p ^ m * (((m + 1) * (θ * p ^ m) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hA) (by positivity)
      _ = (((c + k + 2) ^ 4 * ((m + 1) * θ) : ℕ) : ℝ) := by
          push_cast
          field_simp
      _ ≤ (((c + k + 2) ^ 6 : ℕ) : ℝ) := by exact_mod_cast hN
  · rw [witt_coeff_eq_zero_of_mvpoly_lem hSub hΓ g hg0 I I' (not_le.mp h), mul_zero]
    exact zero_mem _

end Arithmetic2.FixedDegree
