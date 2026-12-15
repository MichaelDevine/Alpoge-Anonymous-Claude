import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodulePart2
import Proofs.WittSubspace.WittSubspaceNs42WittCoeffStruct
import Proofs.CoreArithmetic.EffectiveFormTensorLiouvilleLe
import Proofs.WittSubspace.FixedDegreeDefsWittMvpoly2Part2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

section Truncated
variable {R : Type} [CommRing R]

private structure MatrixLinearClosureNs (P : R → Prop) : Prop where
  one : P 1
  add : ∀ a b, P a → P b → P (a + b)
  neg : ∀ a, P a → P (-a)
  mul : ∀ a b, P a → P b → P (a * b)

variable {P : R → Prop} {h : R}

private lemma MatrixLinearClosureNs.mvpoly_poly_eq_lem_20 (hP : MatrixLinearClosureNs P) : P 0 := by
  simpa using hP.add 1 (-1) hP.one (hP.neg 1 hP.one)

private lemma MatrixLinearClosureNs.core_arithmetic_prop_lem_12 (hP : MatrixLinearClosureNs P) {a b : R} (ha : P a) (hb : P b) : P (a - b) := by
  rw [sub_eq_add_neg]
  exact hP.add _ _ ha (hP.neg _ hb)

private lemma MatrixLinearClosureNs.combinatorics_graph_eq_lem_22 (hP : MatrixLinearClosureNs P) (z : ℤ) : P (z : R) := by
  refine Int.induction_on z ?_ ?_ ?_
  · rw [Int.cast_zero]
    exact hP.mvpoly_poly_eq_lem_20
  · intro i hi
    rw [Int.cast_add, Int.cast_one]
    exact hP.add _ _ hi hP.one
  · intro i hi
    rw [Int.cast_sub, Int.cast_one]
    exact hP.core_arithmetic_prop_lem_12 hi hP.one

private lemma MatrixLinearClosureNs.pow (hP : MatrixLinearClosureNs P) {a : R} (ha : P a) : ∀ k : ℕ, P (a ^ k)
  | 0 => by
    rw [pow_zero]
    exact hP.one
  | k + 1 => by
    rw [pow_succ]
    exact hP.mul _ _ (hP.pow ha k) ha

private lemma MatrixLinearClosureNs.abs_exists_lem_30 (hP : MatrixLinearClosureNs P) (hh : P h) (a : ℤ) {q : R} (hq : P q) :
    ∀ k : ℕ, ∃ q', P q' ∧
      (1 + (a : R) * h + h ^ 2 * q) ^ k = 1 + (((k : ℤ) * a : ℤ) : R) * h + h ^ 2 * q'
  | 0 => ⟨0, hP.mvpoly_poly_eq_lem_20, by simp⟩
  | k + 1 => by
    obtain ⟨q', hq', e⟩ := hP.abs_exists_lem_30 hh a hq k
    have hx : P (1 + (a : R) * h + h ^ 2 * q) :=
      hP.add _ _ (hP.add _ _ hP.one (hP.mul _ _ (hP.combinatorics_graph_eq_lem_22 a) hh)) (hP.mul _ _ (hP.pow hh 2) hq)
    refine ⟨q + (((k : ℤ) * a ^ 2 : ℤ) : R) + (((k : ℤ) * a : ℤ) : R) * h * q +
      q' * (1 + (a : R) * h + h ^ 2 * q), ?_, ?_⟩
    · exact hP.add _ _ (hP.add _ _ (hP.add _ _ hq (hP.combinatorics_graph_eq_lem_22 _))
        (hP.mul _ _ (hP.mul _ _ (hP.combinatorics_graph_eq_lem_22 _) hh) hq)) (hP.mul _ _ hq' hx)
    · rw [pow_succ, e]
      push_cast
      ring

private lemma MatrixLinearClosureNs.abs_sum_exists_lem_12 (hP : MatrixLinearClosureNs P) (hh : P h) :
    ∀ k : ℕ, ∃ g, P g ∧ ∑ i ∈ Finset.range (k + 2), (-h) ^ i = 1 + ((-1 : ℤ) : R) * h + h ^ 2 * g
  | 0 => ⟨0, hP.mvpoly_poly_eq_lem_20, by simp [Finset.sum_range_succ]⟩
  | k + 1 => by
    obtain ⟨g, hg, e⟩ := hP.abs_sum_exists_lem_12 hh k
    refine ⟨g + (-h) ^ k, hP.add _ _ hg (hP.pow (hP.neg _ hh) k), ?_⟩
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Finset.sum_range_succ, e]
    ring

private lemma MatrixLinearClosureNs.sum_exists_lem_254 (hP : MatrixLinearClosureNs P) (hh : P h) (e : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ c, P c ∧ (1 + h) ^ (-e).toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ e.toNat =
      1 - (e : R) * h + h ^ 2 * c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨g, hg, h_le_hyp_10430⟩ := hP.abs_sum_exists_lem_12 hh k
  rw [h_le_hyp_10430]
  rcases le_or_gt 0 e with he | he
  · rw [Int.toNat_eq_zero.2 (by omega), pow_zero, one_mul]
    obtain ⟨q, hq, eq⟩ := hP.abs_exists_lem_30 hh (-1) hg e.toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show ((e.toNat : ℤ) * -1 : ℤ) = -e by rw [Int.toNat_of_nonneg he]; ring]
    push_cast
    ring
  · rw [Int.toNat_eq_zero.2 he.le, pow_zero, mul_one,
      show (1 + h) = 1 + ((1 : ℤ) : R) * h + h ^ 2 * 0 by push_cast; ring]
    obtain ⟨q, hq, eq⟩ := hP.abs_exists_lem_30 hh 1 hP.mvpoly_poly_eq_lem_20 (-e).toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show (((-e).toNat : ℤ) * 1 : ℤ) = -e by rw [Int.toNat_of_nonneg (by omega)]; ring]
    push_cast
    ring

end Truncated

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def MatrixLinearNs130 (Φ : ℤ → Submodule K S) (ω : (ConvexMeasureNs106 fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

variable {Φ : ℤ → Submodule K S} {ω : (ConvexMeasureNs106 fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)}

private lemma witt_prime_mono_le_lem (γ : ℤ) : MatrixLinearNs130 (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma MatrixLinearNs130.mono (hΦ : Monotone Φ) (ha : MatrixLinearNs130 Φ ω γ a) (h : γ' ≤ γ) :
    MatrixLinearNs130 Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

omit [Fact p.Prime] in
private lemma witt_coeff_le_lem_6 {o : κ} {j : ℕ} (hj : j < m + 1) :
    (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : ConvexMeasureNs106 fun _ : κ => m + 1) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private lemma witt_subspace_eq_lem_2466 (matrix_linear_le_lem_796 : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : MatrixLinearNs130 Φ ω γ (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [witt_coeff_le_lem_6 hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : ConvexMeasureNs106 fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using matrix_linear_le_lem_796
  · exact zero_mem _

private lemma witt_eq_of_coeff_lem_2 {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    MatrixLinearNs130 Φ ω γ (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _

private lemma witt_subspace_prop_of_witt_mono_lem_10 (hΦ : Monotone Φ) (matrix_linear_le_lem_796 : (1 : S) ∈ Φ 0)
    (matrix_linear_le_lem_250 : ∀ γ (a b : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)), MatrixLinearNs130 Φ ω γ a → MatrixLinearNs130 Φ ω γ b →
      MatrixLinearNs130 Φ ω γ (a + b) ∧ MatrixLinearNs130 Φ ω γ (-a))
    (hmul : ∀ γ γ' (a b : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)), MatrixLinearNs130 Φ ω γ a →
      MatrixLinearNs130 Φ ω γ' b → MatrixLinearNs130 Φ ω (γ + γ') (a * b)) :
    MatrixLinearClosureNs (MatrixLinearNs130 (p := p) Φ ω 0) where
  one := by
    have h := witt_eq_of_coeff_lem_2 (p := p) (Φ := Φ) (ω := ω) (γ := 0) (s := 1) fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using matrix_linear_le_lem_796
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    rwa [map_one] at h
  add := fun a b ha hb => (matrix_linear_le_lem_250 0 a b ha hb).1
  neg := fun a ha => (matrix_linear_le_lem_250 0 a a ha ha).2
  mul := fun a b ha hb => by
    have h := hmul 0 0 a b ha hb
    rwa [add_zero] at h

omit [Fact p.Prime] in
private lemma witt_subspace_eq_lem_3278 {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have core_arithmetic_eq_lem_15176 : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

end Graded

section ArtinGaloisNs2818
variable (p : ℕ) [Fact p.Prime] (m δ : ℕ) (K S : Type) [Field K] [CommRing S] [Algebra K S]

private def IsSubmoduleCoeffWittLtPred (u : WittVector p S) (a : ℤ) : Submodule K S :=
  if a < 0 then ⊥ else
    (wittSubmoduleWittDef_2 p K (m + 1) (fun _ : Unit => u) ((a.toNat : ℝ) / (p : ℝ) ^ m)).comap
      (LinearMap.mulLeft K (u.coeff 0 ^ (δ * a.toNat)))

end ArtinGaloisNs2818

theorem witt_subspace_eq_lem_2110 : IsWittSubspaceEqPred12 := by
  intro val_fld_5846 hSub hInv p _ m Γ δ n K S ι _ _ _ _ e u u₁ J I hΓ hδ hn hu
  classical
  intro M
  obtain ⟨hmono, matrix_linear_le_lem_796, h_step_hyp_38430, hgen, -⟩ := val_fld_5846 p K (m + 1) Unit S (fun _ => u)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have h_eq_hyp_6276 : u.coeff 0 ∈ wittSubmoduleWittDef_2 p K (m + 1) (fun _ : Unit => u) (1 / (p : ℝ) ^ m) := by
    refine hmono (le_of_eq ?_) (hgen () 0 (Nat.succ_pos m))
    rw [div_eq_div_iff (ne_of_gt (pow_pos hp _)) (ne_of_gt matrix_linear_eq_lem_7668)]
    push_cast
    ring
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, u.coeff 0 ^ (δ * k) ∈
      wittSubmoduleWittDef_2 p K (m + 1) (fun _ : Unit => u) ((k : ℝ) / (p : ℝ) ^ m) := by
    intro k
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [zero_mul, pow_zero]
      exact hmono (by positivity) matrix_linear_le_lem_796
    · rw [one_mul]
      induction k with
      | zero => simpa using matrix_linear_le_lem_796
      | succ k ih =>
        rw [pow_succ]
        refine hmono (le_of_eq ?_) (h_step_hyp_38430 _ _ _ _ ih h_eq_hyp_6276)
        push_cast
        ring
  let Φ := IsSubmoduleCoeffWittLtPred p m δ K S u
  have hΦ : Monotone Φ := by
    intro a b hab
    simp only [Φ, IsSubmoduleCoeffWittLtPred]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · intro s hs
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hs ⊢
      have hle : a.toNat ≤ b.toNat := Int.toNat_le_toNat hab
      have he : δ * b.toNat = δ * (b.toNat - a.toNat) + δ * a.toNat := by
        rw [← mul_add, Nat.sub_add_cancel hle]
      rw [he, pow_add, mul_assoc]
      refine hmono (le_of_eq ?_) (h_step_hyp_38430 _ _ _ _ (deriv_coeff_nat_deg_le_lem_6 _) hs)
      rw [Nat.cast_sub hle]
      ring
  have h_submodule_mem_hyp_18 : (1 : S) ∈ Φ 0 := by
    simp only [Φ, IsSubmoduleCoeffWittLtPred, lt_irrefl, ↓reduceIte, Submodule.mem_comap, LinearMap.mulLeft_apply]
    simpa using matrix_linear_le_lem_796
  have h_le_hyp_11106 : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    simp only [Φ, IsSubmoduleCoeffWittLtPred] at hy hz ⊢
    split_ifs at hy with ha
    · rw [(Submodule.mem_bot K).1 hy, zero_mul]
      exact zero_mem _
    split_ifs at hz with hb
    · rw [(Submodule.mem_bot K).1 hz, mul_zero]
      exact zero_mem _
    rw [if_neg (by omega)]
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hy hz ⊢
    have he : δ * (a + b).toNat = δ * a.toNat + δ * b.toNat := by
      rw [Int.toNat_add (by omega) (by omega), mul_add]
    rw [he, pow_add]
    have h := h_step_hyp_38430 _ _ _ _ hy hz
    rw [show u.coeff 0 ^ (δ * a.toNat) * u.coeff 0 ^ (δ * b.toNat) * (y * z) =
      u.coeff 0 ^ (δ * a.toNat) * y * (u.coeff 0 ^ (δ * b.toNat) * z) by ring]
    refine hmono (le_of_eq ?_) h
    rw [Int.toNat_add (by omega) (by omega)]
    push_cast
    ring
  obtain ⟨matrix_linear_le_lem_250, h_step_hyp_60328, hsub⟩ := hSub p m K S (Option ι) Φ
    (fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) hΦ h_submodule_mem_hyp_18 h_le_hyp_11106
  have hP := witt_subspace_prop_of_witt_mono_lem_10 (p := p) hΦ h_submodule_mem_hyp_18 matrix_linear_le_lem_250 h_step_hyp_60328
  have hY : ∀ o, MatrixLinearNs130 (p := p) Φ (fun v : ConvexMeasureNs106 (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S o) :=
    fun o => witt_subspace_eq_lem_2466 h_submodule_mem_hyp_18 (fun _ => rfl) o
  set h : WittVector p (CoreArithmeticNs16 S fun _ : Option ι => m + 1) := (δ : WittVector p _) *
    WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : Option ι => m + 1) u₁ *
      threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S none with h_step_hyp_23056
  have hh : MatrixLinearNs130 (p := p) Φ (fun v : ConvexMeasureNs106 (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) ((Γ : ℤ) - 1) h := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [h_step_hyp_23056, Nat.cast_zero, zero_mul, zero_mul]
      exact witt_prime_mono_le_lem _
    · rw [h_step_hyp_23056, Nat.cast_one, one_mul]
      have hu₁ : MatrixLinearNs130 (p := p) Φ (fun v : ConvexMeasureNs106 (fun _ : Option ι => m + 1) =>
          (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) (-1)
          (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : Option ι => m + 1) u₁) :=
        witt_eq_of_coeff_lem_2 fun j hj => by
          have hcast : (-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ)))) = (((2 * j + 1) * p ^ j : ℕ) : ℤ) := by
            push_cast
            ring
          simp only [Φ]
          rw [hcast]
          unfold IsSubmoduleCoeffWittLtPred
          rw [if_neg (Int.natCast_nonneg _).not_gt, Submodule.mem_comap, LinearMap.mulLeft_apply,
            Int.toNat_natCast, one_mul]
          exact hInv p m K S u u₁ hu j hj
      exact MatrixLinearNs130.mono hΦ (h_step_hyp_60328 _ _ _ _ hu₁ (hY none)) (by linarith)
  have infPlaceFinPlaceDiscrDef := hh.mono hΦ (by omega : (0 : ℤ) ≤ (Γ : ℤ) - 1)
  have hη : ∀ o, MatrixLinearNs130 (p := p) Φ (fun v : ConvexMeasureNs106 (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (wittDef_14 p m u₁ e δ n o) := by
    intro o
    cases o with
    | none => exact hY none
    | some l =>
      obtain ⟨c, hc, hW⟩ := hP.sum_exists_lem_254 infPlaceFinPlaceDiscrDef (e l) hn
      have h_step_hyp_50860 : wittDef_14 p m u₁ e δ n (some l) =
          (1 + threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S (some l) +
            ((e l : ℤ) : WittVector p (CoreArithmeticNs16 S fun _ : Option ι => m + 1)) * h) *
            wittSumWittDef p h (-e l) n - 1 := rfl
      rw [h_step_hyp_50860, wittSumWittDef, neg_neg, hW]
      set E : WittVector p (CoreArithmeticNs16 S fun _ : Option ι => m + 1) := Int.cast (e l) with hE
      have h_step_hyp_12922 := hP.combinatorics_graph_eq_lem_22 (e l)
      rw [← hE] at h_step_hyp_12922
      rw [show (1 + threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S (some l) + E * h) *
          (1 - E * h + h ^ 2 * c) - 1 =
        threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S (some l) * (1 - E * h + h ^ 2 * c) +
          h * h * (c - E * E + E * h * c) by ring]
      have hT := hP.add _ _ (hP.core_arithmetic_prop_lem_12 hP.one (hP.mul _ _ h_step_hyp_12922 infPlaceFinPlaceDiscrDef)) (hP.mul _ _ (hP.pow infPlaceFinPlaceDiscrDef 2) hc)
      have hc' := hP.add _ _ (hP.core_arithmetic_prop_lem_12 hc (hP.mul _ _ h_step_hyp_12922 h_step_hyp_12922)) (hP.mul _ _ (hP.mul _ _ h_step_hyp_12922 infPlaceFinPlaceDiscrDef) hc)
      have h1 := h_step_hyp_60328 _ _ _ _ (hY (some l)) hT
      have h2 := h_step_hyp_60328 _ _ _ _ (h_step_hyp_60328 _ _ _ _ hh hh) hc'
      exact (matrix_linear_le_lem_250 _ _ _ (MatrixLinearNs130.mono hΦ h1 (by linarith)) (MatrixLinearNs130.mono hΦ h2 (by linarith))).1
  have core_arithmetic_eq_lem_15176 := hsub (Option ι) (fun _ => (Γ : ℤ)) (wittDef_14 p m u₁ e δ n) hη J I
  have hv' : M ∈ Φ ((index p m Γ I : ℤ) - index p m Γ J) := by
    rw [witt_subspace_eq_lem_3278 (by omega) I, witt_subspace_eq_lem_3278 (by omega) J]
    exact core_arithmetic_eq_lem_15176
  have hnz : M ≠ 0 → 0 ≤ (index p m Γ I : ℤ) - index p m Γ J := by
    intro hM
    simp only [Φ, IsSubmoduleCoeffWittLtPred] at hv'
    split_ifs at hv' with hneg
    · exact absurd ((Submodule.mem_bot K).1 hv') hM
    · omega
  refine ⟨fun hM => by have := hnz hM; omega, fun a ha => ?_⟩
  by_cases hM : M = 0
  · rw [hM, mul_zero]
    exact zero_mem _
  have h0 := hnz hM
  have hle := hΦ (show (index p m Γ I : ℤ) - index p m Γ J ≤ (a : ℤ) by omega) hv'
  simp only [Φ, IsSubmoduleCoeffWittLtPred] at hle
  rw [if_neg (by omega), Submodule.mem_comap, LinearMap.mulLeft_apply, Int.toNat_natCast] at hle
  exact hle

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree.MatrixLinearNs2252
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.FixedDegree

variable {p : ℕ} [Fact p.Prime]

def primeDef_100 {κ κ' : Type} (n : ℕ) (f : κ' → κ) (v : ConvexMeasureNs106 fun _ : κ' => n) : ConvexMeasureNs106 fun _ : κ => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_11036 {κ κ' : Type} {n : ℕ} (f : κ' → κ) (a : CombinatoricsGraphNs4 fun _ : κ' => n) :
    deg_ne_lem p (1 : κ → ℝ) (Finsupp.mapDomain (primeDef_100 n f) a) = deg_ne_lem p 1 a := by
  unfold deg_ne_lem
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact (Finsupp.sum_mapDomain_index (h :=
      fun (i : ConvexMeasureNs106 fun _ : κ => n) (c : ℕ) => c • ((1 : κ → ℝ) i.1.1 * val_iff_lem_160 p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans rfl

theorem matrix_linear_mem_lem_1996 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ γ' : ℝ} (h : γ ≤ γ')
    {P : CoreArithmeticNs16 R fun _ : κ' => n} (hP : P ∈ IsSubmoduleAbsLePred p (fun _ : κ' => n) R 1 γ) :
    rename (primeDef_100 n f) P ∈ IsSubmoduleAbsLePred p (fun _ : κ => n) R 1 γ' := by
  rw [supp_iff_lem_50] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [matrix_linear_eq_lem_11036]
  exact (hP u (mem_support_iff.2 hu)).trans h

theorem matrix_linear_mem_lem_1562 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ : ℝ}
    {P : CoreArithmeticNs16 R fun _ : κ' => n}
    (hP : P ∈ IsSubmoduleAbsLePred4 p (fun _ : κ' => n) R 1 γ) :
        rename (primeDef_100 n f) P ∈ IsSubmoduleAbsLePred4 p (fun _ : κ => n) R 1 γ := by
  rw [supp_iff_lem_72] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [matrix_linear_eq_lem_11036]
  exact hP u (mem_support_iff.2 hu)

end MatrixLinearNs2252

open MvPolynomial

theorem matrix_linear_eq_lem_8136 : MatrixLinearNs2252 := by
  intro p _ K S κ κ' _ _ _ n k k' r e hk y hy
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨rename (MatrixLinearNs2252.primeDef_100 n e) P,
    ⟨MatrixLinearNs2252.matrix_linear_mem_lem_1562 e hP.1, MatrixLinearNs2252.matrix_linear_mem_lem_1996 e (Nat.cast_le.2 hk) hP.2⟩, ?_⟩
  show aeval _ (rename _ P) = aeval _ P
  rw [aeval_rename]
  rfl

end Arithmetic2.FixedDegree

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

namespace WittSubspaceNs326

theorem witt_subspace_prop_of_witt_lem_82 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S} (ha : ArtinGaloisNs544 p K n w c a) : ArtinGaloisNs544 p K n w c' a := fun j hj =>
  (witt_subspace_eq_of_mvpoly_poly_lem_350 p K n η S w).1 (by gcongr) (ha j hj)

theorem witt_subspace_prop_of_witt_prime_lem_34 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {s r : ℕ} {φ : Type}
    (P : WittSubspaceNs422 s r φ)
    (z : CoreArithmeticNs64 s r φ (WittVector p S)) (g j : ℕ) (hν : ∀ l a, ArtinGaloisNs544 p K n w g (z.ν l a))
    (l : Fin s ⊕ Fin r)
    (a : Fin (s + r)) : ArtinGaloisNs544 p K n w g (P.matrixDef_10 z j l a) := by
  have hint := (witt_subspace_eq_of_mvpoly_poly_lem_350 p K n η S w).2.2.2.2.1
  have h0 : ArtinGaloisNs544 p K n w g (0 : WittVector p S) :=
    witt_subspace_prop_of_witt_lem_82 witt_subspace_eq_of_mvpoly_poly_lem_350 (Nat.cast_nonneg g) (by simpa using hint 0)
  have h1 : ArtinGaloisNs544 p K n w g (1 : WittVector p S) :=
    witt_subspace_prop_of_witt_lem_82 witt_subspace_eq_of_mvpoly_poly_lem_350 (Nat.cast_nonneg g) (by simpa using hint 1)
  unfold WittSubspaceNs422.matrixDef_10
  split_ifs
  · exact hν _ _
  · exact h1
  · exact h0

end WittSubspaceNs326

theorem witt_subspace_eq_lem_1260 : WittSubspaceNs326 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 normal convex_measure_le_lem_254 weight h_step_hyp_45584 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w
      𝔅 I hC hΓ hk
    h_le_hyp_4390 hI hN
  have hsize := hC.size
  have hT := hC.degree_lt
  have hg3 : g * g ≤ (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have hg1 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hgk : g ≤ k := by omega
  have hle : ((g : ℕ) : ℝ) ≤ ((2 * g : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * g)
  set A : Finset (Fin (s + r)) := Finset.univ.filter (fun a => (a : ℕ) < s) with hA
  have key := normal p m Γ θ' θ k (2 * g) K S (Fin s) (Fin r) (Fin (s + r)) η ρ Q z.x
      (P.matrixDef_68 z s) A w 𝔅 I hΓ
    ?_ ?_ ?_ ?_ ?_ ?_ h_le_hyp_4390 hI ?_
  · have hrel : submodulePrimeDef_6 p K (m + 1) k (fun i : Fin r × Option A =>
        i.2.elim (wittMvpolyPolyDef_6 p K z.x (ρ i.1))
          fun a => ∑ l, wittMvpolyPolyDef_6 p K z.x (pderiv l (ρ i.1)) * P.matrixDef_68 z s l a) ≤
              submoduleWittMvpolyDef_6 p m k ρ z := by
      have h := h_step_hyp_45584 p K S (Fin r × Option (Fin s)) (Fin r × Option A) (m + 1) k k
        (primePrimeDef (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
        (fun i => (i.1, i.2.map fun a : A => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩)) le_rfl
      unfold submoduleWittMvpolyDef_6
      convert h using 2
      funext ⟨i, a⟩
      rcases a with _ | ⟨a, ha⟩
      · simp [primePrimeDef, wittMvpolyPolyDef_6, eval_map]
      · have ha' : (a : ℕ) < s := (Finset.mem_filter.1 ha).2
        simp only [Option.elim, Function.comp_apply, primePrimeDef, WittSubspaceNs422.matrixDef_68, WittSubspaceNs422.matrixDef_10,
          ha', and_self, ↓reduceDIte, pderiv_map, eval_map]
        rfl
    exact (mul_le_mul' (sup_le_sup_left hrel _) le_rfl) key
  · simp; omega
  · intro i; exact (hC.equations i).trans hgk
  · refine weight p m K (Fin s ⊕ Fin r) Q k fun b hb => ?_
    have hsr : (s + r) * (D + 1) ≤ k :=
      (Nat.mul_le_mul (by omega : s + r ≤ g) (by omega : D + 1 ≤ g)).trans (by omega)
    calc ∑ l, absDef_436 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.prime_eq_lem_28.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ hsr
  · exact convex_measure_le_lem_254 p m K (Fin s) (Fin r) ρ θ θ g k Q le_rfl hgk hC.val_iff_lem_182
  · intro l
    have hx : ArtinGaloisNs544 p K (m + 1) w g (z.x l) := (hC.elements.1 l).1
    refine ⟨WittSubspaceNs326.witt_subspace_prop_of_witt_lem_82 witt_subspace_eq_of_mvpoly_poly_lem_350 hle hx, fun a => ?_⟩
    have h := (witt_subspace_eq_of_mvpoly_poly_lem_350 p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ hx
      (WittSubspaceNs326.witt_subspace_prop_of_witt_prime_lem_34 witt_subspace_eq_of_mvpoly_poly_lem_350 P z g s (fun l a => (hC.elements.1 l).2 a) l a)
    show ArtinGaloisNs544 p K (m + 1) w ((2 * g : ℕ) : ℝ) (z.x l * P.matrixDef_10 z s l a)
    rw [two_mul]
    exact h
  · obtain ⟨h1, a', ha', h2⟩ := hC.val_fld_2242
    exact ⟨WittSubspaceNs326.witt_subspace_prop_of_witt_lem_82 witt_subspace_eq_of_mvpoly_poly_lem_350 hle h1, a', ha', WittSubspaceNs326.witt_subspace_prop_of_witt_lem_82 witt_subspace_eq_of_mvpoly_poly_lem_350 hle h2⟩
  · have hc : Aᶜ = Finset.univ.filter (fun i : Fin (s + r) => s ≤ (i : ℕ)) := by
      ext i
      simp [hA]
    rw [hc]
    have h1 := Nat.mul_le_mul_right (p ^ m) hC.matrix_linear_le_lem_2140.2.2.1
    rw [add_mul, add_mul] at h1
    omega

end Arithmetic2.FixedDegree

end
