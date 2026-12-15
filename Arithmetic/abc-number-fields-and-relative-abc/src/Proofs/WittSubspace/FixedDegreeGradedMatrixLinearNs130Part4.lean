import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodulePart2
import Proofs.WittSubspace.WittSubspaceNs42WittCoeffStruct
import Proofs.CoreArithmetic.EffectiveFormTensorLiouvilleLe
import Proofs.WittSubspace.FixedDegreePrime76Part2
import Proofs.WittSubspace.FixedDegreeGradedWittSubspace172Part2
import Proofs.WittSubspace.FixedDegreeSumEq90Part2
import Proofs.WittSubspace.FixedDegreeGradedMatrixLinearNs130Part3
import Proofs.WittSubspace.FixedDegreeTruncatedMatrixLinearClosurePart2
import Proofs.WittSubspace.FixedDegreeWittTeichmullerCoeffPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def MatrixLinearNs130 (Φ : ℤ → Submodule K S) (ω : (ConvexMeasureNs106 fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private def Closed2 (Φ : ℤ → Submodule K S) (ω : (ConvexMeasureNs106 fun _ : κ => m + 1) → ℤ) : Prop :=
  (∀ γ (a b : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)), MatrixLinearNs130 Φ ω γ a → MatrixLinearNs130 Φ ω γ b →
    MatrixLinearNs130 Φ ω γ (a + b) ∧ MatrixLinearNs130 Φ ω γ (-a)) ∧
  ∀ γ γ' (a b : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)), MatrixLinearNs130 Φ ω γ a → MatrixLinearNs130 Φ ω γ' b →
    MatrixLinearNs130 Φ ω (γ + γ') (a * b)

variable {Φ : ℤ → Submodule K S} {ω : (ConvexMeasureNs106 fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)}

private lemma witt_prime_mono_le_lem (γ : ℤ) : MatrixLinearNs130 (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma MatrixLinearNs130.mono (hΦ : Monotone Φ) (ha : MatrixLinearNs130 Φ ω γ a) (h : γ' ≤ γ) :
    MatrixLinearNs130 Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

private lemma MatrixLinearNs130.add (hC : Closed2 (p := p) Φ ω) (ha : MatrixLinearNs130 Φ ω γ a) (hb : MatrixLinearNs130 Φ ω γ b) :
    MatrixLinearNs130 Φ ω γ (a + b) := (hC.1 γ a b ha hb).1

private lemma MatrixLinearNs130.mvpoly_poly_eq_lem_14 (hC : Closed2 (p := p) Φ ω) (ha : MatrixLinearNs130 Φ ω γ a) : MatrixLinearNs130 Φ ω γ (-a) :=
  (hC.1 γ a a ha ha).2

private lemma MatrixLinearNs130.witt_subspace_prop_of_mono_lem (hC : Closed2 (p := p) Φ ω) (hΦ : Monotone Φ)
    (ha : MatrixLinearNs130 Φ ω γ a) (hb : MatrixLinearNs130 Φ ω γ' b) (h : 0 ≤ γ') : MatrixLinearNs130 Φ ω γ (a * b) :=
  (hC.2 γ γ' a b ha hb).mono hΦ (by linarith)

private lemma MatrixLinearNs130.abs_eq_of_mono_lem (hC : Closed2 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : MatrixLinearNs130 Φ ω γ b) : ∀ a : ℕ, MatrixLinearNs130 Φ ω γ ((1 + b) ^ a - 1)
  | 0 => by
    rw [pow_zero, sub_self]
    exact witt_prime_mono_le_lem γ
  | a + 1 => by
    have ih := MatrixLinearNs130.abs_eq_of_mono_lem hC hΦ hγ hb a
    have e : (1 + b) ^ (a + 1) - 1 = ((1 + b) ^ a - 1) + (((1 + b) ^ a - 1) * b + b) := by ring
    rw [e]
    exact ih.add hC ((ih.witt_subspace_prop_of_mono_lem hC hΦ hb hγ).add hC hb)

private lemma MatrixLinearNs130.abs_sum_mem_of_mono_lem (hC : Closed2 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : MatrixLinearNs130 Φ ω γ b) :
    ∀ n : ℕ, MatrixLinearNs130 Φ ω γ (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1)
  | 0 => by
    rw [zero_add, Finset.sum_range_one, pow_zero, sub_self]
    exact witt_prime_mono_le_lem γ
  | n + 1 => by
    have ih := MatrixLinearNs130.abs_sum_mem_of_mono_lem hC hΦ hγ hb n
    have e : ∑ i ∈ Finset.range (n + 1 + 1), (-b) ^ i - 1 =
        (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1) * (-b) + (-b) := by
      rw [Finset.sum_range_succ']
      simp only [pow_succ, ← Finset.sum_mul, pow_zero]
      ring
    rw [e]
    exact (ih.witt_subspace_prop_of_mono_lem hC hΦ (hb.mvpoly_poly_eq_lem_14 hC) hγ).add hC (hb.mvpoly_poly_eq_lem_14 hC)

private lemma MatrixLinearNs130.witt_subspace_prop_of_witt_mono_lem_2 (hC : Closed2 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) {h : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)} (hh : MatrixLinearNs130 Φ ω γ h) (e : ℤ)
    (n : ℕ) : MatrixLinearNs130 Φ ω γ (wittSumWittDef p h e (n + 1) - 1) := by
  have hA := hh.abs_eq_of_mono_lem hC hΦ hγ e.toNat
  have hB := (hh.abs_sum_mem_of_mono_lem hC hΦ hγ n).abs_eq_of_mono_lem hC hΦ hγ (-e).toNat
  have eq : wittSumWittDef p h e (n + 1) - 1 = ((1 + h) ^ e.toNat - 1) +
      (((1 + h) ^ e.toNat - 1) *
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1) +
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1)) := by
    rw [wittSumWittDef]
    ring
  rw [eq]
  exact hA.add hC ((hA.witt_subspace_prop_of_mono_lem hC hΦ hB hγ).add hC hB)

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

end Graded

section ComplexAnalyticNs64
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (ConvexMeasureNs106 fun _ : Option ι => m + 1) → ℤ}

omit [Fact p.Prime] in
private lemma witt_subspace_eq_lem_342 {A : Type} [CommRing A] (a W η : A) :
    a * W * (1 + η) - a = a * ((W - 1) + ((W - 1) * η + η)) := by ring

private lemma witt_subspace_prop_of_witt_mono_lem_6 (hC : Closed2 (p := p) Φ ω) (hΦ : Monotone Φ) (matrix_linear_le_lem_796 : (1 : S) ∈ Φ 0)
    {Γ h_step_hyp_60704 h_step_hyp_13404 : ℤ} (hω : ∀ v, ω v = p ^ v.1.2 * (Γ - 2 * v.1.2)) (hΓ : 0 ≤ Γ) (h_le_hyp_13888 : h_step_hyp_13404 ≤ 0)
    (h_le_hyp_8146 : 0 ≤ Γ + h_step_hyp_13404) {x : ArtinGaloisNs1088 p ι S} {u₁ : WittVector p S}
    (hx : ∀ l, MatrixLinearNs130 Φ ω h_step_hyp_60704 (WittVector.map C (x l))) (hu : MatrixLinearNs130 Φ ω h_step_hyp_13404 (WittVector.map C u₁))
    (e : ι → ℤ) {δ : ℕ} (hδ : δ ≤ 1) (n : ℕ) (l : ι) :
    MatrixLinearNs130 Φ ω (h_step_hyp_60704 + (Γ + h_step_hyp_13404))
      (wittDef_90 p m x u₁ e δ (n + 1) l - WittVector.map C (x l)) := by
  have hη : MatrixLinearNs130 Φ ω Γ (threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S (some l)) := witt_subspace_eq_lem_2466 matrix_linear_le_lem_796 hω _
  have hh : MatrixLinearNs130 Φ ω (Γ + h_step_hyp_13404) ((δ : WittVector p (CoreArithmeticNs16 S fun _ : Option ι => m + 1)) *
      WittVector.map C u₁ * threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S none) := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [Nat.cast_zero, zero_mul, zero_mul]
      exact witt_prime_mono_le_lem _
    · rw [Nat.cast_one, one_mul, add_comm]
      exact hC.2 _ _ _ _ hu (witt_subspace_eq_lem_2466 matrix_linear_le_lem_796 hω _)
  have hW := hh.witt_subspace_prop_of_witt_mono_lem_2 hC hΦ h_le_hyp_8146 (e l) n
  rw [wittDef_90, witt_subspace_eq_lem_342]
  exact hC.2 _ _ _ _ (hx l) (hW.add hC ((hW.witt_subspace_prop_of_mono_lem hC hΦ hη hΓ).add hC
    (hη.mono hΦ (by linarith))))

end ComplexAnalyticNs64

section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]

private lemma witt_supp_coeff_mem_lem (x : ArtinGaloisNs1088 p ι S) (ζ : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : Option ι => m + 1))
    (Q : MatrixLinearNs166 K (m + 1) ι) (J : CombinatoricsGraphNs4 fun _ : Option ι => m + 1) :
    (ev K _ (fun l => WittVector.map C (x l) + ζ l) Q).coeff J =
      ∑ I ∈ (shift p m x Q).support,
        (shift p m x Q).coeff I * (ev K _ ζ (monomial I 1)).coeff J := by
  classical
  let φ : (CoreArithmeticNs16 S fun _ : ι => m + 1) →ₐ[S] CoreArithmeticNs16 S fun _ : Option ι => m + 1 :=
    aeval fun v => (ζ v.1.1).coeff v.1.2
  let z : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : ι => m + 1) :=
    ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S fun _ : ι => m + 1) x + threeSiteGhzOrWittVar p (fun _ : ι => m + 1) S
  have hz : shift p m x Q = ev K _ z Q := rfl
  have hC : ∀ l, WittVector.map φ.toRingHom (WittVector.map C (x l)) =
      WittVector.map C (x l) := by
    intro l
    ext n
    simp [WittVector.map_coeff, φ]
  have h_step_hyp_46074 : ∀ v : ConvexMeasureNs106 fun _ : ι => m + 1,
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 = φ ((z v.1.1).coeff v.1.2) := by
    intro v
    have hj : v.1.2 < m + 1 := v.2
    have matrix_linear_mem_lem_1702 : WittVector.truncate (m + 1) (WittVector.map φ.toRingHom (z v.1.1)) =
        WittVector.truncate (m + 1) (WittVector.map C (x v.1.1) + ζ v.1.1) := by
      simp only [z, Pi.add_apply, map_add]
      congr 1
      · exact congrArg _ (hC v.1.1)
      · refine TruncatedWittVector.ext fun i => ?_
        rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
          witt_coeff_le_lem_6 i.2]
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        erw [aeval_X]
    have := congrArg (fun y => y.coeff ⟨v.1.2, hj⟩) matrix_linear_mem_lem_1702
    simp only [WittVector.coeff_truncate, WittVector.map_coeff] at this
    exact this.symm
  have hom : (aeval fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) =>
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 : MatrixLinearNs166 K (m + 1) ι →ₐ[K] _) =
      (φ.restrictScalars K).comp (aeval fun v => (z v.1.1).coeff v.1.2) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [aeval_X, AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply]
    exact h_step_hyp_46074 v
  have key : ev K _ (fun l => WittVector.map C (x l) + ζ l) Q = φ (shift p m x Q) := by
    rw [hz]
    exact congrArg (fun f => f Q) hom
  rw [key]
  conv_lhs => rw [(shift p m x Q).as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [φ, ev, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq, coeff_C_mul]

end Expansion

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma witt_subspace_eq_lem_3278 {κ : Type} {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have core_arithmetic_eq_lem_15176 : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Fact p.Prime] in
private lemma witt_subspace_le_lem {κ : Type} {γ : ℤ} (hγ : 2 * m ≤ γ) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight
      (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * (γ - 2 * v.1.2)) I := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  have core_arithmetic_eq_lem_15176 : v.1.2 < m + 1 := v.2
  have h : (0 : ℤ) ≤ γ - 2 * v.1.2 := by omega
  rw [nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) h)

private lemma witt_subspace_le_of_submodule_lem_14 {K S : Type} [Field K] [CommRing S] [Algebra K S] {a : ℤ}
    {X : Submodule K S} {y : S} (h : y ∈ (if a < 0 then ⊥ else X)) (hy : y ≠ 0) :
    0 ≤ a ∧ y ∈ X := by
  split_ifs at h with ha
  · exact absurd ((Submodule.mem_bot K).1 h) hy
  · exact ⟨by omega, h⟩

omit [Fact p.Prime] in
private lemma witt_subspace_le_lem_656 {c j : ℕ} (hp : 0 < p) :
    (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) ≤
      (c : ℝ) * ((-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ))) : ℤ) : ℝ) / (p : ℝ) ^ m := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have key : (c : ℝ) * (-((p : ℝ) ^ j * (-1 - 2 * (j : ℝ)))) * (p : ℝ) ^ (m + 1) -
      (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by ring
  have : 0 ≤ (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by positivity
  linarith

end Weights

theorem witt_subspace_eq_lem_490 : IsWittSubspaceEqPred1430 := by
  intro val_fld_5846 hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 h_closed_hyp_32 hu₁ h_le_hyp_4390
    J matrix_eq_zero_lem_168
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, -, ⟨-, a', h_eventually_hyp_24, ha'⟩, hx, -⟩ := h_closed_hyp_32
  have h_step_hyp_1446 : u₁ = a' := by
    calc u₁ = u₁ * (u * a') := by rw [h_eventually_hyp_24, mul_one]
      _ = (u * u₁) * a' := by ring
      _ = a' := by rw [hu₁, one_mul]
  rw [← h_step_hyp_1446] at ha'
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨hmono, matrix_linear_le_lem_796, h_step_hyp_38430, -, -, -, -, -⟩ := val_fld_5846 p K (m + 1) η S w
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set n := (θ + 1) * p ^ m with hn
  let ζ : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : Option ι => m + 1) := fun l =>
    wittDef_90 p m x u₁ e δ (n + 1) l - WittVector.map C (x l)
  have hP : wittDef_54 p m Q x u₁ e δ (n + 1) =
      ev K _ (fun l => WittVector.map C (x l) + ζ l) Q := by
    have matrix_linear_exists_lem_288 : wittDef_90 p m x u₁ e δ (n + 1) =
        fun l => WittVector.map C (x l) + ζ l := by
      funext l
      exact (add_sub_cancel _ _).symm
    rw [wittDef_54, matrix_linear_exists_lem_288]
  rw [hP, witt_supp_coeff_mem_lem]
  refine Submodule.sum_mem _ fun I _ => ?_
  by_cases h0 : (ev K _ ζ (monomial I 1)).coeff J = 0
  · rw [h0, mul_zero]
    exact zero_mem _
  let ω : (ConvexMeasureNs106 fun _ : Option ι => m + 1) → ℤ := fun v =>
    (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)
  have h_step_hyp_53802 : Finsupp.weight ω J = (index p m Γ J : ℤ) := (witt_subspace_eq_lem_3278 (by omega) J).symm
  have hJ' : (index p m Γ J : ℤ) < θ * (p : ℤ) ^ m := by exact_mod_cast matrix_eq_zero_lem_168
  let Φ₁ : ℤ → Submodule K S := fun a => if a < 0 then ⊥ else ⊤
  have hΦ₁ : Monotone Φ₁ := by
    intro a b hab
    simp only [Φ₁]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  have h_mem_hyp_580 : (1 : S) ∈ Φ₁ 0 := by simp [Φ₁]
  have h_le_hyp_6066 : ∀ a b, Φ₁ a * Φ₁ b ≤ Φ₁ (a + b) := by
    intro a b
    simp only [Φ₁]
    split_ifs <;> first | (exfalso; omega) | simp
  obtain ⟨h_step_hyp_4134, h_step_hyp_58964, hsub₁⟩ := hSub p m K S (Option ι) Φ₁ ω hΦ₁ h_mem_hyp_580 h_le_hyp_6066
  have hC₁ : Closed2 (p := p) Φ₁ ω := ⟨h_step_hyp_4134, h_step_hyp_58964⟩
  have h_step_hyp_37594 : ∀ s : WittVector p S, MatrixLinearNs130 Φ₁ ω 0 (WittVector.map C s) := fun s =>
    witt_eq_of_coeff_lem_2 fun j _ => by
      have h1 := pow_nonneg (Int.natCast_nonneg p) j
      have h2 := Int.natCast_nonneg j
      have hnn : ¬ (-((p : ℤ) ^ j * (0 - 2 * j)) < 0) := by nlinarith
      simp only [Φ₁, hnn, ↓reduceIte]
      exact Submodule.mem_top
  have hζ₁ : ∀ l, MatrixLinearNs130 Φ₁ ω Γ (ζ l) := fun l =>
    (witt_subspace_prop_of_witt_mono_lem_6 hC₁ hΦ₁ h_mem_hyp_580 (fun _ => rfl) (by positivity) le_rfl (by positivity)
      (fun l => h_step_hyp_37594 _) (h_step_hyp_37594 _) e hδ1 n l).mono hΦ₁ (by simp)
  have hv₁ := hsub₁ ι (fun _ => (Γ : ℤ)) ζ hζ₁ I J
  beta_reduce at hv₁
  obtain ⟨h_step_hyp_62918, -⟩ := witt_subspace_le_of_submodule_lem_14 hv₁ h0
  have hI := witt_subspace_eq_lem_3278 (p := p) (κ := ι) (by omega : 2 * m ≤ Γ) I
  rw [← hI] at h_step_hyp_62918
  have hle : (index p m Γ I : ℤ) < θ * (p : ℤ) ^ m := by linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (shift p m x Q).coeff I ∈ 𝔅 := h_le_hyp_4390 I (by exact_mod_cast hle)
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  let Φ₂ : ℤ → Submodule K S := fun a =>
    if a < 0 then ⊥ else wittSubmoduleWittDef_2 p K (m + 1) w ((c : ℝ) * a / (p : ℝ) ^ m)
  have hΦ₂ : Monotone Φ₂ := by
    intro a b hab
    simp only [Φ₂]
    split_ifs
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · exact hmono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp0.le)
  have h_mem_hyp_2768 : (1 : S) ∈ Φ₂ 0 := by simpa [Φ₂] using matrix_linear_le_lem_796
  have h_le_hyp_1360 : ∀ a b, Φ₂ a * Φ₂ b ≤ Φ₂ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ₂, ha]
    by_cases hb : b < 0
    · simp [Φ₂, hb]
    have hab : ¬ a + b < 0 := by omega
    simp only [Φ₂, ha, hb, hab, ↓reduceIte]
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    have e : (c : ℝ) * ((a + b : ℤ) : ℝ) / (p : ℝ) ^ m = c * a / p ^ m + c * b / p ^ m := by
      push_cast
      ring
    rw [e]
    exact h_step_hyp_38430 _ _ y z hy hz
  obtain ⟨h_step_hyp_57920, h_step_hyp_44172, h_mem_hyp_3648⟩ := hSub p m K S (Option ι) Φ₂ ω hΦ₂ h_mem_hyp_2768 h_le_hyp_1360
  have hC₂ : Closed2 (p := p) Φ₂ ω := ⟨h_step_hyp_57920, h_step_hyp_44172⟩
  have h_step_hyp_32054 : ∀ s : WittVector p S, ArtinGaloisNs544 p K (m + 1) w c s →
      MatrixLinearNs130 Φ₂ ω (-1) (WittVector.map C s) := fun s hs => witt_eq_of_coeff_lem_2 fun j hj => by
    have h1 := pow_nonneg (Int.natCast_nonneg p) j
    have h2 := Int.natCast_nonneg j
    have hnn : ¬ (-((p : ℤ) ^ j * (-1 - 2 * j)) < 0) := by nlinarith
    simp only [Φ₂, hnn, ↓reduceIte]
    exact hmono (witt_subspace_le_lem_656 hp) (hs j (by omega))
  have hζ₂ : ∀ l, MatrixLinearNs130 Φ₂ ω (-1 + ((Γ : ℤ) + -1)) (ζ l) := fun l =>
    witt_subspace_prop_of_witt_mono_lem_6 hC₂ hΦ₂ h_mem_hyp_2768 (fun _ => rfl) (by positivity) (by norm_num) (by omega)
      (fun l => h_step_hyp_32054 _ (hx l).1) (h_step_hyp_32054 _ ha') e hδ1 n l
  have hv₂ := h_mem_hyp_3648 ι (fun _ => -1 + ((Γ : ℤ) + -1)) ζ hζ₂ I J
  beta_reduce at hv₂
  obtain ⟨-, h_mem_hyp_4182⟩ := witt_subspace_le_of_submodule_lem_14 hv₂ h0
  have hw₀ := witt_subspace_le_lem (p := p) (κ := ι) (γ := -1 + ((Γ : ℤ) + -1)) (by omega) I
  have hA : ((Finsupp.weight ω J - Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) ≤ θ * (p : ℝ) ^ m := by
    have : Finsupp.weight ω J - Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) =>
        (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I ≤ θ * (p : ℤ) ^ m := by linarith
    exact_mod_cast this
  have hθ : c * θ ≤ (c + k + 2) ^ 5 := by
    calc c * θ ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c + k + 2) ^ 2 := (sq _).symm
      _ ≤ (c + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have IsPolyCoeffNatDegLePred6 : (c : ℝ) * ((Finsupp.weight ω J - Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) / (p : ℝ) ^ m ≤
      (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp0]
    calc (c : ℝ) * _ ≤ c * (θ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg c)
      _ = ((c * θ : ℕ) : ℝ) * (p : ℝ) ^ m := by push_cast; ring
      _ ≤ (((c + k + 2) ^ 5 : ℕ) : ℝ) * (p : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ) hp0.le
  exact Submodule.mul_mem_mul polynomial_rings_le_of_mvpoly_poly_lem_152 (hmono IsPolyCoeffNatDegLePred6 h_mem_hyp_4182)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

lemma WittSubspaceNs536.coeff_le_of_witt_prime_lem (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {m c N θ δ : ℕ}
    {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (u u₁ : WittVector p S) (hu : ArtinGaloisNs544 p K (m + 1) w c u) (hu₁ : ArtinGaloisNs544 p K (m + 1) w c u₁)
    (hδ : δ = 0 ∨ δ = 1) :
    ∀ j ≤ θ, u.coeff 0 ^ (N * p ^ m) * ((δ : S) * u₁.coeff 0 ^ p ^ m) ^ j ∈
      wittSubmoduleWittDef_2 p K (m + 1) w (((N + θ) * c : ℕ) : ℝ) := by
  intro j hj
  obtain ⟨hmono, -, hmul, -⟩ := val_fld_5846 p K (m + 1) η S w
  have h_eq_hyp_6276 := WittSubspaceNs536.witt_subspace_mem_of_witt_prime_lem val_fld_5846 (m + 1) w (WittSubspaceNs536.coeff_mem_of_witt_prime_lem_6 val_fld_5846 m c w hu) N
  have h_step_hyp_46482 : (δ : S) ∈ wittSubmoduleWittDef_2 p K (m + 1) w 0 := by
    have := WittSubspaceNs536.witt_subspace_mem_of_witt_prime_lem_6 val_fld_5846 (K := K) m w δ
    simpa using this
  have hr := hmul _ _ _ _ h_step_hyp_46482 (WittSubspaceNs536.coeff_mem_of_witt_prime_lem_6 val_fld_5846 m c w hu₁)
  have hrj := WittSubspaceNs536.witt_subspace_mem_of_witt_prime_lem val_fld_5846 (m + 1) w hr j
  rw [← pow_mul, mul_comm (p ^ m) N] at h_eq_hyp_6276
  refine hmono ?_ (hmul _ _ _ _ h_eq_hyp_6276 hrj)
  have : (j : ℝ) ≤ θ := by exact_mod_cast hj
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem witt_subspace_eq_lem_656 : IsWittSubspaceEqPred984 := by
  intro val_fld_5846 hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 h_closed_hyp_32 hu1 polynomial_rings_le_of_mvpoly_poly_lem_152
    J matrix_eq_zero_lem_168
  classical
  obtain ⟨hΓ, hk, -, hT, hδ, ht, hxu, -, h_eq_hyp_734, hUx, -⟩ := h_closed_hyp_32
  obtain ⟨R, h_mem_hyp_4110, hR⟩ := hT
  have h_step_hyp_39402 : δ = 0 ∨ δ = 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hεδ : ε = 0 ∨ δ = 0 := by
    rcases hδ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hu0 : IsUnit (u.coeff 0) := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu1
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hx : ∀ l, IsUnit ((x l).coeff 0) := fun l => by
    obtain ⟨-, a', ha', -⟩ := hUx l
    have := congrArg (fun z => WittVector.constantCoeff z) ha'
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hu₁ : ArtinGaloisNs544 p K (m + 1) w c u₁ := by
    obtain ⟨-, a', ha', h_step_hyp_18882⟩ := h_eq_hyp_734
    have : a' = u₁ := by
      calc a' = (u₁ * u) * a' := by rw [mul_comm u₁ u, hu1, one_mul]
        _ = u₁ := by rw [mul_assoc, ha', mul_one]
    rwa [← this]
  have hmono := (val_fld_5846 p K (m + 1) η S w).1
  set B := (θ + 1) * p ^ m with hB
  set CardStruct90 := wittDef_54 p m Q x u₁ e δ (B + 1) with hKC
  set F : Polynomial ℤ := (1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
    (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat) with h_step_hyp_33128
  have hF : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, h_step_hyp_33128]
    simp [Polynomial.eval_finset_sum, WittSubspaceNs536.sum_mem_lem_1334 (Nat.succ_pos B)]
  have key := WittSubspaceNs536.witt_subspace_prop_of_witt_prime_lem_22 (θ := θ) (N := N) (D := D) hSub hΓ Q e R hR x u' t u u₁
    hu1 hx hu0 ht hxu hεδ h_step_hyp_39402
  have h_step_hyp_40776 := WittSubspaceNs536.coeff_eq_zero_lem_174 (Ideal.Quotient.eq.mp key) matrix_eq_zero_lem_168
  rw [coeff_sub, sub_eq_zero, coeff_C_mul] at h_step_hyp_40776
  have hL := WittSubspaceNs536.witt_subspace_prop_of_witt_poly_lem_14 val_fld_5846 (by omega) w 𝔅 (((c + k + 2) ^ 5 : ℕ) : ℝ)
    (((N + θ) * c : ℕ) : ℝ) _ _ F hF CardStruct90 J matrix_eq_zero_lem_168 polynomial_rings_le_of_mvpoly_poly_lem_152
    (WittSubspaceNs536.coeff_le_of_witt_prime_lem val_fld_5846 w u u₁ h_eq_hyp_734.1 hu₁ h_step_hyp_39402)
  have hW := WittSubspaceNs536.witt_subspace_prop_of_witt_prime_lem_16 (b := B) (D := D) (θ := θ) h_step_hyp_39402 R h_mem_hyp_4110 u u' t y J
    (lt_of_le_of_lt (WittSubspaceNs536.witt_subspace_le_lem_492 hΓ J) matrix_eq_zero_lem_168)
  rw [h_step_hyp_40776] at hL
  have hsplit : u.coeff 0 ^ (N * p ^ m) * CardStruct90.coeff J =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
          (WittSubspaceNs536.wittPrimeDef_24 p m B δ D R u u' fun l => (t l).coeff 0).coeff J -
        ((∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          (WittSubspaceNs536.wittPrimeDef_24 p m B δ D R u u' fun l => (t l).coeff 0).coeff J - u.coeff
              0 ^ (N * p ^ m) * CardStruct90.coeff J) := by
    rw [Finset.prod_pow]; ring
  rw [hsplit]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) ((val_fld_5846 p K (m + 1) _ S _).1 ?_ hW)))
        (Submodule.mem_sup_right
      (mul_le_mul' le_rfl (hmono ?_) hL))
  · have h4 : 2 ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 * (k + 2) ≤ (k + 2) ^ 5 := by rw [pow_succ]; nlinarith
    exact_mod_cast (show k + θ + 1 ≤ (k + 2) ^ 5 by omega)
  · have h1 : k ≤ (c + k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
    have h2 : (N + θ) * c ≤ (c + k + 2) ^ 5 * (c + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (c + k + 2) ^ 5 + (N + θ) * c ≤ (c + k + 2) ^ 6 := by
      rw [show (c + k + 2) ^ 6 = (c + k + 2) ^ 5 * (c + k + 1) + (c + k + 2) ^ 5 by ring]; omega
    exact_mod_cast h3

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree

theorem core_arithmetic_eq_lem_21308 : IsWittSubspaceEqPred1500 := fun span sub lin =>
  witt_subspace_prop_lem_862 span
    (witt_subspace_eq_lem_1896 span lin (witt_subspace_le_lem_390 sub)
        (witt_subspace_eq_lem_2110 span sub (coeff_abs_eq_zero_lem_4 span sub)))
    (witt_subspace_eq_lem_490 span sub) (witt_subspace_eq_lem_656 span sub)

end Arithmetic2.FixedDegree
