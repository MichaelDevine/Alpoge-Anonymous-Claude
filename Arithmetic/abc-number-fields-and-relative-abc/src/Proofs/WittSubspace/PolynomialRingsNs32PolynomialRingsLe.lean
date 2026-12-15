import Proofs.WittSubspace.PolynomialRingsNs32ValuesSubmoduleAbsSubmodulePart2
import Proofs.MatrixLinear.ConstantTupleMatrixLinear1070Part2
import Proofs.WittSubspace.ConstantTupleGenWittSubspaceWittPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace PolynomialRingsNs1518

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem polynomial_rings_le_lem_1168 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : wittSubspaceDef_564 T l ≤ wittSubspaceDef_564 T' l := by
  unfold wittSubspaceDef_564
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem polynomial_rings_le_lem_428 {dep : ι → ℕ} {y : ArtinGaloisNs1088 p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l)
    {θ : ℝ} :
    submoduleDef_36 dep K y ω θ ≤ submoduleDef_36 dep K y ω' θ :=
  fun _ hQ => supp_iff_lem_16.2 fun a ha => lt_of_lt_of_le (supp_iff_lem_16.1 hQ a ha) (sum_le_lem_1482 h a)

theorem polynomial_rings_eq_of_coeff_lem [Fintype ι] {dep : ι → ℕ} {y y' : ArtinGaloisNs1088 p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    submoduleDef_36 dep K y (wittSubspaceDef_564 T) θ = submoduleDef_36 dep K y' (wittSubspaceDef_564 T) θ := by
  refine witt_subspace_eq_of_witt_lem_68 fun l hl => WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [wittSubspaceDef_564, h'])

end PolynomialRingsNs1518

open PolynomialRingsNs1518 in
theorem polynomial_rings_eq_lem_5576 : PolynomialRingsNs1518 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [polynomial_rings_eq_of_coeff_lem h]
  exact polynomial_rings_le_lem_428 (polynomial_rings_le_lem_1168 hT)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ConstantTuple

namespace WittSubspaceNs736
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem witt_prop_of_mvpoly_lem_6 [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type}
    {u : σ → WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WittJetPolynomials.LinearRecurrenceNs54
        (wittSubspaceDef_172 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) n T) γ m (u i))
    {P : MvPolynomial σ (WittSubspaceNs46 p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) n T) (e * γ) m
        (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Finset σ, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).core_arithmetic_eq_lem_216 (by push_cast; ring)
  have hc : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) n T) 0 m
      (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ _
  refine (hc.mul (mvpoly_poly_tot_deg_le_lem_206 a.support)).mono (WittSubspaceNs372.mono_mem_lem_16 (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem witt_subspace_mem_of_mvpoly_poly_lem_94 {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : CombinatoricsGraphNs4 (fun _ : κ => n)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (mvpolyPolyDef_534 p n ρ) (monomial B 1) ∈
      IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k * deg_ne_lem p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (m + 1) Finset.univ) 1 m
      (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) l) := fun l => by
    have h := witt_subspace_mem_lem_172 (p := p) (dep := fun _ : ι => m + 1) (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) Finset.univ)
      ((k : ℕ) : ℤ) m
      (mvpolyPolyDef_534 p (m + 1) ρ c) := fun c => by
    have h := witt_prop_of_mvpoly_lem_6 zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : MatrixLinearNs370.AlgClosureLoc6 p)) ∈ IsSubmoduleAbsLePred p (fun _ : κ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
      (deg_ne_lem p 1 B) := by
    refine supp_iff_lem_50.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (fun _ => le_rfl) hz hA

end WittSubspaceNs736

theorem mvpoly_poly_tot_deg_le_lem_58 : WittSubspaceNs736 := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact matrix_linear_prop_lem_1040 (matrix_linear_mem_of_mvpoly_poly_lem_50 hn _ h1)
  · intro B
    exact matrix_linear_prop_lem_1040 (WittSubspaceNs736.witt_subspace_mem_of_mvpoly_poly_lem_94 ρ hρ hn B)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

namespace MatrixLinearNs1820

theorem matrix_linear_mem_of_prime_lem {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → WittSubspaceNs46 p} {q : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N} (x₀ : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V))
    (l : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)))
    (h0 : q ∈ submoduleAbsDef_22 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submoduleAbsDef_22 p dep N y w) :
        q ∈ submoduleAbsDef_22 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submoduleAbsDef_22 p dep N y a ⊓ submoduleAbsDef_22 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw =>
        hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem matrix_linear_le_lem_1368 : ∀ t : CombinatoricsGraphNs618 ι κ Unit s, absDef_140 ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold absDef_140
  split <;> omega

theorem witt_subspace_prop_lem_266 [Fintype ι] [Fintype κ] (i : Fin s) (y : ArtinGaloisNs1088 p (CombinatoricsGraphNs618 ι κ Unit s) (MatrixLinearNs370.AlgClosureLoc6 p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (absDef_140 ι κ Unit (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (IsAbsLePred118 κ i) y) (-1) m
      (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := witt_subspace_mem_lem_446 (dep := absDef_140 ι κ Unit (m + 1) s) (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := m + 1)
      (IsAbsLePred118 κ i)
    y (.inl l : CombinatoricsGraphNs618 ι κ Unit s) (show m < absDef_140 ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := witt_subspace_mem_lem_446 (dep := absDef_140 ι κ Unit (m + 1) s) (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := m + 1)
      (IsAbsLePred118 κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : CombinatoricsGraphNs618 ι κ Unit s)
    (show m < absDef_140 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [WittSubspaceGenNs4.witt_subspace_mem_lem_200, WittSubspaceGenNs4.witt_subspace_mem_lem_114, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - absDef_140 ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - absDef_140 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) =
      -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (threeSiteGhzOrWittVar p (absDef_140 ι κ Unit (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl l) -
          ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit (m + 1) s)) y (.inl l)) -
        (threeSiteGhzOrWittVar p (absDef_140 ι κ Unit (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inr (.inr (.inl (i, l))))) -
          ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [polynomialRingsDef_1062, polynomialRingsDef_856, ArtinGaloisNs1088.map, hy]
    abel
  rw [key]
  exact WittSubspaceGenNs4.witt_subspace_prop_of_witt_lem_80 hm hc

theorem matrix_linear_prop_of_mvpoly_poly_lem_358 [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → WittSubspaceNs46 p)
    (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (matrixLinearDef_164 ι n s k + 1)) (l : ι) :
    mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [mvpolyPolyDef_328, ArtinGaloisNs1088.convexMeasureDef_12, IsAbsMvpolyPolyLePred4, absDef_140]

end MatrixLinearNs1820

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open MvPolynomial NumberField WittSubspaceNs70

namespace PolynomialRingsNs1564

variable {F : Type} [Field F] [NumberField F]

theorem exp_le_of_log_lem_26 {Q : ℕ} {J : ℝ} {c : 𝓞 F} (hQ : 0 < Q) (h : (Q : ℝ) * logHeightFinrankDef_2 c ≤ J) :
    house (c : F) ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : logHeightFinrankDef_2 c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (logHeightFinrankDef_2 c)]
  have h2 : (0 : ℝ) < max 1 (house (c : F)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc house (c : F) ≤ max 1 (house (c : F)) := le_max_right _ _
    _ = Real.exp (logHeightFinrankDef_2 c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1

theorem polynomial_rings_eq_lem_4120 (n : ℕ) : house (n : F) = n := by
  have h := house_intCast (K := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  simp

theorem card_supp_le_of_mvpoly_poly_lem_30 {R ι : Type} [CommSemiring R] [Fintype ι] {k : ℕ} (ρ : MvPolynomial ι R)
    (hι : Fintype.card ι ≤ k) (hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k) : ρ.support.card ≤
        (k + 1) ^ k := by
  classical
  calc ρ.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
              (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι

end PolynomialRingsNs1564

open PolynomialRingsNs1564 in
theorem polynomial_rings_eq_lem_2854 : PolynomialRingsNs1564 := by
  intro F _ _ ι _ k Q B J ρ x hι hQ hx hS
  obtain ⟨IsPolyCoeffNatDegLePred6, hc⟩ := hS
  have matrix_eq_zero_lem_168 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (WittSubspaceNs70.log_height_ne_zero_lem_4 _)) (hc 0)
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ ρ.support, ((∏ i, x i ^ d i : ℕ) : ℝ) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    push_cast
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hx i
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := card_supp_le_of_mvpoly_poly_lem_30 ρ hι hsum
  have core_arithmetic_eq_lem_15176 : house ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) ≤
      ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    have he : ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) =
        ∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)) := by
      rw [eval_eq']
      push_cast
      rfl
    rw [he]
    calc house (∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)))
        ≤ ∑ d ∈ ρ.support, house (((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F))) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ d ∈ ρ.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          refine (house_mul_le _ _).trans ?_
          rw [polynomial_rings_eq_lem_4120]
          exact mul_le_mul (exp_le_of_log_lem_26 hQ (hc d)) (hmono d hd) (Nat.cast_nonneg _)
              (Real.exp_pos _).le
      _ = (ρ.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg matrix_eq_zero_lem_168 (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have diff_on_diff_exists_lem_8 : logHeightFinrankDef_2 (eval (fun m => (x m : 𝓞 F)) ρ) ≤
      Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold logHeightFinrankDef_2
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 core_arithmetic_eq_lem_15176)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have polynomial_rings_not_lem_24 : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have h_ne_zero_hyp_1738 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 polynomial_rings_not_lem_24
  have convexMeasureDef_106 : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul h_ne_zero_hyp_1738 convexMeasureDef_106, Real.log_mul n1 polynomial_rings_not_lem_24, Real.log_pow, Real.log_pow, Real.log_exp] at diff_on_diff_exists_lem_8
  have polynomial_rings_le_lem_1608 : ((B : ℝ) + 2) ≠ 0 := by positivity
  have polynomial_rings_le_lem_1756 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul polynomial_rings_le_lem_1608 polynomial_rings_le_lem_1756]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg core_arithmetic_exists_lem_758 (sub_nonneg.2 lc), la, lb, lc]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple

namespace WittSubspaceNs598

theorem sum_prod_eq_lem_108 {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ)
    (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

theorem witt_subspace_eq_of_prime_lem_34 {p : ℕ} [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    IsUnit (q : WittSubspaceNs46 p) := by
  have : CharP (MatrixLinearNs370.AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p)).injective p
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (q : WittSubspaceNs46 p).coeff 0 = (q : MatrixLinearNs370.AlgClosureLoc6 p) :=
    map_natCast (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)) q
  rw [h0, Ne, CharP.cast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h)

theorem witt_prop_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (q a m : ℕ) (x : WittSubspaceNs46 p) :
    (q : WittSubspaceNs46 p) ^ a * (⇑(WittVector.frobenius (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)))^[m] x =
      (⇑(WittVector.frobenius (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)))^[m] ((q : WittSubspaceNs46 p) ^ a * x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul,
                   map_pow, map_natCast]

theorem schemes_curves_iff_of_mvpoly_poly_lem {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : ℕ}
    [Fact p.Prime]
    (σ : 𝓞 F →+* WittSubspaceNs46 p) (q : ℕ) (hq : IsUnit (q : WittSubspaceNs46 p)) (polynomial_rings_eq_lem_1442 : (q : F) ≠ 0) (y : ι → 𝓞 F)
    (e : ι → ℕ)
    (z : ι → WittSubspaceNs46 p) (P : MvPolynomial ι (𝓞 F))
    (hP : aeval (fun l => (y l : F) / (q : F) ^ e l) P = 0)
    (hz : ∀ l, (q : WittSubspaceNs46 p) ^ e l * z l = σ (y l)) : eval z (MvPolynomial.map σ P) = 0 := by
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with h_step_hyp_8568
  set N : 𝓞 F := ∑ d ∈ P.support, P.coeff d *
      ((q : 𝓞 F) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with h_step_hyp_57466
  have hN : N = 0 := by
    have h1 : algebraMap (𝓞 F) F N = (q : F) ^ D * aeval
        (fun l => (y l : F) / (q : F) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, h_step_hyp_57466, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_left_comm ((q : F) ^ D), sum_prod_eq_lem_108 (q : F) e d _ D (hW d hd)]
      have hy : ∀ i, (q : F) ^ e i * ((y i : F) / (q : F) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ polynomial_rings_eq_lem_1442)
      simp only [hy, map_mul, map_pow, map_natCast, map_prod, RingOfIntegers.coe_eq_algebraMap]
    have h2 : algebraMap (𝓞 F) F N = 0 := by rw [h1, hP, mul_zero]
    exact RingOfIntegers.coe_eq_zero_iff.mp h2
  have hσ : (q : WittSubspaceNs46 p) ^ D * eval z (MvPolynomial.map σ P) = σ N := by
    rw [eval_map, eval₂_eq', Finset.mul_sum, h_step_hyp_57466, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_left_comm ((q : WittSubspaceNs46 p) ^ D), sum_prod_eq_lem_108 (q : WittSubspaceNs46 p) e d z D (hW d hd)]
    simp only [hz, map_mul, map_pow, map_natCast, map_prod]
  rw [hN, map_zero] at hσ
  exact ((hq.pow D).mul_right_eq_zero).mp hσ

theorem mvpoly_poly_eq_lem_1502 {R S ι : Type} [CommRing R] [CommRing S] (σ : R →+* S) (g : ι → ℕ)
    (P : MvPolynomial ι R) :
    eval (fun m => (g m : S)) (MvPolynomial.map σ P) = σ (eval (fun m => (g m : R)) P) := by
  rw [eval_map]
  have h := eval₂_comp_left σ (RingHom.id R) (fun m => (g m : R)) P
  simp only [RingHom.comp_id, Function.comp_def, map_natCast] at h
  exact h.symm

end WittSubspaceNs598

open WittSubspaceNs598 in
theorem witt_subspace_ne_zero_lem_260 : WittSubspaceNs598 := by
  intro F _ _ ι κ _ _ n s k p _ σ q pl y e ρ z hq hpq hρ hz
  have polynomial_rings_eq_lem_1442 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun v l => ?_, fun c => schemes_curves_iff_of_mvpoly_poly_lem σ q (witt_subspace_eq_of_prime_lem_34 hq hpq) polynomial_rings_eq_lem_1442 y e z (ρ c)
      (hρ c) hz⟩
  rw [mvpolyPolyDef_328, ArtinGaloisNs1088.convexMeasureDef_12, witt_prop_of_prime_lem_4]
  congr 1
  rcases v with _ | i | ⟨i, g⟩
  · simp [IsAbsMvpolyPolyLePred4, IsAbsMvpolyPolyLePred6, IsAbsLePred42]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [IsAbsMvpolyPolyLePred4, IsAbsMvpolyPolyLePred6, IsAbsLePred42]
    · exact hz _
    · simp only [IsAbsMvpolyPolyLePred4, IsAbsMvpolyPolyLePred6, IsAbsLePred42]
      split_ifs
      · exact hz m
      · simp
    · simp [IsAbsMvpolyPolyLePred4, IsAbsMvpolyPolyLePred6, IsAbsLePred42]
  · simp only [IsAbsLePred42, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;>
      simp [IsAbsMvpolyPolyLePred4, IsAbsMvpolyPolyLePred6, apply_ite σ, -eval_map, mvpoly_poly_eq_lem_1502]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32

end

end
