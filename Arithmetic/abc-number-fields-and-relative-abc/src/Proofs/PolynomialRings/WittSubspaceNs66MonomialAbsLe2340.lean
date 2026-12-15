import Proofs.WittSubspace.WittSubspaceNs66RationalMvpolyPoly66Part2
import Proofs.WittSubspace.Sized2WittTeichmullerDerivPart2

section

namespace Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.CombinatoricsGraphNs30

private theorem abs_le_lem_2340 (N c n : ℕ) : polynomial_rings_eq_lem_3634 N c n ≤ 2 * c * (N + 2) ^ n := by
  induction n with
  | zero => simp only [polynomial_rings_eq_lem_3634, pow_zero]; omega
  | succ n ih =>
    rw [polynomial_rings_eq_lem_3634, pow_succ]
    nlinarith [Nat.mul_le_mul_left (N + 1) ih,
      Nat.le_mul_of_pos_right (2 * c) (show 0 < (N + 2) ^ n by positivity)]

private theorem matrix_linear_le_lem_1968 {a N c n : ℕ} (hn : n ≤ a) :
    2 * c * (N + 2) ^ n ≤ coreArithmeticDef_1626 a (N + c) := by
  set B := a + (N + c) + 2 with hB
  have h1 : 1 ≤ B := by omega
  have h2 : 2 * c ≤ B ^ 2 := by nlinarith
  have h3 : (N + 2) ^ n ≤ B ^ a :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right h1 hn)
  have h4 : 2 + a ≤ (a + 10) ^ 2 := by nlinarith
  calc 2 * c * (N + 2) ^ n ≤ B ^ 2 * B ^ a := Nat.mul_le_mul h2 h3
    _ = B ^ (2 + a) := (pow_add B 2 a).symm
    _ ≤ B ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right h1 h4
    _ = coreArithmeticDef_1626 a (N + c) := rfl

private theorem core_arithmetic_le_lem_1364 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (b : ℕ) :
    coreArithmeticDef_1626 a b ≤ G' b := by
  obtain ⟨⟨hmono, h_le_hyp_5482⟩, core_arithmetic_le_of_exp_norm_lem⟩ := h
  have coreArithmeticDef_2274 : id ≤ G := fun x =>
    ((show x ≤ a + x + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (h_le_hyp_5482 x)
  have h_dvd_hyp_98 : b ≤ G^[8] b := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 8 b
  calc coreArithmeticDef_1626 a b ≤ G b := h_le_hyp_5482 b
    _ ≤ G (G^[8] b) := hmono h_dvd_hyp_98
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := core_arithmetic_le_of_exp_norm_lem b

theorem core_arithmetic_eq_lem_8290 : IsWittSubspaceEqPred502 := by
  intro a G G' h N c n hn
  exact ⟨polynomial_rings_eq_lem_3634 N c n, (abs_le_lem_2340 N c n).trans ((matrix_linear_le_lem_1968 hn).trans
    (core_arithmetic_le_lem_1364 h _)), Arithmetic2.WittSubspaceWeightNs10.Loc.Sized2.submodule_coeff_abs_eq_lem_4 abs_eq_lem_1488 N c n⟩

end Arithmetic2.V.WittSubspaceNs66

end

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.V.WittSubspaceNs60 (specialize)
open Arithmetic2.V.EffectiveForm (Bounded2)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs52 (MvpolyPolyCoeffStruct52)

section Monomial
variable {γ α : Type}

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_466 {R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (p : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (X i ^ e * p) = Sum.elim (fun j => C (c j)) X i ^ e * specialize c p := by
  simp [specialize]

private lemma sum_mem_of_mvpoly_poly_lem_56 {R ι : Type} [CommRing R] (c : γ → R) (s : Finset ι)
    (p : ι → MvPolynomial (γ ⊕ α) ℤ) : specialize c (∑ i ∈ s, p i) = ∑ i ∈ s, specialize c (p i) :=
  map_sum _ _ _

private lemma deg_tot_deg_le_lem {R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (specialize c (monomial s k)).totalDegree ≤ s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, polynomial_rings_eq_of_mvpoly_poly_lem_466, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)

variable {F : Type} [Field F] [NumberField F]

private lemma coeff_deg_abs_le_lem (c : γ → 𝓞 F) {H : ℝ} (hH : 1 ≤ H)
    (hc : ∀ j, house (c j : F) ≤ H) (s : γ ⊕ α →₀ ℕ) (k : ℤ) (a : α →₀ ℕ) :
    house ((specialize c (monomial s k)).coeff a : F) ≤ |(k : ℝ)| * H ^ s.degree := by
  classical
  induction s using Finsupp.induction generalizing a with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · simp
    · simp [house]
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, polynomial_rings_eq_of_mvpoly_poly_lem_466, map_add, Finsupp.degree_single, pow_add]
    have hk : 0 ≤ |(k : ℝ)| * H ^ s.degree := by positivity
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, coeff_C_mul]
      push_cast
      calc _ ≤ house (c j : F) ^ e * house ((specialize c (monomial s k)).coeff a : F) :=
            (house_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (house_pow _ _).le (house_nonneg _))
        _ ≤ H ^ e * (|(k : ℝ)| * H ^ s.degree) :=
            mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hc j) e) (ih a) (house_nonneg _)
              (by positivity)
        _ = _ := by ring
    · rw [Sum.elim_inr, X_pow_eq_monomial, coeff_monomial_mul']
      have h_mem_hyp_2294 : 1 ≤ H ^ e := one_le_pow₀ hH
      split_ifs
      · rw [one_mul]
        nlinarith [ih (a - Finsupp.single l e)]
      · simpa [house] using by positivity

private lemma deg_abs_le_lem (c : γ → 𝓞 F) (x : α → 𝓞 F) {H : ℝ}
    (core_arithmetic_eq_lem_15176 : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ H) (s : γ ⊕ α →₀ ℕ) (k : ℤ) :
    house (Arithmetic2.V.abelianHeightsDef_36 c x (monomial s k) : F) ≤ |(k : ℝ)| * H ^ s.degree := by
  induction s using Finsupp.induction with
  | zero => simp [Arithmetic2.V.abelianHeightsDef_36]
  | single_add i e s _ _ ih =>
    have hX : Arithmetic2.V.abelianHeightsDef_36 c x (X i) = Sum.elim c x i := by simp [Arithmetic2.V.abelianHeightsDef_36]
    rw [monomial_single_add, map_mul, map_pow, hX, map_add, Finsupp.degree_single, pow_add]
    push_cast
    calc _ ≤ house ((Sum.elim c x i : 𝓞 F) : F) ^ e *
          house (Arithmetic2.V.abelianHeightsDef_36 c x (monomial s k) : F) :=
          (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right (house_pow _ _).le (house_nonneg _))
      _ ≤ H ^ e * (|(k : ℝ)| * H ^ s.degree) :=
          mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (core_arithmetic_eq_lem_15176 i) e) ih (house_nonneg _)
            (pow_nonneg ((house_nonneg _).trans (core_arithmetic_eq_lem_15176 i)) e)
      _ = _ := by ring

end Monomial

private lemma supp_sum_le_of_mvpoly_poly_lem {σ : Type} {f : MvPolynomial σ ℤ} {g : ℕ} (hf : Bounded2 g f)
    {H : ℝ} (hH : 1 ≤ H) (t : (σ →₀ ℕ) → ℝ)
    (ht : ∀ s ∈ f.support, t s ≤ |(f.coeff s : ℝ)| * H ^ s.degree) :
    ∑ s ∈ f.support, t s ≤ 2 ^ g * H ^ g := by
  calc ∑ s ∈ f.support, t s ≤ ∑ s ∈ f.support, |(f.coeff s : ℝ)| * H ^ g :=
        Finset.sum_le_sum fun s hs => (ht s hs).trans <| mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hH ((le_totalDegree hs).trans hf.1)) (abs_nonneg _)
    _ = ((∑ s ∈ f.support, (f.coeff s).natAbs : ℕ) : ℝ) * H ^ g := by
        rw [← Finset.sum_mul]
        push_cast
        simp [Nat.cast_natAbs]
    _ ≤ 2 ^ g * H ^ g := by
        gcongr
        exact_mod_cast hf.2

variable {F : Type} [Field F] [NumberField F]

private lemma exp_le_lem_90 {y : 𝓞 F} {L : ℝ} (h : logHeightFinrankDef_2 y ≤ L) :
    house (y : F) ≤ Real.exp L := by
  have hpos : 0 < max 1 (house (y : F)) := lt_max_of_lt_left one_pos
  calc house (y : F) ≤ max 1 (house (y : F)) := le_max_right _ _
    _ = Real.exp (logHeightFinrankDef_2 y) := (Real.exp_log hpos).symm
    _ ≤ Real.exp L := Real.exp_le_exp.mpr h

private lemma polynomial_rings_le_lem_534 {a : ℕ} {G G' : ℕ → ℕ} (hGG' : CoreArithmeticNs24 a G G') (g : ℕ) :
    2 * g ≤ G' g := by
  have h_le_hyp_5482 : ∀ b, (b + 2) ^ 2 ≤ G b := fun b =>
    (Nat.pow_le_pow_left (by omega) 2).trans ((Nat.pow_le_pow_right (by omega)
      (by nlinarith [Nat.zero_le a] : 2 ≤ (a + 10) ^ 2)).trans (hGG'.1.2 b))
  have hlt : ∀ b, b ≤ G b := fun b => (by nlinarith : b ≤ (b + 2) ^ 2).trans (h_le_hyp_5482 b)
  have coreArithmeticDef_2274 : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (hlt _)
  calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ G g := h_le_hyp_5482 g
    _ ≤ G (G^[8] g) := hGG'.1.1 (coreArithmeticDef_2274 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := hGG'.2 g

private lemma log_exp_le_lem_52 {a : ℕ} {G G' : ℕ → ℕ} (hGG' : CoreArithmeticNs24 a G G') {g : ℕ} {L : ℝ}
    (hL : 1 ≤ L)
    {y : 𝓞 F} (h : house (y : F) ≤ 2 ^ g * Real.exp L ^ g) : logHeightFinrankDef_2 y ≤ G' g * L := by
  have hB : 1 ≤ (2 : ℝ) ^ g * Real.exp L ^ g :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ (Real.one_le_exp (by linarith)))
  have diff_on_diff_exists_lem_8 : Real.log ((2 : ℝ) ^ g * Real.exp L ^ g) = g * Real.log 2 + g * L := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos
    linarith
  have hG : (2 * g : ℝ) ≤ G' g := by exact_mod_cast polynomial_rings_le_lem_534 hGG' g
  calc logHeightFinrankDef_2 y ≤ Real.log ((2 : ℝ) ^ g * Real.exp L ^ g) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)
    _ = g * Real.log 2 + g * L := diff_on_diff_exists_lem_8
    _ ≤ 2 * g * L := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    _ ≤ G' g * L := mul_le_mul_of_nonneg_right hG (by linarith)

theorem CombinatoricsGraphNs718.PolynomialRingsNs704 : MatrixLinearNs1300 MvpolyPolyCoeffStruct52 := by
  classical
  intro a G G' hGG' γ α f g hf
  refine ⟨fun R _ c => ?_, fun F _ _ c L hL hc => ?_⟩
  · rw [f.as_sum, sum_mem_of_mvpoly_poly_lem_56]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    exact (deg_tot_deg_le_lem c s _).trans ((le_totalDegree hs).trans hf.1)
  have hH : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
  refine ⟨fun a => log_exp_le_lem_52 hGG' hL ?_, fun x hx => log_exp_le_lem_52 hGG' hL ?_⟩
  · rw [f.as_sum, sum_mem_of_mvpoly_poly_lem_56, coeff_sum]
    push_cast
    exact (house_sum_le_sum_house _ _).trans (supp_sum_le_of_mvpoly_poly_lem hf hH _ fun s _ =>
      coeff_deg_abs_le_lem c hH (fun j => exp_le_lem_90 (hc j)) s _ a)
  · rw [f.as_sum, map_sum]
    push_cast
    have core_arithmetic_eq_lem_15176 : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ Real.exp L := fun i =>
      exp_le_lem_90 (by cases i <;> simp [hc, hx])
    exact (house_sum_le_sum_house _ _).trans (supp_sum_le_of_mvpoly_poly_lem hf hH _ fun s _ =>
      deg_abs_le_lem c x core_arithmetic_eq_lem_15176 s _)

end Arithmetic2.V.WittSubspaceNs66

end

end

section

namespace Arithmetic2.V.WittSubspaceNs66

private lemma abs_le_lem_356 (n : ℕ) : 2 * (n + 7) ≤ 2 ^ (n + 6) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 6 = n + 6 + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (n + 6) := Nat.one_le_two_pow
    omega

private lemma core_arithmetic_exists_lem_234 {c E : ℕ} (hc : 2 ≤ c) (hE : 7 ≤ E) : 2 * c * E ≤ c ^ E := by
  obtain ⟨n, rfl⟩ : ∃ n, E = n + 7 := ⟨E - 7, by omega⟩
  have h1 : 2 ^ (n + 6) ≤ c ^ (n + 6) := Nat.pow_le_pow_left hc _
  have h2 := abs_le_lem_356 n
  calc 2 * c * (n + 7) = c * (2 * (n + 7)) := by ring
    _ ≤ c * c ^ (n + 6) := Nat.mul_le_mul_left _ (h2.trans h1)
    _ = c ^ (n + 7) := by ring

private lemma polynomial_rings_le_lem_1388 {y c m E : ℕ} (hy : 2 ≤ y) (hc : 2 ≤ c) (hm : m ≤ c) (hE : 7 ≤ E) :
    (y ^ m * c) ^ E ≤ y ^ c ^ E := by
  have hy1 : 1 ≤ y := by omega
  have h_mem_hyp_4048 : c ≤ y ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hy c)
  calc (y ^ m * c) ^ E = y ^ (m * E) * c ^ E := by rw [mul_pow, pow_mul]
    _ ≤ y ^ (c * E) * (y ^ c) ^ E :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hy1 (Nat.mul_le_mul_right _ hm))
          (Nat.pow_le_pow_left h_mem_hyp_4048 E)
    _ = y ^ (2 * c * E) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ y ^ c ^ E := Nat.pow_le_pow_right hy1 (core_arithmetic_exists_lem_234 hc hE)

private lemma mono_abs_le_lem_32 (a : ℕ) : Monotone (coreArithmeticDef_1626 a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _

private lemma core_arithmetic_le_lem_3440 (a : ℕ) : 7 ≤ (a + 10) ^ 2 :=
  (by norm_num : 7 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)

private lemma core_arithmetic_le_lem_1574 (a i b : ℕ) : 1 ≤ (coreArithmeticDef_1626 a)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact Nat.one_le_pow _ _ (by omega)

private lemma core_arithmetic_le_lem_6480 (a b Q : ℕ) : coreArithmeticDef_1626 a (b + Q) ≤ (Q + 2) ^ coreArithmeticDef_1626 a b := by
  unfold coreArithmeticDef_1626
  have hle : a + (b + Q) + 2 ≤ (Q + 2) ^ 1 * (a + b + 2) := by rw [pow_one]; nlinarith
  exact (Nat.pow_le_pow_left hle _).trans
    (polynomial_rings_le_lem_1388 (by omega) (by omega) (by omega) (core_arithmetic_le_lem_3440 a))

private lemma core_arithmetic_le_lem_510 (a : ℕ) {x y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M) (hx : x ≤ y ^ M) :
    coreArithmeticDef_1626 a x ≤ y ^ coreArithmeticDef_1626 a M := by
  have h_step_hyp_10622 : 2 ≤ y ^ M := hy.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ y) hM)
  have hle : a + y ^ M + 2 ≤ y ^ M * (a + M + 2) := by nlinarith
  calc coreArithmeticDef_1626 a x ≤ coreArithmeticDef_1626 a (y ^ M) := mono_abs_le_lem_32 a hx
    _ = (a + y ^ M + 2) ^ (a + 10) ^ 2 := rfl
    _ ≤ (y ^ M * (a + M + 2)) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left hle _
    _ ≤ y ^ coreArithmeticDef_1626 a M := polynomial_rings_le_lem_1388 hy (by omega) (by omega) (core_arithmetic_le_lem_3440 a)

theorem abs_eq_lem_794 : IsWittSubspaceLePred74 := by
  intro a i b Q
  induction i with
  | zero => simpa using core_arithmetic_le_lem_6480 a b Q
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (coreArithmeticDef_1626 a) (i + 1) b]
    exact core_arithmetic_le_lem_510 a (by omega) (core_arithmetic_le_lem_1574 a i b) ih

end Arithmetic2.V.WittSubspaceNs66

end
