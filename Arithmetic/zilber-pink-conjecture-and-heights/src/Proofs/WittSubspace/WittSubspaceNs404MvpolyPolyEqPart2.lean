module
public import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354Part2
public import Foundations.WittJets.WittJetPolynomialsZmodZmod172Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs404
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

omit [Fact p.Prime] [CharP K p] in
theorem mvpoly_poly_eq_of_prime_lem_14 {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : ArtinGaloisNs1088 p (Fin d) S)
    (Q : CoreArithmeticNs16 K (fun _ : Fin d => m + 1)) :
    WittJetPolynomials.ev K z (rename (fun v : ConvexMeasureNs106 (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q :=
  aeval_rename _ _ _

theorem combinatorics_graph_iff_lem_18 {d : ℕ} {P : MvPolynomial (WittJetPolynomials.V d) K}
    (hP : P ∈ supported K {v : WittJetPolynomials.V d | v.2 ≤ m}) :
    ∃ Q : CoreArithmeticNs16 K (fun _ : Fin d => m + 1),
      rename (fun v : ConvexMeasureNs106 (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v core_arithmetic_eq_lem_15176 => ?_
  exact ⟨⟨v, Nat.lt_succ_of_le (mem_supported.1 hP core_arithmetic_eq_lem_15176)⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type}
  {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)} {μ₁ μ₂ T : ℕ}

theorem poly_dvd_of_witt_mvpoly_lem {P : MvPolynomial (WittJetPolynomials.V 2) K} (hP : WittJetPolynomials.IsValidWittAuxiliaryPolynomial B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣
      WittJetPolynomials.ev K (WittJetPolynomials.arithmeticAction (B' b) ![u ^ e * u', l] + ε) P := by
  rcases lt_or_ge (μ₁ * e) (μ₂ + 2 * T * e) with hM | hM
  · simp [Nat.sub_eq_zero_of_le hM.le]
  obtain ⟨Φ, hΦ, hF0, hU, log_height_le_lem_26⟩ := WittJetPolynomials.polynomial_rings_exists_of_ideal_prime_lem_4 (0 : k)
  simp only [map_zero, sub_zero] at hΦ log_height_le_lem_26
  refine log_height_le_lem_26 _ _ ?_
  haveI := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k)
  change φ (WittJetPolynomials.ev K _ P) ∈ _
  rw [WittJetPolynomials.witt_eq_lem_238]
  set W := WittVector.map (p := p) (φ : k[X] →+* RatFunc k) with hW
  have hk (c : K) : algebraMap K (RatFunc k) c ∈ Φ.F 0 :=
    IsScalarTower.algebraMap_apply K k[X] (RatFunc k) c ▸ hF0 _
  have h_step_hyp_44304 (a) : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (W a) := fun j _ => by rw [zero_mul]; exact hF0 (a.coeff j)
  have h_mem_hyp_1632 (i j) : (W (ε i)).coeff j ∈ Φ.F (-((e + m + 1 : ℕ) : ℤ) * (p : ℤ) ^ j) := by
    obtain ⟨c, hc⟩ := hε i j
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (hF0 c)
    rw [← map_pow (algebraMap k[X] (RatFunc k)), ← map_mul, ← hc] at h
    rw [show -((e + m + 1 : ℕ) : ℤ) * (p : ℤ) ^ j = ((e + m + 1) * p ^ j : ℕ) * -1 + 0 by
      push_cast; ring]
    exact h
  have matrix_linear_exists_lem_288 : (fun i => W ((WittJetPolynomials.arithmeticAction (B' b) ![u ^ e * u', l] + ε) i)) = WittJetPolynomials.arithmeticAction (B' b)
      (fun i => W u ^ ![e, 0] i * ![W u', W l] i + WittJetPolynomials.arithmeticAction B (fun i => W (ε i)) i) := by
    rw [WittJetPolynomials.matrix_eq_zero_lem_80, WittJetPolynomials.core_arithmetic_eq_lem_6568, hB, WittJetPolynomials.core_arithmetic_eq_lem_248]
    funext i
    rw [Pi.add_apply, map_add, hW, WittJetPolynomials.matrix_linear_eq_lem_50]
    congr 2
    funext i
    fin_cases i <;> simp
  have hsum : ∑ i, ![e, 0] i = e := by simp [Fin.sum_univ_two]
  have key := WittJetPolynomials.WittSubspaceNs974.sum_eq_lem_20 (Z := W u) (S := ![W u', W l]) (η := WittJetPolynomials.arithmeticAction B fun i => W (ε i))
    (e := ![e, 0]) (i0 := 0) (E := e + m + 1) hΦ hk hP b he (fun i => by fin_cases i <;> simp)
    (h_step_hyp_44304 u) (show algebraMap k[X] (RatFunc k) (u.coeff 0) = _ by rw [hu])
    (fun i => by fin_cases i <;> exact h_step_hyp_44304 _) (fun i => by fin_cases i; exacts [hU _ hu', hU _ hl])
    (fun i => WittJetPolynomials.LinearRecurrenceNs54.arithmeticAction hk B (fun i j _ => h_mem_hyp_1632 i j) i) (by rwa [hsum])
  rw [hsum, ← matrix_linear_exists_lem_288] at key
  exact key

def wt (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : CombinatoricsGraphNs4 dep) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) I

theorem poly_prop_of_witt_lem [Infinite k] {Q : CoreArithmeticNs16 K (fun _ : Fin 2 => m + 1)}
    (hP : WittJetPolynomials.IsValidWittAuxiliaryPolynomial B' m μ₁ μ₂ T (rename (fun v : ConvexMeasureNs106 (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : CombinatoricsGraphNs4 (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (WittJetPolynomials.arithmeticAction (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  let w : ConvexMeasureNs106 (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp only [w, wt, Finsupp.weight_apply, Finsupp.mul_sum, smul_eq_mul]
    exact Finsupp.sum_congr fun v _ => by ring
  have hG : ev K _ (WittJetPolynomials.arithmeticAction (B' b) ![u ^ e * u', l]) (D p K I Q) = (MvPolynomial.map
      (ev K _ (WittJetPolynomials.arithmeticAction (B' b) ![u ^ e * u', l])).toRingHom (core_arithmetic_eq_of_prime_lem_4 p _ K Q)).coeff I := by
    rw [coeff_map, coeff_eq_lem_280]
    rfl
  rw [← hwt, hG]
  refine WittJetPolynomials.coeff_dvd_of_mvpoly_poly_lem_2 w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : ArtinGaloisNs1088 p (Fin 2) k[X] := fun i => WittVector.mk p fun j => if h : j < m + 1 then
    Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have h_deriv_coeff_eq_hyp_2 (i j) : Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j := by
    rw [hε, WittVector.coeff_mk]
    split_ifs <;> simp
  have h_abs_hyp_36 (J : CombinatoricsGraphNs4 (fun _ : Fin 2 => m + 1)) : ev K _ ε (monomial J 1) =
      ∏ v ∈ J.support, (Polynomial.X ^ w v * Polynomial.C (ξ v)) ^ J v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hε, WittVector.coeff_mk, dif_pos v.2]
    all_goals rfl
  have hdvd := poly_dvd_of_witt_mvpoly_lem hP b hB he hu hu' hl h_deriv_coeff_eq_hyp_2
  rw [mvpoly_poly_eq_of_prime_lem_14, deriv_sum_eq_of_mvpoly_poly_lem_4 _ ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  rw [h_abs_hyp_36]
  all_goals rfl

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs404
