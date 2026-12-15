module
public import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
public import Foundations.WittJets.WittJetPolynomialsZmodZmod172

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs404
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

omit [Fact p.Prime] [CharP K p] in
theorem mvpoly_poly_eq_of_prime_lem_14 {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : ArtinGaloisNs1088 p (Fin d) S)
    (Q : CoreArithmeticNs16 K (fun _ : Fin d => m + 1)) :
    WittJetPolynomials.ev K z (rename (fun v : ConvexMeasureNs106 (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q := by
  rw [WittJetPolynomials.ev, aeval_rename]
  rfl

theorem combinatorics_graph_iff_lem_18 {d : ℕ} {P : MvPolynomial (WittJetPolynomials.V d) K} (hP : P ∈ supported K {v : WittJetPolynomials.V d | v.2 ≤ m}) :
    ∃ Q : CoreArithmeticNs16 K (fun _ : Fin d => m + 1), rename (fun v : ConvexMeasureNs106 (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v core_arithmetic_eq_lem_15176 => ?_
  have hvm : v.2 ≤ m := mem_supported.1 hP core_arithmetic_eq_lem_15176
  exact ⟨⟨v, Nat.lt_succ_of_le hvm⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type} {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)}
  {μ₁ μ₂ T : ℕ}

theorem poly_dvd_of_witt_mvpoly_lem {P : MvPolynomial (WittJetPolynomials.V 2) K} (hP : WittJetPolynomials.IsValidWittAuxiliaryPolynomial B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣ WittJetPolynomials.ev K (WittJetPolynomials.arithmeticAction (B' b) ![u ^ e * u', l] + ε) P := by
  by_cases hM : μ₂ + 2 * T * e ≤ μ₁ * e
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, matrix_linear_eq_of_mvpoly_poly_lem_444, hunit, hdvd⟩ := WittJetPolynomials.polynomial_rings_exists_of_ideal_prime_lem_4 (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact matrix_linear_eq_of_mvpoly_poly_lem_444 _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have h_cont_hyp_88 : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have h_step_hyp_44304 : ∀ a, WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (W a) := fun a j _ => by rw [h_cont_hyp_88, zero_mul]; exact matrix_linear_eq_of_mvpoly_poly_lem_444 _
  have hsum : ∑ i, (![e, 0] : Fin 2 → ℕ) i = e := by simp
  have matrix_linear_exists_lem_288 : (fun i => W ((WittJetPolynomials.arithmeticAction (B' b) ![u ^ e * u', l] + ε) i)) = WittJetPolynomials.arithmeticAction (B' b)
      (fun i => W u ^ (![e, 0] : Fin 2 → ℕ) i * ![W u', W l] i + WittJetPolynomials.arithmeticAction B (fun i => W (ε i)) i) := by
    rw [WittJetPolynomials.matrix_eq_zero_lem_80, WittJetPolynomials.core_arithmetic_eq_lem_6568, hB, WittJetPolynomials.core_arithmetic_eq_lem_248]
    funext i
    rw [Pi.add_apply, map_add, hW, WittJetPolynomials.matrix_linear_eq_lem_50]
    congr 2
    funext i
    fin_cases i <;> simp
  have key := WittJetPolynomials.WittSubspaceNs974.sum_eq_lem_20 (Z := W u) (S := ![W u', W l]) (η := WittJetPolynomials.arithmeticAction B fun i => W (ε i)) hΦ hk hP b
    (e := ![e, 0]) (i0 := 0) he (E := e + m + 1) (fun i => by fin_cases i <;> simp) (h_step_hyp_44304 u) (by rw [h_cont_hyp_88, hu])
    (fun i => by fin_cases i <;> exact h_step_hyp_44304 _)
    (fun i => by
      fin_cases i
      · exact hunit _ hu'
      · exact hunit _ hl)
    (fun i => WittJetPolynomials.LinearRecurrenceNs54.arithmeticAction hk B (fun i j _ => ?_) i) (by rwa [hsum])
  · rw [hsum, ← matrix_linear_exists_lem_288] at key
    have := WittJetPolynomials.witt_eq_lem_238 φ (WittJetPolynomials.arithmeticAction (B' b) ![u ^ e * u', l] + ε) P
    rw [← this] at key
    exact key
  · obtain ⟨c, hc⟩ := hε i j
    rw [h_cont_hyp_88, hc, map_mul, map_pow]
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (matrix_linear_eq_of_mvpoly_poly_lem_444 c)
    convert h using 2
    push_cast; ring

def wt (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : CombinatoricsGraphNs4 dep) : ℕ := Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) I

theorem poly_prop_of_witt_lem [Infinite k] {Q : CoreArithmeticNs16 K (fun _ : Fin 2 => m + 1)}
    (hP : WittJetPolynomials.IsValidWittAuxiliaryPolynomial B' m μ₁ μ₂ T (rename (fun v : ConvexMeasureNs106 (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : CombinatoricsGraphNs4 (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (WittJetPolynomials.arithmeticAction (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  set x : ArtinGaloisNs1088 p (Fin 2) k[X] := WittJetPolynomials.arithmeticAction (B' b) ![u ^ e * u', l] with hx
  set w : ConvexMeasureNs106 (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2 with hw
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp [hw, wt, Finsupp.weight_apply, Finsupp.mul_sum, mul_left_comm]
  rw [← hwt]
  have hG : ev K _ x (D p K I Q) =
      (MvPolynomial.map (ev K (fun _ : Fin 2 => m + 1) x).toRingHom (core_arithmetic_eq_of_prime_lem_4 p _ K Q)).coeff I := by
    rw [coeff_map, coeff_eq_lem_280]; rfl
  rw [hG]
  refine WittJetPolynomials.coeff_dvd_of_mvpoly_poly_lem_2 w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : ArtinGaloisNs1088 p (Fin 2) k[X] := fun i => WittVector.mk p fun j =>
    if h : j < m + 1 then Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have h_step_hyp_24152 : ∀ v : ConvexMeasureNs106 (fun _ : Fin 2 => m + 1),
      (ε v.1.1).coeff v.1.2 = Polynomial.X ^ w v * Polynomial.C (ξ v) := fun v => by
    rw [hε, WittVector.coeff_mk, dite_eq_left v.2]
    rfl
  have hdvd := poly_dvd_of_witt_mvpoly_lem hP b hB he hu hu' hl (ε := ε) fun i j => by
    rw [hε, WittVector.coeff_mk]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  rw [mvpoly_poly_eq_of_prime_lem_14, deriv_sum_eq_of_mvpoly_poly_lem_4 x ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  congr 1
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.prod_congr rfl fun v _ => by rw [h_step_hyp_24152]

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs404
