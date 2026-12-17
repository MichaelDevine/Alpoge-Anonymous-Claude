import Proofs.NumberField.NumberFieldMvpolyPoly41
import Proofs.MvPolynomial.MvpolyPolyMatrixIff
import Proofs.NumberField.NumberFieldMvpolyMatrix6

noncomputable section
namespace aux_sym_5167.D
open NumberField Polynomial aux_sym_4249
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section Derivative
variable {R : Type} [CommRing R]

def mvpolyCoeffSumDef_19 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def mvpolyDef_147 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * mvpolyCoeffSumDef_19 0 G + C (MvPolynomial.C β) * mvpolyCoeffSumDef_19 1 G + C lam * derivative G

theorem aux_eq_lem_11977 {K : Type} [Field K] (G : (AuxStruct153 K)[X]) (α β : K) (lam : AuxStruct153 K) : mvpolyDef_147 G α β lam = aux_sym_9992 G α β lam :=
  rfl

theorem mvpoly_coeff_eq_lem_31 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (mvpolyCoeffSumDef_19 i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  rw [mvpolyCoeffSumDef_19, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, map_zero]

theorem mvpoly_coeff_eq_lem_63 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (mvpolyDef_147 G α β lam).coeff j = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) + lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [mvpolyDef_147, Polynomial.coeff_add, Polynomial.coeff_C_mul, mvpoly_coeff_eq_lem_31, Polynomial.coeff_derivative]

theorem mvpoly_of_ring_hom_lem_6 {S : Type} [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) :
    (mvpolyDef_147 G α β lam).map (MvPolynomial.map f) =
      mvpolyDef_147 (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [Polynomial.coeff_map, mvpoly_coeff_eq_lem_63, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.pderiv_map,
    map_natCast, map_one]

private theorem coeff_lem_54 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : AuxNs6769 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc]
    have := (hG.hom (i + 1) hi).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : R) + 1))
    rw [add_zero, show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub] at this
    exact this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem coeff_eq_zero_lem_59 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : AuxNs6769 a N G) {i : ℕ}
    (hi : N ≤ i) : (derivative G).coeff i = 0 := by
  rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem coeff_eq_zero_of_mvpoly_lem_6 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : AuxNs6769 a N G) {α β : R}
    {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) : (mvpolyDef_147 G α β lam).coeff i = 0 := by
  have hc0 : G.coeff (i + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)
  have hp : ∀ k : Fin 2, MvPolynomial.pderiv k (G.coeff i) = 0 := by
    intro k
    rcases eq_or_lt_of_le hi with h | h
    · rw [← h, ← hG.deg, hG.monic.coeff_natDegree]
      exact Derivation.map_one_eq_zero _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h), map_zero]
  rw [mvpoly_coeff_eq_lem_63, hp 0, hp 1, hc0]
  simp

private theorem of_mvpoly_lem_273 {φ : MvPolynomial (Fin 2) R} {m n : ℕ} (h : φ.IsHomogeneous m) (e : m = n) :
    φ.IsHomogeneous n :=
  e ▸ h

theorem coeff_of_mvpoly_lem_14 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : AuxNs6769 a N G) (ha : 1 ≤ a)
    {lam : MvPolynomial (Fin 2) R} (aux_sym_6910 : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((mvpolyDef_147 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rw [mvpoly_coeff_eq_lem_63]
  by_cases hi : i < N
  · obtain ⟨q, rfl⟩ : ∃ q, N = i + 1 + q := ⟨N - i - 1, by omega⟩
    have e1 : a * (i + 1 + q - i) = a * i + a + a * q - a * i := by
      rw [show i + 1 + q - i = q + 1 by omega]
      ring_nf
      omega
    have e2 : a * (i + 1 + q) = a * i + a + a * q := by ring
    have aux_sym_7858 : a * (i + 1 + q - (i + 1)) = a * q := by rw [show i + 1 + q - (i + 1) = q by omega]
    have h_step_28050 := hG.hom i (by omega)
    have aux_sym_4939 := hG.hom (i + 1) (by omega)
    rw [aux_sym_7858] at aux_sym_4939
    rw [e1] at h_step_28050
    have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc, e2]
    generalize a * i = x at *
    generalize a * q = y at *
    have t1 := of_mvpoly_lem_273 ((MvPolynomial.isHomogeneous_C _ α).mul (h_step_28050.pderiv (i := 0)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have t2 := of_mvpoly_lem_273 ((MvPolynomial.isHomogeneous_C _ β).mul (h_step_28050.pderiv (i := 1)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have aux_sym_9222 := of_mvpoly_lem_273 (aux_sym_6910.mul (aux_sym_4939.mul (MvPolynomial.isHomogeneous_C _ ((i : R) + 1))))
      (show a - 1 + (y + 0) = x + a + y - 1 - x by omega)
    exact (t1.add t2).add aux_sym_9222
  · rw [← mvpoly_coeff_eq_lem_63, coeff_eq_zero_of_mvpoly_lem_6 hG (not_lt.1 hi)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem aux_lem_17807 {K : Type} [Field K] {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) : AuxNs6769 a N G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem aux_lem_19187 {K : Type} [Field K] {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) :
    (aux_sym_81 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  of_coeff_lem_3 hG (coeff_lem_54 (aux_lem_17807 hG))
    (fun i hi => coeff_eq_zero_lem_59 (aux_lem_17807 hG) (by have := Nat.lt_of_mul_lt_mul_left hi; omega))

theorem aux_lem_15506 {K : Type} [Field K] {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) (ha : 1 ≤ a)
    {lam : AuxStruct153 K} (aux_sym_6910 : lam.IsHomogeneous (a - 1)) (α β : K) :
    (aux_sym_81 G (aux_sym_9992 G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  rw [← aux_eq_lem_11977]
  refine of_coeff_lem_3 hG (coeff_of_mvpoly_lem_14 (aux_lem_17807 hG) ha aux_sym_6910 α β) (fun i hi => ?_)
  refine coeff_eq_zero_of_mvpoly_lem_6 (aux_lem_17807 hG) ?_
  by_contra h
  have h1 := Nat.mul_le_mul_left a (show i + 1 ≤ N by omega)
  rw [Nat.mul_add, mul_one] at h1
  generalize a * i = x at *
  generalize a * N = y at *
  omega

end Derivative

section AuxNs6858
variable {F : Type} [Field F] [NumberField F]

private theorem aux_eq_zero_lem_1931 : house (0 : F) = 0 := by simp [house]

private theorem sum_le_of_finset_lem_118 {ι : Type} (s : Finset ι) (f : ι → F) : house (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_1931]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (house_add_le _ _).trans (add_le_add_right ih _)

private theorem aux_le_lem_7142 (n : ℕ) : house (n : F) ≤ n := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).2 fun φ => ?_
  have : (canonicalEmbedding F (n : F)) φ = (n : ℂ) := by simp
  rw [this, Complex.norm_natCast]

private theorem exp_le_lem_292 {x : F} {b : ℝ} (h : Real.log (max 1 (house x)) ≤ b) : house x ≤ Real.exp b := by
  calc house x ≤ max 1 (house x) := le_max_right _ _
    _ = Real.exp (Real.log (max 1 (house x))) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem log_le_lem_122 (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem log_card_le_of_finset_lem {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  have h1 : house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
    refine (sum_le_of_finset_lem_118 s f).trans ?_
    calc ∑ i ∈ s, house (f i) ≤ ∑ _i ∈ s, Real.exp b := Finset.sum_le_sum fun i hi => exp_le_lem_292 (h i hi)
      _ = s.card * Real.exp b := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : max 1 (house (∑ i ∈ s, f i)) ≤ (s.card + 1) * Real.exp b := by
    have := Real.one_le_exp hb
    refine max_le ?_ ?_ <;> nlinarith [Real.exp_pos b]
  calc Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ Real.log ((s.card + 1) * Real.exp b) :=
        Real.log_le_log (by positivity) h2
    _ = Real.log (s.card + 1) + b := by rw [Real.log_mul (by positivity) (Real.exp_pos b).ne', Real.log_exp]
    _ ≤ b + s.card := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s.card + 1 by positivity)
        linarith

theorem log_le_lem_251 {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  have := log_card_le_of_finset_lem (Finset.univ : Finset (Fin 2)) ![x, y] hb (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using this

theorem log_le_lem_648 (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  have h := aux_le_lem_7142 (F := F) n
  calc Real.log (max 1 (house (n : F))) ≤ Real.log (max 1 (n : ℝ)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl h)
    _ ≤ max 1 (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ n := by rcases le_total (1 : ℝ) n with h' | h' <;> simp [h']

private theorem aux_le_lem_8643 {R : Type} [CommRing R] {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    P.support.card ≤ n + 1 := by
  have hsub : P.support ⊆ (Finset.range (n + 1)).image (fun j => Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
    intro m hm
    have h := aux_sym_7882 hP hm
    rw [Finset.mem_image]
    refine ⟨m 1, Finset.mem_range.2 (by omega), ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem aux_le_lem_2215 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : AuxNs6769 a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : m 0 + m 1 ≤ a * N := by
  by_cases hi : i ≤ N
  · rw [aux_sym_7882 (hG.hom i hi) hm]
    exact Nat.mul_le_mul_left a (Nat.sub_le N i)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem log_coeff_le_of_mvpoly_lem_6 {a N : ℕ} {aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : AuxNs6769 a N aux_sym_5294) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (aux_sym_4071 : ∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative aux_sym_5294).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
  rw [Polynomial.coeff_derivative, hc, mul_comm, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have h1 := log_le_lem_122 ((i : F) + 1) (((aux_sym_5294.coeff (i + 1)).coeff m : 𝓞 F) : F)
    have h3 : Real.log (max 1 (house ((i : F) + 1))) ≤ N := by
      have := log_le_lem_648 (F := F) (i + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hi)
    push_cast
    linarith [aux_sym_4071 (i + 1) m]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    have h0 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [aux_eq_zero_lem_1931]
    simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
    rw [h0]
    positivity

theorem log_eq_zero_lem_5 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [aux_eq_zero_lem_1931]

theorem log_le_lem_130 (x y : 𝓞 F) : Real.log (max 1 (house ((x * y : 𝓞 F) : F))) ≤
    Real.log (max 1 (house ((x : 𝓞 F) : F))) + Real.log (max 1 (house ((y : 𝓞 F) : F))) := by
  have h : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := map_mul (algebraMap (𝓞 F) F) x y
  rw [h]
  exact log_le_lem_122 _ _

theorem log_le_lem_798 {x y : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house ((x : 𝓞 F) : F))) ≤ b)
    (hy : Real.log (max 1 (house ((y : 𝓞 F) : F))) ≤ b) : Real.log (max 1 (house ((x + y : 𝓞 F) : F))) ≤ b + 2 := by
  have h : ((x + y : 𝓞 F) : F) = (x : F) + (y : F) := map_add (algebraMap (𝓞 F) F) x y
  rw [h]
  exact log_le_lem_251 hb hx hy

theorem log_card_le_of_finset_lem_11 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house ((f i : 𝓞 F) : F))) ≤ b) :
    Real.log (max 1 (house ((∑ i ∈ s, f i : 𝓞 F) : F))) ≤ b + s.card := by
  have h' : ((∑ i ∈ s, f i : 𝓞 F) : F) = ∑ i ∈ s, ((f i : 𝓞 F) : F) := map_sum (algebraMap (𝓞 F) F) f s
  rw [h']
  exact log_card_le_of_finset_lem s _ hb h

theorem log_le_lem_643 (n : ℕ) : Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  have h : (((n : 𝓞 F) + 1 : 𝓞 F) : F) = ((n + 1 : ℕ) : F) := by
    rw [← Nat.cast_succ]
    exact map_natCast (algebraMap (𝓞 F) F) (n + 1)
  rw [h]
  exact_mod_cast log_le_lem_648 (F := F) (n + 1)

theorem log_coeff_le_of_mvpoly_lem {a N : ℕ} {aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : AuxNs6769 a N aux_sym_5294) (ha : 1 ≤ a)
    {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} (aux_sym_6910 : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (aux_sym_4071 : ∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ) (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((mvpolyDef_147 aux_sym_5294 α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set b : ℝ := 2 * Λ + ((a : ℝ) * N + N + a) with hb
  have aux_sym_989 : 0 ≤ b := by positivity
  have haN : 0 ≤ (a : ℝ) * N := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (aux_sym_5294.coeff i)).coeff m : 𝓞 F) : F))) ≤ b := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (aux_sym_5294.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, log_eq_zero_lem_5]
      exact aux_sym_989
    · have hmem : m + Finsupp.single k 1 ∈ (aux_sym_5294.coeff i).support := MvPolynomial.mem_support_iff.2 hc
      have aux_sym_8921 := aux_le_lem_2215 hG i hmem
      have aux_sym_1068 : m k + 1 ≤ a * N := by
        fin_cases k <;> simp at aux_sym_8921 ⊢ <;> omega
      have h1 := log_le_lem_130 γ ((aux_sym_5294.coeff i).coeff (m + Finsupp.single k 1) * ((m k : 𝓞 F) + 1))
      have h2 := log_le_lem_130 ((aux_sym_5294.coeff i).coeff (m + Finsupp.single k 1)) ((m k : 𝓞 F) + 1)
      have h3 := log_le_lem_643 (F := F) (m k)
      have h4 : ((m k : ℕ) : ℝ) + 1 ≤ (a : ℝ) * N := by exact_mod_cast aux_sym_1068
      linarith [aux_sym_4071 i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (aux_sym_5294.coeff (i + 1) * ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m :
      𝓞 F) : F))) ≤ b + 2 := by
    have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
    rw [hc]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := aux_le_lem_8643 aux_sym_6910
      exact_mod_cast (show lam.support.card ≤ a by omega)
    have hs := log_card_le_of_finset_lem_11 lam.support
      (fun v => (MvPolynomial.monomial v (lam.coeff v) * (aux_sym_5294.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m)
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with aux_sym_6589
    · rw [mul_comm (aux_sym_5294.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have h1 := log_le_lem_130 (lam.coeff v) (((i : 𝓞 F) + 1) * (aux_sym_5294.coeff (i + 1)).coeff (m - v))
        have h2 := log_le_lem_130 ((i : 𝓞 F) + 1) ((aux_sym_5294.coeff (i + 1)).coeff (m - v))
        have h3 := log_le_lem_643 (F := F) i
        have h4 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        linarith [hl v, aux_sym_4071 (i + 1) (m - v)]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
        simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
        rw [log_eq_zero_lem_5]
        positivity
    · rw [log_eq_zero_lem_5]
      positivity
  rw [mvpoly_coeff_eq_lem_63, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  have h12 := log_le_lem_798 aux_sym_989 (hT 0 α hα) (hT 1 β hβ)
  have h_step_32624 := log_le_lem_798 (by positivity) h12 hL
  have hcast : ((a * N + N + a + 4 : ℕ) : ℝ) = (a : ℝ) * N + N + a + 4 := by push_cast; ring
  rw [hcast]
  linarith

end AuxNs6858

section Main

private theorem of_mvpoly_ring_hom_lem_14 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem mvpoly_eq_of_witt_number_field_lem {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    wittNumberFieldMvpolyDef_8 σ G = G.map (MvPolynomial.map (aux_decl_983.comp σ)) := by
  rw [wittNumberFieldMvpolyDef_8, Polynomial.map_map]
  congr 1
  ext <;> simp

def auxDef_10432 (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def auxDef_10309 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * auxDef_10432 a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * auxDef_10432 a N + 3)

theorem aux_lem_30315 {cr : ℕ → ℕ → ℕ → ℕ} (hrk : numberFieldMatrixFinrankDef) (aux_sym_5060 : mvpolyPolyRingHomDef_10) (aux_sym_2965 : numberFieldMvpolyPolyDef_12 cr) :
    wittNumberFieldMvpolyDef_18 (auxDef_10309 cr) := by
  intro a N d F _ _ hd aux_sym_5294 α₁ β₁ h_step_20242 Λ hΛ h_step_41516 h_step_9309 aux_sym_3145 aux_sym_4071 h_step_45747 h_step_38914 aux_sym_446
  classical
  have h_step_18950 : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have hS : auxDef_10432 a N = e + D := by rw [auxDef_10432, he, hD]
  have h_step_47238 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294)) =
      aux_sym_81 (aux_sym_5294.map (MvPolynomial.map f)) (derivative (aux_sym_5294.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [aux_sym_5060 (𝓞 F) K f aux_sym_5294 (derivative aux_sym_5294) h_step_41516.monic, Polynomial.derivative_map]
    rfl
  have h_step_40766 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (mvpolyNormDef_2 aux_sym_5294 (mvpolyDef_147 aux_sym_5294 α₁ β₁ h_step_20242)) =
      aux_sym_81 (aux_sym_5294.map (MvPolynomial.map f)) (aux_sym_9992 (aux_sym_5294.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f h_step_20242)) := by
    intro K _ f
    rw [aux_sym_5060 (𝓞 F) K f aux_sym_5294 _ h_step_41516.monic, mvpoly_of_ring_hom_lem_6]
    rfl
  have h_step_4153 := h_step_47238 F (algebraMap (𝓞 F) F)
  have h_step_48871 := h_step_40766 F (algebraMap (𝓞 F) F)
  have h_step_55082 := aux_lem_19187 h_step_9309.form
  have h_step_44859 := aux_lem_15506 h_step_9309.form h_step_9309.a1 h_step_9309.aux_sym_6910 (α₁ : F) (β₁ : F)
  rw [hD] at h_step_55082
  rw [he] at h_step_44859
  have h_step_23897 : (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294)).IsHomogeneous D := of_mvpoly_ring_hom_lem_14 h_step_18950 (by rw [h_step_4153]; exact h_step_55082)
  have h_step_48594 : (mvpolyNormDef_2 aux_sym_5294 (mvpolyDef_147 aux_sym_5294 α₁ β₁ h_step_20242)).IsHomogeneous e :=
    of_mvpoly_ring_hom_lem_14 h_step_18950 (by rw [h_step_48871]; exact h_step_44859)
  have h_step_730 : h_step_20242.IsHomogeneous (a - 1) := of_mvpoly_ring_hom_lem_14 h_step_18950 h_step_9309.aux_sym_6910
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB0 : (0 : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have h_step_14704 : 0 ≤ L := by positivity
  have h_step_26407 : ∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := aux_sym_4071 i m
    linarith
  have h_step_35226 := aux_sym_2965 a N d F hd aux_sym_5294 (derivative aux_sym_5294) L h_step_14704 h_step_41516
    ((Polynomial.natDegree_derivative_le aux_sym_5294).trans (by rw [h_step_41516.deg]; omega))
    (fun i => (coeff_lem_54 h_step_41516 i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    h_step_26407 (fun i m => by have := log_coeff_le_of_mvpoly_lem_6 h_step_41516 hΛ aux_sym_4071 i m; linarith)
  have h_step_34249 := aux_sym_2965 a N d F hd aux_sym_5294 (mvpolyDef_147 aux_sym_5294 α₁ β₁ h_step_20242) L h_step_14704 h_step_41516
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => coeff_eq_zero_of_mvpoly_lem_6 h_step_41516 hi.le)
    (fun i => (coeff_of_mvpoly_lem_14 h_step_41516 h_step_9309.a1 h_step_730 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    h_step_26407 (fun i m => by have := log_coeff_le_of_mvpoly_lem h_step_41516 h_step_9309.a1 h_step_730 hΛ aux_sym_4071 h_step_45747 h_step_38914 aux_sym_446 i m; linarith)
  set l : ℝ := (cr a N d : ℝ) * (1 + L) with hl
  have h_step_17229 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((aux_sym_3584 P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := coeff_eq_of_mvpoly_lem_75 hP k
    rw [hm]
    exact hb m
  set A := matrixCoeffDef_5 e D (aux_sym_3584 (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294))) (aux_sym_3584 (mvpolyNormDef_2 aux_sym_5294 (mvpolyDef_147 aux_sym_5294 α₁ β₁ h_step_20242)))
    with hA
  have h_step_51502 : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, matrixCoeffDef_5, Matrix.of_apply, polyDef_186, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_step_23897 h_step_35226 _
      · rw [log_eq_zero_lem_5]
        exact h_step_17229
    | right j =>
      simp only [hA, matrixCoeffDef_5, Matrix.of_apply, polyDef_186, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_step_48594 h_step_34249 _
      · rw [log_eq_zero_lem_5]
        exact h_step_17229
  obtain ⟨E₁, h_step_20940, h_step_45851, h_step_50285⟩ := hrk d F hd (e + D) (e + D) A l h_step_17229 h_step_51502
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (aux_sym_3584 (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294))).coeff D
    with hA₀
  obtain ⟨E₂, h_step_26162, h_step_40999, h_step_11561⟩ := hrk d F hd 1 1 A₀ l h_step_17229 (fun _ _ => hentry _ _ h_step_23897 h_step_35226 D)
  refine ⟨E₁ * E₂, mul_ne_zero h_step_20940 h_step_26162, ?_, ?_⟩
  ·
    have hw : (1 : ℝ) ≤ 1 + Λ := by linarith
    have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have aux_sym_7333 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have h_step_20444 : (0 : ℝ) ≤ (cr a N d : ℝ) := Nat.cast_nonneg _
    set C : ℝ := (cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) with hC
    have aux_sym_9176 : 0 ≤ C := by positivity
    have h_step_25284 : l ≤ C * (1 + Λ) := by
      have h1 : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by
        rw [hL]
        nlinarith
      calc l = (cr a N d : ℝ) * (1 + L) := rfl
        _ ≤ (cr a N d : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left h1 h_step_20444
        _ = C * (1 + Λ) := by rw [hC]; ring
    have h_step_28299 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have h_step_11388 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : aux_sym_17 E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h_step_45851.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : aux_sym_17 E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h_step_40999.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((auxDef_10309 cr a N d : ℕ) : ℝ) = (d : ℝ) * (2 * ((e + D : ℕ) : ℝ) + 2) *
        ((cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [auxDef_10309, hS]
      push_cast
      ring
    calc aux_sym_17 (E₁ * E₂) ≤ aux_sym_17 E₁ + aux_sym_17 E₂ := aux_sym_349.aux_le_lem_3195 _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((auxDef_10309 cr a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG, hC]
        push_cast
        ring
  ·
    intro p _ σ h_step_43532 _ h h_step_23650 h_step_269
    set φp : 𝓞 F →+* aux_sym_7932 p := aux_decl_983.comp σ with h_step_7634
    have h_step_11928 : ((E₁ : ℤ) : aux_sym_7932 p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (aux_sym_7932 p) p] at h0
      exact h_step_43532 (dvd_mul_of_dvd_left h0 _)
    have h_step_30445 : ((E₂ : ℤ) : aux_sym_7932 p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (aux_sym_7932 p) p] at h0
      exact h_step_43532 (dvd_mul_of_dvd_right h0 _)
    have h_step_23599 := mvpoly_eq_of_witt_number_field_lem σ aux_sym_5294
    have h_step_49276 : MvPolynomial.map φp (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294)) =
        aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (derivative (wittNumberFieldMvpolyDef_8 σ aux_sym_5294)) := by
      rw [h_step_23599]
      exact h_step_47238 (aux_sym_7932 p) φp
    have h_step_49419 : MvPolynomial.map φp (mvpolyNormDef_2 aux_sym_5294 (mvpolyDef_147 aux_sym_5294 α₁ β₁ h_step_20242)) = aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294)
        (aux_sym_9992 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (aux_decl_983 (σ α₁)) (aux_decl_983 (σ β₁)) (h_step_20242.map (aux_decl_983.comp σ))) := by
      rw [h_step_23599]
      exact h_step_40766 (aux_sym_7932 p) φp
    rw [← h_step_49276] at h_step_23650
    rw [← h_step_49419] at h_step_269
    have h_step_17678 := h_step_23897.map φp
    have h_step_34013 := h_step_48594.map φp
    have h_step_9614 : algebraMap (𝓞 F) F ((aux_sym_3584 (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, mvpoly_eq_of_ring_hom_lem_14, h_step_4153, ← mvpoly_coeff_eq_lem_21 h_step_55082]
      exact aux_sym_3145
    have h_step_43323 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294))) ≠ 0 := by
      rw [mvpoly_coeff_eq_lem_21 h_step_17678, ← mvpoly_eq_of_ring_hom_lem_14, Polynomial.coeff_map]
      intro h0
      have hr := h_step_11561 (aux_sym_7932 p) φp h_step_30445
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using h_step_9614)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have aux_sym_6640 := mvpoly_poly_le_of_eval_lem h_step_17678 h_step_43323 h_step_23650
    have h_step_41902 : aux_sym_3584 (MvPolynomial.map φp (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294))) ≠ 0 := by
      intro h0
      apply h_step_43323
      rw [mvpoly_coeff_eq_lem_21 h_step_17678, h0, Polynomial.coeff_zero]
    have hD1 := poly_le_lem_53 (e := e) ((poly_le_of_mvpoly_lem_2 _).trans h_step_17678.totalDegree_le) h_step_41902
      ((poly_le_of_mvpoly_lem_2 _).trans h_step_34013.totalDegree_le) (map_dvd aux_sym_3584 h_step_23650) (map_dvd aux_sym_3584 h_step_269)
    have h_step_35244 : A.map φp = matrixCoeffDef_5 e D (aux_sym_3584 (MvPolynomial.map φp (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294))))
        (aux_sym_3584 (MvPolynomial.map φp (mvpolyNormDef_2 aux_sym_5294 (mvpolyDef_147 aux_sym_5294 α₁ β₁ h_step_20242)))) := by
      rw [hA, eq_of_poly_ring_hom_lem_53, mvpoly_eq_of_ring_hom_lem_14, mvpoly_eq_of_ring_hom_lem_14]
    have hAF : A.map (algebraMap (𝓞 F) F) = matrixCoeffDef_5 e D
        (aux_sym_3584 (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))))
        (aux_sym_3584 (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (aux_sym_9992 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, eq_of_poly_ring_hom_lem_53, mvpoly_eq_of_ring_hom_lem_14, mvpoly_eq_of_ring_hom_lem_14, h_step_4153, h_step_48871]
    have hcF : (aux_sym_3584 (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)))).coeff D ≠ 0 := by
      rw [← mvpoly_coeff_eq_lem_21 h_step_55082]
      exact aux_sym_3145
    have h_step_44505 : (aux_sym_3584 (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((poly_le_of_mvpoly_lem_2 _).trans h_step_55082.totalDegree_le) hcF
    have h_step_9508 : aux_sym_3584 (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have aux_sym_8433 := poly_le_lem_86 (e := e) h_step_44505 h_step_9508 ((poly_le_of_mvpoly_lem_2 _).trans h_step_44859.totalDegree_le)
    have hC := poly_lt_of_mvpoly_lem_3 h_step_55082 h_step_44859 h_step_9309.R h_step_9508
    have hrank := h_step_50285 (aux_sym_7932 p) φp h_step_11928
    rw [h_step_35244, hAF] at hrank
    omega

end Main

end aux_sym_5167.D
