import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyPred164Part2
import Proofs.PolynomialRings.PolynomialRingsNs52DegStruct8Part2
import Proofs.WittSubspace.WittSubspaceNs10DegreesFinrankLe226
import Proofs.WittSubspace.WittSubspaceNs60FrobeniusWittSubspaceMem
import Proofs.CombinatoricsGraph.WittSubspaceNs1034PolynomialRingsNs2130

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities.WittSubspaceNs1060
open MvPolynomial NumberField Module Arithmetic2.V
open Arithmetic2.V.WittSubspaceNs60 (specialize)
open Arithmetic2.V.EffectiveForm (Bounded2)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.PolynomialRingsNs1166 (mvpoly_poly_inj_le_lem_8 polynomial_rings_prop_of_mvpoly_poly_lem_916 polynomial_rings_prop_lem_1102)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.LinearRecurrenceNs88 (polynomial_rings_prop_of_mvpoly_poly_lem_1126 polynomial_rings_prop_of_mvpoly_poly_lem_300 witt_subspace_prop_of_mvpoly_poly_lem_190)
open Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.WittSubspaceNs218 (polynomial_rings_prop_of_mvpoly_poly_lem_1020)
open Arithmetic2.V.WittSubspaceNs60.PolynomialRingsSubstitutionNs (polynomial_rings_eq_of_mvpoly_poly_lem_540 polynomial_rings_eq_of_mvpoly_poly_lem_98)

variable {γ α β σ μ : Type}

def mvpolyPolyAbsDef_70 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e)
          (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1220 {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (mvpolyPolyAbsDef_70 den num e E mon q) =
      mvpolyPolyAbsDef_8 (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : MvpolyPolyAbsStruct α β μ, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have matrix_linear_le_lem_250 : ∀ P Q : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (P : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ) (m : ℕ), specialize c (P ^ m) =
      specialize c P ^ m :=
    fun P m => map_pow _ P m
  have matrix_linear_le_lem_796 : specialize c (1 : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [mvpolyPolyAbsDef_70, mvpolyPolyAbsDef_8, hsub, hmul, hX, polynomial_rings_eq_of_mvpoly_poly_lem_540]
  · simp only [mvpolyPolyAbsDef_70, mvpolyPolyAbsDef_8, hsub, matrix_linear_le_lem_250, hmul, deriv_coeff_nat_deg_le_lem_6, matrix_linear_le_lem_796, hX, polynomial_rings_eq_of_mvpoly_poly_lem_540]
  · simp only [mvpolyPolyAbsDef_70, mvpolyPolyAbsDef_8, hsub, matrix_linear_le_lem_250, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ MvpolyPolyAbsStruct α β μ) =
        Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      polynomial_rings_eq_of_mvpoly_poly_lem_98]
    simp

theorem mvpoly_poly_eq_lem_34 {τ : Type} : Bounded2 0 (1 : MvPolynomial τ ℤ) := by
  have h := polynomial_rings_prop_lem_1102 (τ := τ) 0
  simpa using h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : Bounded2 g P) (m : ℕ) :
    Bounded2 (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (mvpoly_poly_eq_lem_34 (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 ih hP

theorem polynomial_rings_prop_of_mvpoly_poly_lem_688 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : Bounded2 g den)
    (hnum : ∀ l, Bounded2 g (num l))
    (hE : E ≤ g) (h_step_hyp_18768 : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    Bounded2 (g * g + g + 4) (mvpolyPolyAbsDef_70 den num e E mon q) := by
  have h_le_hyp_1616 : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [mvpolyPolyAbsDef_70]
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ hden) (mvpoly_poly_inj_le_lem_8 _))
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (hnum l))))
  · simp only [mvpolyPolyAbsDef_70]
    have h1 := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ MvpolyPolyAbsStruct α β μ))
      (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := polynomial_rings_prop_of_mvpoly_poly_lem_1126 (witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.zero_le (1 + g * E)) mvpoly_poly_eq_lem_34) h1
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916
        (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 ≤ 1 + g * E + 1) (mvpoly_poly_inj_le_lem_8 _)) h2)
  · simp only [mvpolyPolyAbsDef_70]
    have h1 := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ MvpolyPolyAbsStruct α β μ))
      (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (polynomial_rings_prop_lem_1102 (mon i)))
    have h2 := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ MvpolyPolyAbsStruct α β μ))
      (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ MvpolyPolyAbsStruct α β μ))
    have h3 := polynomial_rings_prop_of_mvpoly_poly_lem_1126 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by have := h_step_hyp_18768 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 + 1 ≤ g + 1) h2)
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by nlinarith) (polynomial_rings_prop_of_mvpoly_poly_lem_916
        (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 ≤ g + 1 + 1) (mvpoly_poly_inj_le_lem_8 _)) h3)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_600 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]

theorem log_eq_lem_20 {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    logNorm (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F)
        (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold logNorm Arithmetic2.artinGaloisDef
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp

theorem coeff_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {x : WittSubspaceNs46 p} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities.WittSubspaceNs1060

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities.PolynomialRingsNs1480
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.V.WittSubspaceNs60 (specialize WittSubspaceNs468 CoreArithmeticNs596 finrank_lt_lem_84)
open Arithmetic2.V.EffectiveForm (Bounded2 CoreArithmeticNs3170)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs52 (MvpolyPolyCoeffStruct52)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.PolynomialRingsNs1166 (DegStruct8)
open Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034 (sum_eq_lem_1634 mvpoly_poly_abs_lt_lem witt_subspace_eq_lem_3316)
open Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034.CombinatoricsGraphNs1074 (combinatorics_graph_eq_zero_lem_362 combinatorics_graph_eq_zero_lem_338 abs_le_lem_486 deg_le_lem_22
  det_card_le_of_matrix_lem_10)
open Fintype (card)
open Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10.WittSubspaceNs224 (witt_subspace_eq_lem_1854 finrank_le_lem_330)
open Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities.WittSubspaceNs1060 (mvpolyPolyAbsDef_70 polynomial_rings_eq_of_mvpoly_poly_lem_1220 polynomial_rings_prop_of_mvpoly_poly_lem_688
  polynomial_rings_eq_of_mvpoly_poly_lem_600 log_eq_lem_20 coeff_ne_zero_of_prime_lem_2)

def IsMvpolyPolyPrimeLePred20 (G : ℕ → ℕ) (N n k a a' κ E c₀ : ℕ) : Prop :=
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (WittSubspaceNs46 p)) (num : β → MvPolynomial α (WittSubspaceNs46 p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : MvpolyPolyAbsStruct α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        WittSubspaceNs468 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : MvpolyPolyAbsStruct α β μ → WittSubspaceNs46 p,
      IsMvpolyPolyPropPred136 p n 3 k' x (mvpolyPolyAbsDef_8 den num e E mon) (IsAbsPropPred38 u) (IsAbsPropPred4 a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def MvpolyPolyCoeffStruct10 (G : ℕ → ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F))
      (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), mvpolyPolyIdealDef_30 (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logHeightFinrankDef_2 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) → M ≠ 0 →
        logNorm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittSubspaceNs46 p), IsUnit (σ M) ∧ k < p ∧
      IsMvpolyPolyPropPred136 p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

theorem polynomial_rings_le_lem_1164 {c a' Γ s L J r₀ ε W g ι : ℝ} (matrix_eq_zero_lem_168 : 0 < J) (hs : s = (L - r₀ * J + ε) / J)
    (hε : ε ≤ r₀ * J / 2) (h_step_hyp_13802 : s ≤ W) (ha' : 0 ≤ a') (h_le_hyp_12266 : 0 ≤ Γ)
    (hΓ : Γ = 2 * g * (c + a' * (W + 1) + 1))
    (hr₀ : r₀ * g = 1) (hι : ι ≤ 1) : c + (a' + Γ) * s + ι ≤ Γ * (L / J) := by
  have e1 : L / J = s + (r₀ * J - ε) / J := by rw [hs]; field_simp; ring
  have e2 : r₀ / 2 ≤ (r₀ * J - ε) / J := by rw [le_div_iff₀ matrix_eq_zero_lem_168]; linarith
  have matrix_linear_eq_lem_9940 : Γ * (r₀ / 2) = c + a' * (W + 1) + 1 := by
    rw [hΓ]; linear_combination (c + a' * (W + 1) + 1) * hr₀
  have matrix_linear_eq_lem_662 : a' * s ≤ a' * (W + 1) := mul_le_mul_of_nonneg_left (by linarith) ha'
  have matrix_linear_eq_lem_8308 := mul_le_mul_of_nonneg_left e2 h_le_hyp_12266
  have core_arithmetic_eq_lem_18972 : (a' + Γ) * s = a' * s + Γ * s := by ring
  rw [e1, mul_add]
  linarith

set_option maxHeartbeats 1600000 in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_986 (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceStruct50) (cancel : WittSubspaceStruct234) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G)
    (bound : MvpolyPolyCoeffStruct52 G) (short : MatrixDetLogStruct2 G)
    {γ α β σ : Type} [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g c₀ W Γ k' B : ℕ)
    (r₀ ρ ρ' : ℝ)
    [DecidableEq (DegStruct8 σ κ)] (hn : 0 < n) (hg : 1 ≤ g) (hden : Bounded2 g den)
    (hnum : ∀ l, Bounded2 g (num l)) (hE : E ≤ g) (hκ : κ ≤ g) (hc₀ : IsMvpolyPolyPrimeLePred20 G g n k a a' κ E c₀)
    (hW : W = κ * k + G (card (DegStruct8 σ κ)) + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hk' : G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G (card (DegStruct8 σ κ)) + k + G g * (k + 1) +
      card (DegStruct8 σ κ) * (W + G (card (DegStruct8 σ κ))) +
          (card (DegStruct8 σ κ)).factorial +
      (g * g + g + 4)) ≤ k')
    (h_le_hyp_10960 : MvpolyPolyCoeffStruct10 G (MvpolyPolyAbsStruct α β (DegStruct8 σ κ))
        (β ⊕ Unit ⊕ DegStruct8 σ κ × DegStruct8 σ κ)
      n 3 k' ρ')
    (hB1 : 1 ≤ B) (val_fld_6034 : G (card (MvpolyPolyAbsStruct α β (DegStruct8 σ κ)) +
      card (β ⊕ Unit ⊕ DegStruct8 σ κ × DegStruct8 σ κ) + n + 3 + k') ≤ B)
    (hρ : 0 < ρ) (h_le_hyp_10326 : ρ ≤ 1) (h_step_hyp_20148 : ρ * (2 * g * (G (card (DegStruct8 σ κ)) + 1)) ≤ 1)
    (h_step_hyp_11380 : ρ * G (g * g + g + 4) ≤ ρ') (h_le_hyp_794 : ρ ≤ ρ') (hr₀ : r₀ * g = 1) :
    ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      MvpolyPolyStruct200 den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm (z (.inl u)) →
      (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittSubspaceNs46 p), k < p → IsUnit (s M) →
        coeffDef_64 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        WittSubspaceNs468 p _ n (specialize (s ∘ c) den)
            (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
      CoreArithmeticNs596 κ (r₀ * J) fun i => z (.inl (e i)) := by
  intro F _ _ J γ' c z τ M hP hγ' h_eq_hyp_6070 h_step_hyp_14332
  by_contra hno
  set μ := DegStruct8 σ κ with hμ
  set cs := G (card μ) with hcs
  set m := card μ with hm
  have hl := finrank_lt_lem_84 F
  obtain ⟨hfE, val_fld_5846⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 F
  have h_le_hyp_8306 : 1 ≤ finrankLogDef_14 F := hfE ▸ (val_fld_5846 1).1
  have h_le_hyp_7156 : finrankLogDef_14 F ≤ ρ * J := by rw [← hfE]; exact ((val_fld_5846 1).2.2 B hB1).trans hP.IsLogPrimeEqPred
  have h_lt_hyp_1466 : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have h_le_hyp_5436 : ρ * J ≤ J := mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_10326
  have h_le_hyp_4394 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have h_le_hyp_12784 : finrankLogDef_14 F ≤ J := by linarith
  have h_step_hyp_5250 : r₀ = 1 / g := (eq_div_iff (by positivity)).2 hr₀
  have h_lt_hyp_1424 : 0 < r₀ := by rw [h_step_hyp_5250]; positivity
  have h_le_hyp_2440 : r₀ ≤ 1 := by rw [h_step_hyp_5250, div_le_one (by positivity)]; exact_mod_cast hg
  have h_step_hyp_2940 : ∀ x : 𝓞 F, 0 ≤ logHeightFinrankDef_2 x := fun x => (hl.2 x 0).2.2.2.1
  have hz : ∀ l, logHeightFinrankDef_2 (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 h_lt_hyp_1466.le)
  have h_le_hyp_8702 : ∀ l, 0 ≤ τ l := fun l => (mul_nonneg_iff_of_pos_right h_lt_hyp_1466).1
      ((h_step_hyp_2940 _).trans (hP.size l).1)
  have h_eq_hyp_696 := hG.witt_subspace_le_lem_236 (g + n + k + a + a' + κ + E + Γ)
  have hkk' : k ≤ k' := by omega
  have h_le_hyp_10006 : a ≤ k' := by omega
  have h_le_hyp_1432 : Γ ≤ k' := by omega
  have h_le_hyp_14558 : g * g + g + 4 ≤ k' := by omega
  have hK1 : ((c₀ * k + 4 + E * (G g * (k + 1)) : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  have hK2 : ((2 * W + cs : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show _ ≤ k' by omega)
  have val_fld_1100 : ((k + G g * (k + 1) + m * (W + cs) + m.factorial : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  push_cast at hK1 hK2 val_fld_1100
  have h_le_hyp_2688 : (1 : ℝ) ≤ k' := by exact_mod_cast (show 1 ≤ k' by omega)
  have hinv : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h_le_hyp_2688
  have val_fld_4384 : (W : ℝ) = κ * k + cs + 2 := by rw [hW]; push_cast; ring
  have h_eq_hyp_5064 : (Γ : ℝ) = 2 * g * (c₀ * k + a' * (W + 1) + 1) := by rw [hΓ]; push_cast; ring
  set y : μ → 𝓞 F := fun i => (i.1).prod fun j m => z (.inl (e j)) ^ m with h_step_hyp_12596
  have hy : ∀ i, logHeightFinrankDef_2 (y i) ≤ κ * k * J := fun i => by
    have h := deg_le_lem_22 finrank_lt_lem_84 i.1 (fun j => z (.inl (e j))) (B := k * J) fun j => hz _
    rw [i.2, ← mul_assoc] at h
    exact h
  have hrel : ∀ cc : μ → 𝓞 F, (∀ i, logHeightFinrankDef_2 (cc i) ≤ r₀ * J) → ∑ i, cc i * y i = 0 → cc = 0 := by
    intro cc hcc hsum
    by_contra coeff_ne_zero_of_val_lem
    exact hno (sum_eq_lem_1634 σ μ κ Subtype.val Subtype.val_injective (fun b => b.2) F
        (fun j => z (.inl (e j)))
      (r₀ * J) cc (by positivity) hcc coeff_ne_zero_of_val_lem hsum)
  obtain ⟨C, h_le_hyp_9172, hC⟩ := short μ
  have h_le_hyp_9928 : (0 : ℝ) ≤ cs := Nat.cast_nonneg _
  have h_le_hyp_2280 : 0 ≤ finrankLogDef_14 F := by linarith
  have h_le_hyp_10648 : C * finrankLogDef_14 F ≤ cs * finrankLogDef_14 F := mul_le_mul_of_nonneg_right h_le_hyp_9172 h_le_hyp_2280
  have h_le_hyp_6610 : (cs : ℝ) * ρ ≤ r₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left h_step_hyp_20148 h_lt_hyp_1424.le
    have h2 : r₀ * (ρ * (2 * g * ((cs : ℝ) + 1))) = 2 * ((cs : ℝ) * ρ) + 2 * ρ := by
      linear_combination (2 * ρ * (cs + 1)) * hr₀
    linarith only [h1, h2, hρ]
  have h_le_hyp_9802 : (cs : ℝ) * finrankLogDef_14 F ≤ r₀ * J / 2 := by
    have h1 := mul_le_mul_of_nonneg_left h_le_hyp_7156 h_le_hyp_9928
    have h2 := mul_le_mul_of_nonneg_right h_le_hyp_6610 h_lt_hyp_1466.le
    have h3 : (cs : ℝ) * (ρ * J) = cs * ρ * J := by ring
    have h4 : r₀ / 2 * J = r₀ * J / 2 := by ring
    linarith only [h1, h2, h3, h4]
  have h_le_hyp_6314 : 0 ≤ r₀ * J := by positivity
  set h_step_hyp_53746 : ℝ := r₀ * J + κ * k * J + cs * finrankLogDef_14 F with h_mvpoly_poly_hyp_44
  have h_le_hyp_9810 : 0 ≤ h_step_hyp_53746 := by
    have : (0 : ℝ) ≤ κ * k * J := by positivity
    have : 0 ≤ (cs : ℝ) * finrankLogDef_14 F := mul_nonneg h_le_hyp_9928 h_le_hyp_2280
    linarith
  set w : ℕ := ⌈Real.exp h_step_hyp_53746⌉₊ with h_step_hyp_24272
  have h_exp_le_hyp_80 : 1 ≤ Real.exp h_step_hyp_53746 := Real.one_le_exp h_le_hyp_9810
  have h_exp_le_hyp_40 : Real.exp h_step_hyp_53746 ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast h_exp_le_hyp_80.trans h_exp_le_hyp_40
  have h_lt_hyp_888 : (0 : ℝ) < w := by exact_mod_cast hw1
  have h_log_le_hyp_86 : h_step_hyp_53746 ≤ Real.log w := (Real.log_exp h_step_hyp_53746).symm.le.trans
      (Real.log_le_log (Real.exp_pos _) h_exp_le_hyp_40)
  have h_log_le_hyp_892 : Real.log w ≤ h_step_hyp_53746 + 1 := by
    have h_exp_lt_hyp_8 : (w : ℝ) < Real.exp h_step_hyp_53746 + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (h_step_hyp_53746 + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos h_step_hyp_53746).le
      linarith
    exact (Real.log_le_log h_lt_hyp_888 h2).trans (Real.log_exp _).le
  have h_le_hyp_12658 : (cs : ℝ) * finrankLogDef_14 F ≤ cs * J := mul_le_mul_of_nonneg_left h_le_hyp_12784 h_le_hyp_9928
  have h_le_hyp_5872 : r₀ * J ≤ J := mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_2440
  have h_log_le_hyp_146 : Real.log w ≤ W * J := by
    have h : (W : ℝ) * J = κ * k * J + cs * J + 2 * J := by rw [val_fld_4384]; ring
    linarith only [h_log_le_hyp_892, h_mvpoly_poly_hyp_44, h_le_hyp_5872, h_le_hyp_12658, hJ1, h]
  have h_step_hyp_15576 : logHeightFinrankDef_2 (w : 𝓞 F) = Real.log w := by
    have h := combinatorics_graph_eq_zero_lem_338 (F := F) finrank_lt_lem_84 w
    rw [h]
    unfold Arithmetic2.artinGaloisDef
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, diff_det_eq_of_matrix_lem_6, hb⟩ := hC F y w (r₀ * J) (κ * k * J) h_le_hyp_6314 hy (by linarith) hrel
  set mm : μ → μ → 𝓞 F := fun b i => t b * y i + (w : 𝓞 F) * v b i with h_step_hyp_17114
  have hmm : ∀ b i, logHeightFinrankDef_2 (mm b i) ≤ Real.log w - r₀ * J + cs * finrankLogDef_14 F := fun b i => by
    linarith [(hb b i).1]
  have h_step_hyp_51238 : ∀ b i, logHeightFinrankDef_2 (mm b i) ≤ (W + cs) * J := fun b i => by
    have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
    linarith only [hmm b i, h_log_le_hyp_146, h_le_hyp_12658, h_le_hyp_6314, h]
  have h_step_hyp_30354 : ∀ b, logHeightFinrankDef_2 (t b) ≤ 2 * W * J := fun b => by linarith [(hb b b).2.1]
  have h_step_hyp_192 : ∀ b i, logHeightFinrankDef_2 (v b i) ≤ 2 * W * J := fun b i => by linarith [(hb b i).2.2]
  set D := abelianHeightsDef_36 c (z ∘ Sum.inl) den with h_step_hyp_8568
  have h_le_hyp_11356 : (0 : ℝ) ≤ k * J := by positivity
  have h_le_hyp_7954 : J ≤ (k + 1) * J := by linarith only [h_le_hyp_11356, show ((k : ℝ) + 1) * J = k * J + J by ring]
  have h_le_hyp_7752 : (1 : ℝ) ≤ (k + 1) * J := hJ1.trans h_le_hyp_7954
  have h_prod_le_hyp_10 : logHeightFinrankDef_2 D ≤ G g * ((k + 1) * J) :=
    ((bound γ α den g hden).2 F c ((k + 1) * J) h_le_hyp_7752
        (fun j => (hP.small j).trans (h_le_hyp_5436.trans h_le_hyp_7954))).2
      (z ∘ Sum.inl) fun l => (hz (.inl l)).trans
          (by linarith only [h_lt_hyp_1466, show ((k : ℝ) + 1) * J = k * J + J by ring])
  have h_le_hyp_8210 : (0 : ℝ) ≤ c₀ * k * J := by positivity
  have hXe : ((c₀ : ℝ) * k + 2) * J = c₀ * k * J + 2 * J := by ring
  have h_step_hyp_4904 : 2 * finrankLogDef_14 F ≤ (c₀ * k + 2) * J := by linarith only [h_le_hyp_12784, h_le_hyp_8210, hXe]
  obtain ⟨a0, ha0, hU⟩ := cancel F (D ^ E) ((c₀ * k + 2) * J) (pow_ne_zero E hP.artin_galois_ne_zero_of_matrix_det_lem) h_step_hyp_4904
  set U := 1 + a0 * D ^ E with h_step_hyp_7584
  have hUle : logHeightFinrankDef_2 U ≤ (c₀ * k + 4 + E * (G g * (k + 1))) * J := by
    have h1 := (hl.2 1 (a0 * D ^ E)).2.1
    rw [combinatorics_graph_eq_zero_lem_362 finrank_lt_lem_84, max_eq_right (h_step_hyp_2940 _)] at h1
    have h2 := (hl.2 a0 (D ^ E)).1
    have h3 := (abs_le_lem_486 finrank_lt_lem_84 D E).trans (mul_le_mul_of_nonneg_left h_prod_le_hyp_10 (Nat.cast_nonneg E))
    have h4 : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
        c₀ * k * J + 2 * J + E * (G g * ((k + 1) * J)) + 2 * J := by ring
    linarith only [h1, h2, h3, h4, ha0, hJ1, hXe]
  have h_le_hyp_8544 : (c₀ * k + 1) * J ≤ logNorm U := by
    have h : ((c₀ : ℝ) * k + 1) * J = c₀ * k * J + J := by ring
    linarith only [hU, hXe, h, hJ1]
  set x : MvpolyPolyAbsStruct α β μ → 𝓞 F := Sum.elim z (Sum.elim ![a0, U, (w : 𝓞 F)]
    (Sum.elim t fun q => if q.2.2 then mm q.1 q.2.1 else v q.1 q.2.1)) with h_step_hyp_6264
  have h_le_hyp_8676 : (W : ℝ) * J ≤ 2 * W * J := by
    have : (0 : ℝ) ≤ W * J := by positivity
    linarith
  have h_eq_hyp_278 := mul_le_mul_of_nonneg_right hK2 h_lt_hyp_1466.le
  have h_le_hyp_15230 : ∀ l, logHeightFinrankDef_2 (x (.inr l)) ≤ k' * J := by
    have h_eq_hyp_5798 := mul_le_mul_of_nonneg_right hK1 h_lt_hyp_1466.le
    have h_eq_hyp_4844 : (2 * (W : ℝ) + cs) * J = 2 * W * J + cs * J := by ring
    have h_le_hyp_3160 : (0 : ℝ) ≤ cs * J := by positivity
    rintro (i | b | ⟨b, i, _ | _⟩)
    · fin_cases i
      · show logHeightFinrankDef_2 a0 ≤ k' * J
        have h : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
            c₀ * k * J + 2 * J + (2 * J + E * (G g * (k + 1)) * J) := by ring
        have : (0 : ℝ) ≤ E * (G g * (k + 1)) * J := by positivity
        linarith only [ha0, hXe, h, h_eq_hyp_5798, hJ1, this]
      · exact hUle.trans h_eq_hyp_5798
      · show logHeightFinrankDef_2 (w : 𝓞 F) ≤ k' * J
        rw [h_step_hyp_15576]
        linarith only [h_log_le_hyp_146, h_le_hyp_8676, h_eq_hyp_278, h_eq_hyp_4844, h_le_hyp_3160]
    · show logHeightFinrankDef_2 (t b) ≤ k' * J
      linarith only [h_step_hyp_30354 b, h_eq_hyp_278, h_eq_hyp_4844, h_le_hyp_3160]
    · show logHeightFinrankDef_2 (v b i) ≤ k' * J
      linarith only [h_step_hyp_192 b i, h_eq_hyp_278, h_eq_hyp_4844, h_le_hyp_3160]
    · show logHeightFinrankDef_2 (mm b i) ≤ k' * J
      have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
      linarith only [h_step_hyp_51238 b i, h_eq_hyp_278, h_eq_hyp_4844, h, h_le_hyp_8676]
  set h_step_hyp_50668 : MvpolyPolyAbsStruct α β μ → ℝ := Sum.elim τ fun l => logHeightFinrankDef_2 (x (.inr l)) / J with h_step_hyp_60526
  have h_step_hyp_29076 : ∀ l, logHeightFinrankDef_2 (x l) ≤ h_step_hyp_50668 l * J ∧ h_step_hyp_50668 l ≤ k' := by
    rintro (l | l)
    · exact ⟨(hP.size l).1, (hP.size l).2.trans (by exact_mod_cast hkk')⟩
    · exact ⟨(div_mul_cancel₀ _ h_lt_hyp_1466.ne').symm.le, (div_le_iff₀ h_lt_hyp_1466).2 (h_le_hyp_15230 l)⟩
  set rels : β ⊕ Unit ⊕ μ × μ → MvPolynomial (MvpolyPolyAbsStruct α β μ) (𝓞 F) :=
    fun q => specialize c (mvpolyPolyAbsDef_70 den num e E (Subtype.val : μ → σ →₀ ℕ) q) with h_step_hyp_23318
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = abelianHeightsDef_36 c (z ∘ Sum.inl) f := fun f =>
    mvpoly_poly_abs_lt_lem γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have h_step_hyp_60288 : ∀ q, (rels q).totalDegree ≤ k' ∧ (∀ a, logHeightFinrankDef_2 ((rels q).coeff a) ≤ ρ' * J) ∧
      eval x (rels q) = 0 := by
    intro q
    have hbq := bound γ (MvpolyPolyAbsStruct α β μ) (mvpolyPolyAbsDef_70 den num e E Subtype.val q) (g * g + g + 4)
      (polynomial_rings_prop_of_mvpoly_poly_lem_688 den num e E Subtype.val hg hden hnum hE (fun i => i.2.trans_le hκ) q)
    refine ⟨(hbq.1 _ c).trans h_le_hyp_14558, fun a => ((hbq.2 F c (ρ * J) h_le_hyp_4394 hP.small).1 a).trans ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right h_step_hyp_11380 h_lt_hyp_1466.le
      have h2 : ((G (g * g + g + 4) : ℕ) : ℝ) * (ρ * J) = ρ * G (g * g + g + 4) * J := by ring
      linarith only [h1, h2]
    · show eval x (specialize c (mvpolyPolyAbsDef_70 den num e E Subtype.val q)) = 0
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1220]
      rcases q with l | _ | ⟨b, i⟩
      · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
          rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
        rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
        show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl)
            (specialize c (num l)) = 0
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, hP.rel l, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 1)) - (1 + X (Sum.inr (Sum.inl 0)) *
          rename (Sum.inl ∘ Sum.inl) (specialize c den) ^ E)) = 0
        rw [map_sub, map_add, map_one, map_mul, map_pow, eval_X, eval_X, eval_rename]
        show U - (1 + a0 * eval (z ∘ Sum.inl) (specialize c den) ^ E) = 0
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
        exact sub_self _
      · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X
            (Sum.inr (Sum.inr (Sum.inl b))) *
          rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (Subtype.val i) 1) + X (Sum.inr (Sum.inl 2)) *
            X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
        rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename,
            eval_monomial, one_mul]
        exact sub_self (mm b i)
  set matrix_linear_le_lem_2338 : ℝ := (Real.log w - r₀ * J + cs * finrankLogDef_14 F) / J with h_step_hyp_46130
  have h_le_hyp_5208 : 0 ≤ matrix_linear_le_lem_2338 := by
    have h1 : (0 : ℝ) ≤ κ * k * J := by positivity
    have h2 : 0 ≤ (cs : ℝ) * finrankLogDef_14 F := mul_nonneg h_le_hyp_9928 h_le_hyp_2280
    exact div_nonneg (by linarith only [h_log_le_hyp_86, h_mvpoly_poly_hyp_44, h1, h2]) h_lt_hyp_1466.le
  have h_le_hyp_1310 : matrix_linear_le_lem_2338 ≤ W := by
    rw [h_step_hyp_46130, div_le_iff₀ h_lt_hyp_1466]
    linarith only [h_log_le_hyp_146, h_le_hyp_9802, h_le_hyp_6314]
  set h_step_hyp_9052 : ℕ → ℝ := fun j => match j with
    | 0 => c₀ * k
    | 1 => γ'
    | _ => c₀ * k + (a' + Γ) * matrix_linear_le_lem_2338 with h_step_hyp_37422
  have h_le_hyp_6232 : ∀ j < 3, IsAbsPropPred4 a Γ j ≤ k' ∧ 0 ≤ h_step_hyp_9052 j ∧
      h_step_hyp_9052 j + 1 / k' ≤ IsAbsPropPred4 a Γ j * (logNorm (x (IsAbsPropPred38 u j)) / J) := by
    intro j hj
    interval_cases j
    · refine ⟨show 1 ≤ k' by omega, show (0 : ℝ) ≤ c₀ * k by positivity, ?_⟩
      show (c₀ * k : ℝ) + 1 / k' ≤ ((1 : ℕ) : ℝ) * (logNorm U / J)
      rw [Nat.cast_one, one_mul, le_div_iff₀ h_lt_hyp_1466]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv ((c₀ : ℝ) * k)) h_lt_hyp_1466.le
      linarith only [this, h_le_hyp_8544]
    · refine ⟨h_le_hyp_10006, hγ', ?_⟩
      show γ' + 1 / k' ≤ (a : ℝ) * (logNorm (z (.inl u)) / J)
      rw [← mul_div_assoc, le_div_iff₀ h_lt_hyp_1466]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv γ') h_lt_hyp_1466.le
      linarith only [this, h_eq_hyp_6070]
    · refine ⟨h_le_hyp_1432, show (0 : ℝ) ≤ c₀ * k + (a' + Γ) * matrix_linear_le_lem_2338 by positivity, ?_⟩
      show (c₀ * k : ℝ) + (a' + Γ) * matrix_linear_le_lem_2338 + 1 / k' ≤ (Γ : ℝ) * (logNorm (w : 𝓞 F) / J)
      rw [log_eq_lem_20 w hw1]
      exact polynomial_rings_le_lem_1164 h_lt_hyp_1466 h_step_hyp_46130 h_le_hyp_9802 h_le_hyp_1310 (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_eq_hyp_5064 hr₀ hinv
  have prop_fld_1538 : M * D * (Matrix.of mm).det ≠ 0 := mul_ne_zero (mul_ne_zero hP.modulus.1 hP.artin_galois_ne_zero_of_matrix_det_lem) diff_det_eq_of_matrix_lem_6
  have h_step_hyp_39898 : logNorm (M * D * (Matrix.of mm).det) ≤ k' * J := by
    rw [witt_subspace_eq_lem_1854 (mul_ne_zero hP.modulus.1 hP.artin_galois_ne_zero_of_matrix_det_lem) diff_det_eq_of_matrix_lem_6, witt_subspace_eq_lem_1854 hP.modulus.1 hP.artin_galois_ne_zero_of_matrix_det_lem]
    have h1 := hP.modulus.2
    have h2 := (finrank_le_lem_330 D).trans h_prod_le_hyp_10
    have h3 := (finrank_le_lem_330 _).trans (det_card_le_of_matrix_lem_10 finrank_lt_lem_84 (Matrix.of mm) (B := (W + cs) * J)
        (by positivity)
      fun b j => h_step_hyp_51238 b j)
    have h4 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h5 := mul_le_mul_of_nonneg_right val_fld_1100 h_lt_hyp_1466.le
    have core_arithmetic_eq_lem_23628 : ((k : ℝ) + G g * (k + 1) + m * (W + cs) + m.factorial) * J =
        k * J + G g * ((k + 1) * J) + m * ((W + cs) * J) + m.factorial * J := by ring
    linarith only [h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628]
  have h_step_hyp_22378 : mvpolyPolyIdealDef_30 (G (card (MvpolyPolyAbsStruct α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k')) F ≤
      ρ' * J :=
    ((val_fld_5846 _).2.2 B val_fld_6034).trans (hP.IsLogPrimeEqPred.trans (mul_le_mul_of_nonneg_right h_le_hyp_794 h_lt_hyp_1466.le))
  obtain ⟨p, hp, σ', hunit, hkp, h_step_hyp_46046⟩ := h_le_hyp_10960 F J x rels (IsAbsPropPred38 u) (IsAbsPropPred4 a Γ) h_step_hyp_50668 h_step_hyp_9052
    (M * D * (Matrix.of mm).det) h_step_hyp_22378 h_step_hyp_29076 h_step_hyp_60288 h_le_hyp_6232 prop_fld_1538 h_step_hyp_39898
  have h_le_hyp_4568 : IsUnit (σ' (D * (Matrix.of mm).det)) :=
      isUnit_of_dvd_unit (map_dvd σ' ⟨M, by ring⟩) hunit
  have h_step_hyp_36800 : IsUnit (σ' D) := isUnit_of_dvd_unit (map_dvd σ' (dvd_mul_right D _)) h_le_hyp_4568
  have h_det_hyp_42 : IsUnit (σ' M) := isUnit_of_dvd_unit
      (map_dvd σ' ⟨D * (Matrix.of mm).det, by ring⟩) hunit
  have h_step_hyp_28460 : eval (σ' ∘ (z ∘ Sum.inl)) (specialize (σ' ∘ c) den) = σ' D :=
    mvpoly_poly_abs_lt_lem γ α _ _ σ' c (z ∘ Sum.inl) den
  have h_eq_hyp_3248 := witt_subspace_eq_lem_3316 p _ n α β (specialize (σ' ∘ c) den) (σ' ∘ (z ∘ Sum.inl)) hn
    (by rw [h_step_hyp_28460]; exact coeff_ne_zero_of_prime_lem_2 h_step_hyp_36800)
  have hK := h_step_hyp_14332 p σ' (lt_of_le_of_lt hkk' hkp) h_det_hyp_42 h_eq_hyp_3248
  have h_mvpoly_poly_eq_hyp_10 : (fun q => MvPolynomial.map σ' (rels q)) =
      mvpolyPolyAbsDef_8 (specialize (σ' ∘ c) den)
          (fun l => specialize (σ' ∘ c) (num l)) e E Subtype.val :=
    funext fun q => by
      show MvPolynomial.map σ' (specialize c (mvpolyPolyAbsDef_70 den num e E Subtype.val q)) = _
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_600, polynomial_rings_eq_of_mvpoly_poly_lem_1220]
  rw [h_mvpoly_poly_eq_hyp_10] at h_step_hyp_46046
  have h_le_hyp_3776 : ∀ l, 0 ≤ h_step_hyp_50668 l := by
    rintro (l | l)
    · exact h_le_hyp_8702 l
    · exact div_nonneg (h_step_hyp_2940 _) h_lt_hyp_1466.le
  have h_step_hyp_49116 : ∀ b i, h_step_hyp_50668 (.inr (.inr (.inr (b, i, true)))) ≤ matrix_linear_le_lem_2338 := fun b i =>
    div_le_div_of_nonneg_right (hmm b i) h_lt_hyp_1466.le
  have witt_subspace_eq_zero_lem_174 := hc₀ Γ k' (by omega) p α β σ μ (specialize (σ' ∘ c) den)
      (fun l => specialize (σ' ∘ c) (num l))
    e u Subtype.val h_step_hyp_50668 γ' k matrix_linear_le_lem_2338 h_step_hyp_9052 ((bound γ α den g hden).1 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) h_le_hyp_3776 (fun l => (hP.size l).2) h_step_hyp_49116 hK le_rfl le_rfl le_rfl
        (fun l => σ' (x l)) h_step_hyp_46046
  have h_matrix_det_eq_hyp_10 : (Matrix.of fun b j => σ' (x (.inr (.inr (.inr (b, j, true)))))).det =
      σ' (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have h_step_hyp_27818 : eval (fun l => σ' (x (.inl (.inl l)))) (specialize (σ' ∘ c) den) = σ' D := h_step_hyp_28460
  rw [h_step_hyp_27818, h_matrix_det_eq_hyp_10, ← map_mul] at witt_subspace_eq_zero_lem_174
  exact coeff_ne_zero_of_prime_lem_2 h_le_hyp_4568 witt_subspace_eq_zero_lem_174

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities.PolynomialRingsNs1480

end
