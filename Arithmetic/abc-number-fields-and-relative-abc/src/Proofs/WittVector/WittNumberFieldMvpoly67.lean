import Proofs.NumberField.NumberFieldPlaceMvpoly134
import Proofs.MvPolynomial.MvpolyCardFinsupp3
import Proofs.WittVector.WittNumberFieldPlaceLe3
import Proofs.WittVector.WittNumberFieldPlaceMem
import Proofs.WittVector.WittNumberFieldMvpoly61

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439.AuxNs5987
open MvPolynomial NumberField Module aux_sym_5167.V
open aux_sym_5167.V.aux_sym_309 (specialize)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)
open aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs3465 (mvpoly_lem_226 aux_lem_27481 aux_lem_17869)
open aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs3550 (aux_lem_33424 aux_lem_8754 aux_sym_6714)
open aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs1390 (aux_sym_10023)
open aux_sym_5167.V.aux_sym_309.AuxNs5257 (eq_of_mvpoly_lem_119 eq_of_mvpoly_lem_22)

variable {γ α β σ μ : Type}

def mvpolyDef_288 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e)
          (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem of_mvpoly_lem_392 {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (mvpolyDef_288 den num e E mon q) =
      mvpolyDef_41 (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : auxDef_117 α β μ, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have aux_sym_1264 : ∀ P Q : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have aux_sym_5406 : ∀ (P : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ) (m : ℕ), specialize c (P ^ m) =
      specialize c P ^ m :=
    fun P m => map_pow _ P m
  have aux_sym_3753 : specialize c (1 : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [mvpolyDef_288, mvpolyDef_41, hsub, hmul, hX, eq_of_mvpoly_lem_119]
  · simp only [mvpolyDef_288, mvpolyDef_41, hsub, aux_sym_1264, hmul, aux_sym_5406, aux_sym_3753, hX, eq_of_mvpoly_lem_119]
  · simp only [mvpolyDef_288, mvpolyDef_41, hsub, aux_sym_1264, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ auxDef_117 α β μ) =
        Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      eq_of_mvpoly_lem_22]
    simp

theorem aux_sym_413 {τ : Type} : aux_sym_388 0 (1 : MvPolynomial τ ℤ) := by
  have h := aux_lem_17869 (τ := τ) 0
  simpa using h

theorem aux_lem_9332 {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : aux_sym_388 g P) (m : ℕ) :
    aux_sym_388 (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (aux_sym_413 (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact aux_lem_8754 ih hP

theorem of_mvpoly_lem_261 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : aux_sym_388 g den)
    (hnum : ∀ l, aux_sym_388 g (num l))
    (hE : E ≤ g) (h_step_16576 : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    aux_sym_388 (g * g + g + 4) (mvpolyDef_288 den num e E mon q) := by
  have h_step_6029 : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [mvpolyDef_288]
    exact aux_sym_6714 (by omega) (aux_lem_27481 (aux_lem_8754 (aux_sym_10023 _ hden) (mvpoly_lem_226 _))
      (aux_sym_6714 (by omega) (aux_sym_10023 _ (hnum l))))
  · simp only [mvpolyDef_288]
    have h1 := aux_lem_8754 (mvpoly_lem_226 (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ auxDef_117 α β μ))
      (aux_lem_9332 (aux_sym_10023 (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := aux_lem_33424 (aux_sym_6714 (Nat.zero_le (1 + g * E)) aux_sym_413) h1
    exact aux_sym_6714 (by omega) (aux_lem_27481
        (aux_sym_6714 (by omega : 1 ≤ 1 + g * E + 1) (mvpoly_lem_226 _)) h2)
  · simp only [mvpolyDef_288]
    have h1 := aux_lem_8754 (mvpoly_lem_226 (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ auxDef_117 α β μ))
      (aux_sym_10023 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (aux_lem_17869 (mon i)))
    have h2 := aux_lem_8754 (mvpoly_lem_226 (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ auxDef_117 α β μ))
      (mvpoly_lem_226 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ auxDef_117 α β μ))
    have h3 := aux_lem_33424 (aux_sym_6714 (by have := h_step_16576 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (aux_sym_6714 (by omega : 1 + 1 ≤ g + 1) h2)
    exact aux_sym_6714 (by nlinarith) (aux_lem_27481
        (aux_sym_6714 (by omega : 1 ≤ g + 1 + 1) (mvpoly_lem_226 _)) h3)

theorem eq_of_mvpoly_ring_hom_lem_28 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]

theorem log_eq_of_number_field_lem {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    aux_sym_4393 (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F)
        (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold aux_sym_4393 aux_sym_5167.aux_sym_17
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp

theorem coeff_ne_zero_lem_13 {p : ℕ} [Fact p.Prime] {x : AuxNs265 p} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439.AuxNs5987

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439.AuxNs4282
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs2862 AuxNs1135 aux_lem_23513)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 aux_sym_8606)
open aux_sym_5167.V.aux_sym_7037.AuxNs207 (numberFieldMvpolyCoeffDef_5)
open aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs3465 (auxDef_11557)
open aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867 (aux_lem_20779 aux_lem_147 aux_lem_30854)
open aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867.AuxNs6754 (aux_eq_zero_lem_1262 aux_eq_lem_9112 aux_le_lem_2234 aux_le_lem_2639
  det_le_of_matrix_lem_3)
open Fintype (card)
open aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42.AuxNs1492 (aux_eq_lem_8673 aux_le_lem_10065)
open aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439.AuxNs5987 (mvpolyDef_288 of_mvpoly_lem_392 of_mvpoly_lem_261
  eq_of_mvpoly_ring_hom_lem_28 log_eq_of_number_field_lem coeff_ne_zero_lem_13)

def mvpolyMatrixDetDef_16 (G : ℕ → ℕ) (N n k a a' κ E c₀ : ℕ) : Prop :=
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (AuxNs265 p)) (num : β → MvPolynomial α (AuxNs265 p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : auxDef_117 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        AuxNs2862 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : auxDef_117 α β μ → AuxNs265 p,
      mvpolyPrimeDef_17 p n 3 k' x (mvpolyDef_41 den num e E mon) (auxDef_9153 u) (auxDef_303 a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def numberFieldDef_30 (G : ℕ → ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F))
      (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), numberFieldFinrankLogDef_10 (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, aux_sym_2211 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_4393 (z (u j)) / J)) → M ≠ 0 →
        aux_sym_4393 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* AuxNs265 p), IsUnit (σ M) ∧ k < p ∧
      mvpolyPrimeDef_17 p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

theorem aux_le_lem_6272 {c a' Γ s L J r₀ ε W g ι : ℝ} (aux_sym_5952 : 0 < J) (hs : s = (L - r₀ * J + ε) / J)
    (hε : ε ≤ r₀ * J / 2) (h_step_12165 : s ≤ W) (ha' : 0 ≤ a') (h_step_44099 : 0 ≤ Γ)
    (hΓ : Γ = 2 * g * (c + a' * (W + 1) + 1))
    (hr₀ : r₀ * g = 1) (hι : ι ≤ 1) : c + (a' + Γ) * s + ι ≤ Γ * (L / J) := by
  have e1 : L / J = s + (r₀ * J - ε) / J := by rw [hs]; field_simp; ring
  have e2 : r₀ / 2 ≤ (r₀ * J - ε) / J := by rw [le_div_iff₀ aux_sym_5952]; linarith
  have aux_sym_7858 : Γ * (r₀ / 2) = c + a' * (W + 1) + 1 := by
    rw [hΓ]; linear_combination (c + a' * (W + 1) + 1) * hr₀
  have aux_sym_755 : a' * s ≤ a' * (W + 1) := mul_le_mul_of_nonneg_left (by linarith) ha'
  have aux_sym_6595 := mul_le_mul_of_nonneg_left e2 h_step_44099
  have aux_sym_8197 : (a' + Γ) * s = a' * s + Γ * s := by ring
  rw [e1, mul_add]
  linarith

set_option maxHeartbeats 1600000 in
theorem number_field_ring_hom_ne_zero_of_mvpoly_lem (aux_sym_8186 : numberFieldDef_42) (cancel : numberFieldDef_156) {G : ℕ → ℕ} (hG : aux_sym_8606 G)
    (bound : numberFieldMvpolyCoeffDef_5 G) (short : numberFieldMatrixDetDef_12 G)
    {γ α β σ : Type} [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g c₀ W Γ k' B : ℕ)
    (r₀ ρ ρ' : ℝ)
    [DecidableEq (auxDef_11557 σ κ)] (hn : 0 < n) (hg : 1 ≤ g) (hden : aux_sym_388 g den)
    (hnum : ∀ l, aux_sym_388 g (num l)) (hE : E ≤ g) (hκ : κ ≤ g) (hc₀ : mvpolyMatrixDetDef_16 G g n k a a' κ E c₀)
    (hW : W = κ * k + G (card (auxDef_11557 σ κ)) + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hk' : G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G (card (auxDef_11557 σ κ)) + k + G g * (k + 1) +
      card (auxDef_11557 σ κ) * (W + G (card (auxDef_11557 σ κ))) +
          (card (auxDef_11557 σ κ)).factorial +
      (g * g + g + 4)) ≤ k')
    (h_step_39170 : numberFieldDef_30 G (auxDef_117 α β (auxDef_11557 σ κ))
        (β ⊕ Unit ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ)
      n 3 k' ρ')
    (hB1 : 1 ≤ B) (aux_sym_9862 : G (card (auxDef_117 α β (auxDef_11557 σ κ)) +
      card (β ⊕ Unit ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ) + n + 3 + k') ≤ B)
    (hρ : 0 < ρ) (h_step_36804 : ρ ≤ 1) (h_step_17822 : ρ * (2 * g * (G (card (auxDef_11557 σ κ)) + 1)) ≤ 1)
    (h_step_9996 : ρ * G (g * g + g + 4) ≤ ρ') (h_step_2917 : ρ ≤ ρ') (hr₀ : r₀ * g = 1) :
    ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      NumberFieldMvpolyStruct den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * aux_sym_4393 (z (.inl u)) →
      (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* AuxNs265 p), k < p → IsUnit (s M) →
        aux_sym_5221 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        AuxNs2862 p _ n (specialize (s ∘ c) den)
            (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
      AuxNs1135 κ (r₀ * J) fun i => z (.inl (e i)) := by
  intro F _ _ J γ' c z τ M hP hγ' h_step_34892 h_step_12634
  by_contra hno
  set μ := auxDef_11557 σ κ with hμ
  set cs := G (card μ) with hcs
  set m := card μ with hm
  have hl := aux_lem_23513 F
  obtain ⟨hfE, aux_sym_9614⟩ := aux_sym_8186 F
  have h_step_29764 : 1 ≤ aux_sym_7889 F := hfE ▸ (aux_sym_9614 1).1
  have h_step_25641 : aux_sym_7889 F ≤ ρ * J := by rw [← hfE]; exact ((aux_sym_9614 1).2.2 B hB1).trans hP.aux_sym_7170
  have h_step_35628 : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have h_step_19538 : ρ * J ≤ J := mul_le_of_le_one_left h_step_35628.le h_step_36804
  have h_step_16027 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have h_step_45943 : aux_sym_7889 F ≤ J := by linarith
  have h_step_4606 : r₀ = 1 / g := (eq_div_iff (by positivity)).2 hr₀
  have h_step_34735 : 0 < r₀ := by rw [h_step_4606]; positivity
  have h_step_8946 : r₀ ≤ 1 := by rw [h_step_4606, div_le_one (by positivity)]; exact_mod_cast hg
  have h_step_2540 : ∀ x : 𝓞 F, 0 ≤ aux_sym_2211 x := fun x => (hl.2 x 0).2.2.2.1
  have hz : ∀ l, aux_sym_2211 (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 h_step_35628.le)
  have h_step_31128 : ∀ l, 0 ≤ τ l := fun l => (mul_nonneg_iff_of_pos_right h_step_35628).1
      ((h_step_2540 _).trans (hP.size l).1)
  have h_step_4260 := hG.aux_le_lem_2123 (g + n + k + a + a' + κ + E + Γ)
  have hkk' : k ≤ k' := by omega
  have h_step_35688 : a ≤ k' := by omega
  have h_step_5280 : Γ ≤ k' := by omega
  have h_step_52668 : g * g + g + 4 ≤ k' := by omega
  have hK1 : ((c₀ * k + 4 + E * (G g * (k + 1)) : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  have hK2 : ((2 * W + cs : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show _ ≤ k' by omega)
  have aux_sym_2065 : ((k + G g * (k + 1) + m * (W + cs) + m.factorial : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  push_cast at hK1 hK2 aux_sym_2065
  have h_step_9919 : (1 : ℝ) ≤ k' := by exact_mod_cast (show 1 ≤ k' by omega)
  have hinv : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h_step_9919
  have aux_sym_7253 : (W : ℝ) = κ * k + cs + 2 := by rw [hW]; push_cast; ring
  have h_step_29363 : (Γ : ℝ) = 2 * g * (c₀ * k + a' * (W + 1) + 1) := by rw [hΓ]; push_cast; ring
  set y : μ → 𝓞 F := fun i => (i.1).prod fun j m => z (.inl (e j)) ^ m with h_step_11123
  have hy : ∀ i, aux_sym_2211 (y i) ≤ κ * k * J := fun i => by
    have h := aux_le_lem_2639 aux_lem_23513 i.1 (fun j => z (.inl (e j))) (B := k * J) fun j => hz _
    rw [i.2, ← mul_assoc] at h
    exact h
  have hrel : ∀ cc : μ → 𝓞 F, (∀ i, aux_sym_2211 (cc i) ≤ r₀ * J) → ∑ i, cc i * y i = 0 → cc = 0 := by
    intro cc hcc hsum
    by_contra aux_sym_8036
    exact hno (aux_lem_20779 σ μ κ Subtype.val Subtype.val_injective (fun b => b.2) F
        (fun j => z (.inl (e j)))
      (r₀ * J) cc (by positivity) hcc aux_sym_8036 hsum)
  obtain ⟨C, h_step_32698, hC⟩ := short μ
  have h_step_35424 : (0 : ℝ) ≤ cs := Nat.cast_nonneg _
  have h_step_8366 : 0 ≤ aux_sym_7889 F := by linarith
  have h_step_38007 : C * aux_sym_7889 F ≤ cs * aux_sym_7889 F := mul_le_mul_of_nonneg_right h_step_32698 h_step_8366
  have h_step_23662 : (cs : ℝ) * ρ ≤ r₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left h_step_17822 h_step_34735.le
    have h2 : r₀ * (ρ * (2 * g * ((cs : ℝ) + 1))) = 2 * ((cs : ℝ) * ρ) + 2 * ρ := by
      linear_combination (2 * ρ * (cs + 1)) * hr₀
    linarith only [h1, h2, hρ]
  have h_step_34926 : (cs : ℝ) * aux_sym_7889 F ≤ r₀ * J / 2 := by
    have h1 := mul_le_mul_of_nonneg_left h_step_25641 h_step_35424
    have h2 := mul_le_mul_of_nonneg_right h_step_23662 h_step_35628.le
    have h3 : (cs : ℝ) * (ρ * J) = cs * ρ * J := by ring
    have h4 : r₀ / 2 * J = r₀ * J / 2 := by ring
    linarith only [h1, h2, h3, h4]
  have h_step_22708 : 0 ≤ r₀ * J := by positivity
  set h_step_47567 : ℝ := r₀ * J + κ * k * J + cs * aux_sym_7889 F with h_step_13688
  have h_step_34973 : 0 ≤ h_step_47567 := by
    have : (0 : ℝ) ≤ κ * k * J := by positivity
    have : 0 ≤ (cs : ℝ) * aux_sym_7889 F := mul_nonneg h_step_35424 h_step_8366
    linarith
  set w : ℕ := ⌈Real.exp h_step_47567⌉₊ with h_step_21501
  have h_step_34010 : 1 ≤ Real.exp h_step_47567 := Real.one_le_exp h_step_34973
  have h_step_23441 : Real.exp h_step_47567 ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast h_step_34010.trans h_step_23441
  have h_step_22472 : (0 : ℝ) < w := by exact_mod_cast hw1
  have h_step_4315 : h_step_47567 ≤ Real.log w := (Real.log_exp h_step_47567).symm.le.trans
      (Real.log_le_log (Real.exp_pos _) h_step_23441)
  have h_step_42430 : Real.log w ≤ h_step_47567 + 1 := by
    have h_step_46664 : (w : ℝ) < Real.exp h_step_47567 + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (h_step_47567 + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos h_step_47567).le
      linarith
    exact (Real.log_le_log h_step_22472 h2).trans (Real.log_exp _).le
  have h_step_45447 : (cs : ℝ) * aux_sym_7889 F ≤ cs * J := mul_le_mul_of_nonneg_left h_step_45943 h_step_35424
  have h_step_21091 : r₀ * J ≤ J := mul_le_of_le_one_left h_step_35628.le h_step_8946
  have h_step_6928 : Real.log w ≤ W * J := by
    have h : (W : ℝ) * J = κ * k * J + cs * J + 2 * J := by rw [aux_sym_7253]; ring
    linarith only [h_step_42430, h_step_13688, h_step_21091, h_step_45447, hJ1, h]
  have h_step_13752 : aux_sym_2211 (w : 𝓞 F) = Real.log w := by
    have h := aux_eq_lem_9112 (F := F) aux_lem_23513 w
    rw [h]
    unfold aux_sym_5167.aux_sym_17
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, aux_sym_6395, hb⟩ := hC F y w (r₀ * J) (κ * k * J) h_step_22708 hy (by linarith) hrel
  set mm : μ → μ → 𝓞 F := fun b i => t b * y i + (w : 𝓞 F) * v b i with h_step_15100
  have hmm : ∀ b i, aux_sym_2211 (mm b i) ≤ Real.log w - r₀ * J + cs * aux_sym_7889 F := fun b i => by
    linarith [(hb b i).1]
  have h_step_45369 : ∀ b i, aux_sym_2211 (mm b i) ≤ (W + cs) * J := fun b i => by
    have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
    linarith only [hmm b i, h_step_6928, h_step_45447, h_step_22708, h]
  have h_step_26790 : ∀ b, aux_sym_2211 (t b) ≤ 2 * W * J := fun b => by linarith [(hb b b).2.1]
  have h_step_144 : ∀ b i, aux_sym_2211 (v b i) ≤ 2 * W * J := fun b i => by linarith [(hb b i).2.2]
  set D := aux_sym_636 c (z ∘ Sum.inl) den with h_step_7547
  have h_step_40706 : (0 : ℝ) ≤ k * J := by positivity
  have h_step_28526 : J ≤ (k + 1) * J := by linarith only [h_step_40706, show ((k : ℝ) + 1) * J = k * J + J by ring]
  have h_step_27728 : (1 : ℝ) ≤ (k + 1) * J := hJ1.trans h_step_28526
  have h_step_19628 : aux_sym_2211 D ≤ G g * ((k + 1) * J) :=
    ((bound γ α den g hden).2 F c ((k + 1) * J) h_step_27728
        (fun j => (hP.small j).trans (h_step_19538.trans h_step_28526))).2
      (z ∘ Sum.inl) fun l => (hz (.inl l)).trans
          (by linarith only [h_step_35628, show ((k : ℝ) + 1) * J = k * J + J by ring])
  have h_step_29496 : (0 : ℝ) ≤ c₀ * k * J := by positivity
  have hXe : ((c₀ : ℝ) * k + 2) * J = c₀ * k * J + 2 * J := by ring
  have h_step_4308 : 2 * aux_sym_7889 F ≤ (c₀ * k + 2) * J := by linarith only [h_step_45943, h_step_29496, hXe]
  obtain ⟨a0, ha0, hU⟩ := cancel F (D ^ E) ((c₀ * k + 2) * J) (pow_ne_zero E hP.aux_sym_3930) h_step_4308
  set U := 1 + a0 * D ^ E with h_step_6651
  have hUle : aux_sym_2211 U ≤ (c₀ * k + 4 + E * (G g * (k + 1))) * J := by
    have h1 := (hl.2 1 (a0 * D ^ E)).2.1
    rw [aux_eq_zero_lem_1262 aux_lem_23513, max_eq_right (h_step_2540 _)] at h1
    have h2 := (hl.2 a0 (D ^ E)).1
    have h3 := (aux_le_lem_2234 aux_lem_23513 D E).trans (mul_le_mul_of_nonneg_left h_step_19628 (Nat.cast_nonneg E))
    have h4 : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
        c₀ * k * J + 2 * J + E * (G g * ((k + 1) * J)) + 2 * J := by ring
    linarith only [h1, h2, h3, h4, ha0, hJ1, hXe]
  have h_step_30655 : (c₀ * k + 1) * J ≤ aux_sym_4393 U := by
    have h : ((c₀ : ℝ) * k + 1) * J = c₀ * k * J + J := by ring
    linarith only [hU, hXe, h, hJ1]
  set x : auxDef_117 α β μ → 𝓞 F := Sum.elim z (Sum.elim ![a0, U, (w : 𝓞 F)]
    (Sum.elim t fun q => if q.2.2 then mm q.1 q.2.1 else v q.1 q.2.1)) with h_step_5469
  have h_step_31047 : (W : ℝ) * J ≤ 2 * W * J := by
    have : (0 : ℝ) ≤ W * J := by positivity
    linarith
  have h_step_1745 := mul_le_mul_of_nonneg_right hK2 h_step_35628.le
  have h_step_55359 : ∀ l, aux_sym_2211 (x (.inr l)) ≤ k' * J := by
    have h_step_33336 := mul_le_mul_of_nonneg_right hK1 h_step_35628.le
    have h_step_28138 : (2 * (W : ℝ) + cs) * J = 2 * W * J + cs * J := by ring
    have h_step_11584 : (0 : ℝ) ≤ cs * J := by positivity
    rintro (i | b | ⟨b, i, _ | _⟩)
    · fin_cases i
      · show aux_sym_2211 a0 ≤ k' * J
        have h : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
            c₀ * k * J + 2 * J + (2 * J + E * (G g * (k + 1)) * J) := by ring
        have : (0 : ℝ) ≤ E * (G g * (k + 1)) * J := by positivity
        linarith only [ha0, hXe, h, h_step_33336, hJ1, this]
      · exact hUle.trans h_step_33336
      · show aux_sym_2211 (w : 𝓞 F) ≤ k' * J
        rw [h_step_13752]
        linarith only [h_step_6928, h_step_31047, h_step_1745, h_step_28138, h_step_11584]
    · show aux_sym_2211 (t b) ≤ k' * J
      linarith only [h_step_26790 b, h_step_1745, h_step_28138, h_step_11584]
    · show aux_sym_2211 (v b i) ≤ k' * J
      linarith only [h_step_144 b i, h_step_1745, h_step_28138, h_step_11584]
    · show aux_sym_2211 (mm b i) ≤ k' * J
      have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
      linarith only [h_step_45369 b i, h_step_1745, h_step_28138, h, h_step_31047]
  set h_step_44867 : auxDef_117 α β μ → ℝ := Sum.elim τ fun l => aux_sym_2211 (x (.inr l)) / J with h_step_53564
  have h_step_25701 : ∀ l, aux_sym_2211 (x l) ≤ h_step_44867 l * J ∧ h_step_44867 l ≤ k' := by
    rintro (l | l)
    · exact ⟨(hP.size l).1, (hP.size l).2.trans (by exact_mod_cast hkk')⟩
    · exact ⟨(div_mul_cancel₀ _ h_step_35628.ne').symm.le, (div_le_iff₀ h_step_35628).2 (h_step_55359 l)⟩
  set rels : β ⊕ Unit ⊕ μ × μ → MvPolynomial (auxDef_117 α β μ) (𝓞 F) :=
    fun q => specialize c (mvpolyDef_288 den num e E (Subtype.val : μ → σ →₀ ℕ) q) with h_step_20642
  have aux_sym_398 : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = aux_sym_636 c (z ∘ Sum.inl) f := fun f =>
    aux_lem_147 γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have h_step_53351 : ∀ q, (rels q).totalDegree ≤ k' ∧ (∀ a, aux_sym_2211 ((rels q).coeff a) ≤ ρ' * J) ∧
      eval x (rels q) = 0 := by
    intro q
    have hbq := bound γ (auxDef_117 α β μ) (mvpolyDef_288 den num e E Subtype.val q) (g * g + g + 4)
      (of_mvpoly_lem_261 den num e E Subtype.val hg hden hnum hE (fun i => i.2.trans_le hκ) q)
    refine ⟨(hbq.1 _ c).trans h_step_52668, fun a => ((hbq.2 F c (ρ * J) h_step_16027 hP.small).1 a).trans ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right h_step_9996 h_step_35628.le
      have h2 : ((G (g * g + g + 4) : ℕ) : ℝ) * (ρ * J) = ρ * G (g * g + g + 4) * J := by ring
      linarith only [h1, h2]
    · show eval x (specialize c (mvpolyDef_288 den num e E Subtype.val q)) = 0
      rw [of_mvpoly_lem_392]
      rcases q with l | _ | ⟨b, i⟩
      · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
          rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
        rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
        show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl)
            (specialize c (num l)) = 0
        rw [aux_sym_398, aux_sym_398, hP.rel l, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 1)) - (1 + X (Sum.inr (Sum.inl 0)) *
          rename (Sum.inl ∘ Sum.inl) (specialize c den) ^ E)) = 0
        rw [map_sub, map_add, map_one, map_mul, map_pow, eval_X, eval_X, eval_rename]
        show U - (1 + a0 * eval (z ∘ Sum.inl) (specialize c den) ^ E) = 0
        rw [aux_sym_398]
        exact sub_self _
      · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X
            (Sum.inr (Sum.inr (Sum.inl b))) *
          rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (Subtype.val i) 1) + X (Sum.inr (Sum.inl 2)) *
            X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
        rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename,
            eval_monomial, one_mul]
        exact sub_self (mm b i)
  set aux_sym_10448 : ℝ := (Real.log w - r₀ * J + cs * aux_sym_7889 F) / J with h_step_40724
  have h_step_18671 : 0 ≤ aux_sym_10448 := by
    have h1 : (0 : ℝ) ≤ κ * k * J := by positivity
    have h2 : 0 ≤ (cs : ℝ) * aux_sym_7889 F := mul_nonneg h_step_35424 h_step_8366
    exact div_nonneg (by linarith only [h_step_4315, h_step_13688, h1, h2]) h_step_35628.le
  have h_step_4815 : aux_sym_10448 ≤ W := by
    rw [h_step_40724, div_le_iff₀ h_step_35628]
    linarith only [h_step_6928, h_step_34926, h_step_22708]
  set h_step_7962 : ℕ → ℝ := fun j => match j with
    | 0 => c₀ * k
    | 1 => γ'
    | _ => c₀ * k + (a' + Γ) * aux_sym_10448 with h_step_33039
  have h_step_22418 : ∀ j < 3, auxDef_303 a Γ j ≤ k' ∧ 0 ≤ h_step_7962 j ∧
      h_step_7962 j + 1 / k' ≤ auxDef_303 a Γ j * (aux_sym_4393 (x (auxDef_9153 u j)) / J) := by
    intro j hj
    interval_cases j
    · refine ⟨show 1 ≤ k' by omega, show (0 : ℝ) ≤ c₀ * k by positivity, ?_⟩
      show (c₀ * k : ℝ) + 1 / k' ≤ ((1 : ℕ) : ℝ) * (aux_sym_4393 U / J)
      rw [Nat.cast_one, one_mul, le_div_iff₀ h_step_35628]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv ((c₀ : ℝ) * k)) h_step_35628.le
      linarith only [this, h_step_30655]
    · refine ⟨h_step_35688, hγ', ?_⟩
      show γ' + 1 / k' ≤ (a : ℝ) * (aux_sym_4393 (z (.inl u)) / J)
      rw [← mul_div_assoc, le_div_iff₀ h_step_35628]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv γ') h_step_35628.le
      linarith only [this, h_step_34892]
    · refine ⟨h_step_5280, show (0 : ℝ) ≤ c₀ * k + (a' + Γ) * aux_sym_10448 by positivity, ?_⟩
      show (c₀ * k : ℝ) + (a' + Γ) * aux_sym_10448 + 1 / k' ≤ (Γ : ℝ) * (aux_sym_4393 (w : 𝓞 F) / J)
      rw [log_eq_of_number_field_lem w hw1]
      exact aux_le_lem_6272 h_step_35628 h_step_40724 h_step_34926 h_step_4815 (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_step_29363 hr₀ hinv
  have aux_sym_7333 : M * D * (Matrix.of mm).det ≠ 0 := mul_ne_zero (mul_ne_zero hP.modulus.1 hP.aux_sym_3930) aux_sym_6395
  have h_step_35219 : aux_sym_4393 (M * D * (Matrix.of mm).det) ≤ k' * J := by
    rw [aux_eq_lem_8673 (mul_ne_zero hP.modulus.1 hP.aux_sym_3930) aux_sym_6395, aux_eq_lem_8673 hP.modulus.1 hP.aux_sym_3930]
    have h1 := hP.modulus.2
    have h2 := (aux_le_lem_10065 D).trans h_step_19628
    have h3 := (aux_le_lem_10065 _).trans (det_le_of_matrix_lem_3 aux_lem_23513 (Matrix.of mm) (B := (W + cs) * J)
        (by positivity)
      fun b j => h_step_45369 b j)
    have h4 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h5 := mul_le_mul_of_nonneg_right aux_sym_2065 h_step_35628.le
    have aux_sym_10106 : ((k : ℝ) + G g * (k + 1) + m * (W + cs) + m.factorial) * J =
        k * J + G g * ((k + 1) * J) + m * ((W + cs) * J) + m.factorial * J := by ring
    linarith only [h1, h2, h3, h4, h5, aux_sym_10106]
  have h_step_19785 : numberFieldFinrankLogDef_10 (G (card (auxDef_117 α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k')) F ≤
      ρ' * J :=
    ((aux_sym_9614 _).2.2 B aux_sym_9862).trans (hP.aux_sym_7170.trans (mul_le_mul_of_nonneg_right h_step_2917 h_step_35628.le))
  obtain ⟨p, hp, σ', hunit, hkp, h_step_40646⟩ := h_step_39170 F J x rels (auxDef_9153 u) (auxDef_303 a Γ) h_step_44867 h_step_7962
    (M * D * (Matrix.of mm).det) h_step_19785 h_step_25701 h_step_53351 h_step_22418 aux_sym_7333 h_step_35219
  have h_step_16601 : IsUnit (σ' (D * (Matrix.of mm).det)) :=
      isUnit_of_dvd_unit (map_dvd σ' ⟨M, by ring⟩) hunit
  have h_step_32482 : IsUnit (σ' D) := isUnit_of_dvd_unit (map_dvd σ' (dvd_mul_right D _)) h_step_16601
  have h_step_19339 : IsUnit (σ' M) := isUnit_of_dvd_unit
      (map_dvd σ' ⟨D * (Matrix.of mm).det, by ring⟩) hunit
  have h_step_25164 : eval (σ' ∘ (z ∘ Sum.inl)) (specialize (σ' ∘ c) den) = σ' D :=
    aux_lem_147 γ α _ _ σ' c (z ∘ Sum.inl) den
  have h_step_18519 := aux_lem_30854 p _ n α β (specialize (σ' ∘ c) den) (σ' ∘ (z ∘ Sum.inl)) hn
    (by rw [h_step_25164]; exact coeff_ne_zero_lem_13 h_step_32482)
  have hK := h_step_12634 p σ' (lt_of_le_of_lt hkk' hkp) h_step_19339 h_step_18519
  have h_step_10063 : (fun q => MvPolynomial.map σ' (rels q)) =
      mvpolyDef_41 (specialize (σ' ∘ c) den)
          (fun l => specialize (σ' ∘ c) (num l)) e E Subtype.val :=
    funext fun q => by
      show MvPolynomial.map σ' (specialize c (mvpolyDef_288 den num e E Subtype.val q)) = _
      rw [eq_of_mvpoly_ring_hom_lem_28, of_mvpoly_lem_392]
  rw [h_step_10063] at h_step_40646
  have h_step_13704 : ∀ l, 0 ≤ h_step_44867 l := by
    rintro (l | l)
    · exact h_step_31128 l
    · exact div_nonneg (h_step_2540 _) h_step_35628.le
  have h_step_43447 : ∀ b i, h_step_44867 (.inr (.inr (.inr (b, i, true)))) ≤ aux_sym_10448 := fun b i =>
    div_le_div_of_nonneg_right (hmm b i) h_step_35628.le
  have aux_sym_6647 := hc₀ Γ k' (by omega) p α β σ μ (specialize (σ' ∘ c) den)
      (fun l => specialize (σ' ∘ c) (num l))
    e u Subtype.val h_step_44867 γ' k aux_sym_10448 h_step_7962 ((bound γ α den g hden).1 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) h_step_13704 (fun l => (hP.size l).2) h_step_43447 hK le_rfl le_rfl le_rfl
        (fun l => σ' (x l)) h_step_40646
  have h_step_42017 : (Matrix.of fun b j => σ' (x (.inr (.inr (.inr (b, j, true)))))).det =
      σ' (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have h_step_24592 : eval (fun l => σ' (x (.inl (.inl l)))) (specialize (σ' ∘ c) den) = σ' D := h_step_25164
  rw [h_step_24592, h_step_42017, ← map_mul] at aux_sym_6647
  exact coeff_ne_zero_lem_13 h_step_16601 aux_sym_6647

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439.AuxNs4282

end
