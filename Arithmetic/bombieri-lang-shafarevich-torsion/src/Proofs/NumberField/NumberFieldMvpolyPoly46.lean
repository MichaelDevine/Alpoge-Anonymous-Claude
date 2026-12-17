module
public import Proofs.NumberField.NumberFieldMvpolyPolyDefs
public import Proofs.MvPolynomial.MvpolyPolyMatrix9

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910.AuxNs35
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_6479 (aux_sym_5179)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}


variable {τ K : Type} [Field K] {w : τ → K}

theorem aux_sym_3880 {g g' : ℕ} {x : K} (h : g ≤ g') (hx : AuxNs6360 g w x) : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := hx
  exact ⟨a, b, AuxNs3435.aux_sym_6714 h ha, AuxNs3435.aux_sym_6714 h hb, aux_sym_989, hab⟩

theorem mvpoly_lem_121 (g : ℕ) : aux_sym_388 g (1 : MvPolynomial τ ℤ) := by
  have := AuxNs3435.mvpoly_lem_66 (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  simpa using this

theorem aeval_lem_77 {g : ℕ} {P : MvPolynomial τ ℤ} (hP : aux_sym_388 g P) : AuxNs6360 g w (aeval w P) :=
  ⟨P, 1, hP, mvpoly_lem_121 g, by simp, by simp⟩

theorem aux_lem_26158 (i : τ) : AuxNs6360 1 w (w i) := by
  simpa using aeval_lem_77 (w := w) (AuxNs3435.mvpoly_lem_226 i)

theorem aux_lem_1836 (g : ℕ) : AuxNs6360 g w (0 : K) := by
  simpa using aeval_lem_77 (w := w) (AuxNs3435.mvpoly_lem_83 (σ := τ) g)

theorem aux_lem_33085 {g g' : ℕ} {x y : K} (hx : AuxNs6360 g w x) (hy : AuxNs6360 g' w y) :
    AuxNs6360 (g + g') w (x * y) := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := hx
  obtain ⟨a', b', ha', hb', h_step_1158, hab'⟩ := hy
  refine ⟨a * a', b * b', AuxNs3435.aux_lem_8754 ha ha', AuxNs3435.aux_lem_8754 hb hb', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero aux_sym_989 h_step_1158
  · rw [map_mul, map_mul, ← hab, ← hab']; ring

theorem aux_lem_32494 {g g' : ℕ} {x y : K} (hx : AuxNs6360 g w x) (hy : AuxNs6360 g' w y) :
    AuxNs6360 (g + g' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := hx
  obtain ⟨a', b', ha', hb', h_step_1158, hab'⟩ := hy
  have h1 := AuxNs3435.aux_lem_8754 ha hb'
  have h2 := AuxNs3435.aux_lem_8754 ha' hb
  rw [add_comm g' g] at h2
  refine ⟨a * b' + a' * b, b * b', AuxNs3435.aux_lem_33424 h1 h2,
    AuxNs3435.aux_sym_6714 (Nat.le_succ _) (AuxNs3435.aux_lem_8754 hb hb'), ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero aux_sym_989 h_step_1158
  · rw [map_mul, map_add, map_mul, map_mul, ← hab, ← hab']; ring

theorem aux_lem_32900 {g : ℕ} {x : K} (hx : AuxNs6360 g w x) : AuxNs6360 g w (-x) := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := hx
  exact ⟨-a, b, AuxNs3435.aux_lem_16499 ha, hb, aux_sym_989, by rw [map_neg, ← hab]; ring⟩

theorem aux_lem_9051 {g g' : ℕ} {x y : K} (hx : AuxNs6360 g w x) (hy : AuxNs6360 g' w y) :
    AuxNs6360 (g + g' + 1) w (x - y) := by
  simpa [sub_eq_add_neg] using aux_lem_32494 hx (aux_lem_32900 hy)

theorem aux_lem_26012 {g g' : ℕ} {x y : K} (hx : AuxNs6360 g w x) (hy : AuxNs6360 g' w y) (hy0 : y ≠ 0) :
    AuxNs6360 (g + g') w (x / y) := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := hx
  obtain ⟨a', b', ha', hb', h_step_1158, hab'⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero h_step_1158 hy0
  refine ⟨a * b', b * a', AuxNs3435.aux_lem_8754 ha hb', AuxNs3435.aux_lem_8754 hb ha', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero aux_sym_989 ha0
  · rw [map_mul, map_mul, ← hab, ← hab']; field_simp

theorem aux_lem_15565 {g : ℕ} {x : K} (hx : AuxNs6360 g w x) (k : ℕ) : AuxNs6360 (k * g) w (x ^ k) := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := hx
  refine ⟨a ^ k, b ^ k, AuxNs3435.aux_lem_9332 ha k, AuxNs3435.aux_lem_9332 hb k, ?_, ?_⟩
  · rw [map_pow]; exact pow_ne_zero _ aux_sym_989
  · rw [map_pow, map_pow, ← hab]; ring

theorem sum_lem_247 {ι : Type} {g : ℕ} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, AuxNs6360 g w (f i)) :
    AuxNs6360 (S.card * (g + 1)) w (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using aux_lem_1836 (w := w) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine aux_sym_3880 (le_of_eq (by ring)) (aux_lem_32494 (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem aeval_eq_of_mvpoly_lem_62 {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ)
    (hφ : w ∘ φ = Sum.elim c t) (Q : MvPolynomial (γ' ⊕ ι) ℤ) : aux_sym_5167.V.aux_sym_636 c t Q = aeval w (rename φ Q) := by
  rw [aeval_rename, hφ]
  simp [aux_sym_5167.V.aux_sym_636, aeval_def, algebraMap_int_eq]

theorem of_mvpoly_lem_429 {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {Q : MvPolynomial (γ' ⊕ ι) ℤ} (hQ : aux_sym_388 m Q) : AuxNs6360 m w (aux_sym_5167.V.aux_sym_636 c t Q) := by
  rw [aeval_eq_of_mvpoly_lem_62 c t φ hφ]
  exact aeval_lem_77 (AuxNs3435.aux_sym_10023 hQ φ)

theorem of_mvpoly_poly_lem_33 {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {ϑ : K} (aux_sym_4395 : AuxNs6360 m w ϑ) {P : Polynomial (MvPolynomial (γ' ⊕ ι) ℤ)} (hP : AuxNs4315 m P) :
    AuxNs6360 ((m + 1) ^ 3) w (aux_sym_5167.V.mvpolyPolyEvalDef_14 c t ϑ P) := by
  unfold aux_sym_5167.V.mvpolyPolyEvalDef_14
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP.1)]
  refine aux_sym_3880 ?_ (sum_lem_247 (g := m + m * m) _ _ fun i hi => ?_)
  · rw [Finset.card_range]
    have : m + m * m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    calc (m + 1) * (m + m * m + 1) ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ = (m + 1) ^ 3 := by ring
  · have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact aux_sym_3880 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi') _)
      (aux_lem_33085 (of_mvpoly_lem_429 c t φ hφ (hP.2 i)) (aux_lem_15565 aux_sym_4395 i))

theorem poly_of_mvpoly_lem {ι : Type} {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)} (hP : AuxNs4315 m P) :
    AuxNs4315 (2 * m) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := hP.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hn : n + 1 ≤ m
  · have hC : ((n : MvPolynomial ι ℤ) + 1) = C ((n : ℤ) + 1) := by simp
    rw [hC, two_mul]
    refine AuxNs3435.aux_lem_8754 (hP.2 _) (AuxNs3435.mvpoly_lem_66 ?_)
    have : n + 1 < 2 ^ m := lt_of_le_of_lt hn Nat.lt_two_pow_self
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), zero_mul]
    exact AuxNs3435.mvpoly_lem_83 _

theorem mvpoly_poly_eq_lem_64 {ι : Type} (k : ι) (P : Polynomial (MvPolynomial ι ℤ)) (j : ℕ) :
    (P.sum fun n b => Polynomial.monomial n (pderiv k b)).coeff j = pderiv k (P.coeff j) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem mvpoly_poly_lem_57 {ι : Type} (k : ι) {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (hP : AuxNs4315 m P) : AuxNs4315 (2 * m) (P.sum fun n b => Polynomial.monomial n (pderiv k b)) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [mvpoly_poly_eq_lem_64, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), map_zero]
  · rw [mvpoly_poly_eq_lem_64]
    exact AuxNs3435.mvpoly_lem_307 (hP.2 j) k

omit [Fintype σ] [DecidableEq σ] in
theorem card_of_mvpoly_poly_lem_2 (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ ⊕ Fin s → K)
    (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t) {g₀ : ℕ} (hz : ∀ k, AuxNs6360 1 w (z k))
    (aux_sym_4395 : AuxNs6360 g₀ w ϑ) {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : AuxNs4315 g₀ f)
    (hW : AuxNs4315 g₀ 𝒮.W) (h_step_30850 : aux_sym_5167.V.mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) :
    AuxNs6360 (2 * ((card γ + s) * ((2 * g₀ + 1) ^ 3 + 2)) + 2 * (2 * g₀ + 1) ^ 3 + 1) w
      (𝒮.AuxNs336 c t ϑ z f) := by
  set H := (2 * g₀ + 1) ^ 3 with hH
  have h_step_11649 : AuxNs6360 (2 * g₀) w ϑ := aux_sym_3880 (by omega) aux_sym_4395
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), AuxNs4315 g₀ h →
      AuxNs6360 ((card γ + s) * (H + 2)) w
        (∑ k, z k * aux_sym_5167.V.mvpolyPolyEvalDef_14 c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))) := by
    intro h hh
    have := sum_lem_247 (g := 1 + H) Finset.univ _ fun k _ =>
      aux_lem_33085 (hz k) (of_mvpoly_poly_lem_33 c t φ hφ h_step_11649 (mvpoly_poly_lem_57 k hh))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    exact aux_sym_3880 (le_of_eq (by ring)) this
  have hE : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), AuxNs4315 g₀ h →
      AuxNs6360 H w (aux_sym_5167.V.mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative h)) := fun h hh =>
    of_mvpoly_poly_lem_33 c t φ hφ h_step_11649 (poly_of_mvpoly_lem hh)
  have key := aux_lem_9051 (hd f hf) (aux_lem_26012 (aux_lem_33085 (hE f hf) (hd _ hW)) (hE _ hW) h_step_30850)
  exact aux_sym_3880 (le_of_eq (by ring)) key

omit [Fintype σ] [DecidableEq σ] in
theorem card_lem_74 {τ : Type} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ)
    (z : γ → ℚ) (l : σ ⊕ Fin r) (w : τ → ℚ) (g₀ : ℕ) (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t)
    (ζ : γ → τ) (hζ : w ∘ ζ = z) (i : τ) (hW : AuxNs4315 g₀ 𝒮.W) (hB : AuxNs4315 g₀ 𝒮.B)
    (hA : AuxNs4315 g₀ (𝒮.A l)) (aux_sym_4395 : AuxNs6360 g₀ w ϑ) (hreg : 𝒮.AuxNs315 c t ϑ) :
    AuxNs6360 (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.auxDef_7086 c t ϑ (Sum.elim z 0) l) := by
  have hz : ∀ k, AuxNs6360 1 w (Sum.elim z (0 : Fin s → ℚ) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using aux_lem_26158 (w := w) (ζ k)
    · exact aux_lem_1836 1
  have h_step_40667 := hreg.2.2 l
  unfold AuxNs1544.aux_sym_271 at h_step_40667
  have h_step_37854 : aux_sym_5167.V.mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at h_step_40667; exact h_step_40667 rfl
  have hB0 : aux_sym_5167.V.mvpolyPolyEvalDef_14 c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at h_step_40667; exact h_step_40667 rfl
  have h_step_7257 := aux_sym_3880 (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (of_mvpoly_poly_lem_33 c t φ hφ aux_sym_4395 hA)
  have h_step_21099 := aux_sym_3880 (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (of_mvpoly_poly_lem_33 c t φ hφ aux_sym_4395 hB)
  have hsA := card_of_mvpoly_poly_lem_2 𝒮 c t ϑ _ φ hφ hz aux_sym_4395 hA hW hreg.2.1
  have hsB := card_of_mvpoly_poly_lem_2 𝒮 c t ϑ _ φ hφ hz aux_sym_4395 hB hW hreg.2.1
  have key := aux_lem_33085 (aux_lem_26158 (w := w) i)
    (aux_lem_9051 (aux_lem_26012 hsA h_step_7257 h_step_37854) (aux_lem_26012 hsB h_step_21099 hB0))
  refine aux_sym_3880 ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910.AuxNs35
