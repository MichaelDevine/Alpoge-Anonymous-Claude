import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8
import Proofs.MvPolynomial.MvpolyPolyRingHomEq10
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero6
import Proofs.NumberField.NumberFieldMvpolyMatrix44
import Proofs.MvPolynomial.MvpolyPolyAlgHomEq7
import Proofs.NumberField.NumberFieldMvpolyPolyLt2

noncomputable section

open MvPolynomial aux_sym_5167.V NumberField Module Height

namespace aux_sym_5167.AuxNs5216.AuxNs6741

open aux_sym_5167.AuxNs5216 aux_sym_5167.AuxNs5216.AuxNs5358

section AuxNs2209

variable {F E : Type} [Field F] [Field E]

theorem aux_eq_zero_lem_891 (z : AuxStruct13 F E) : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem]
  exact map_zero z.φ

theorem aux_eq_lem_4012 {π : AuxStruct13 F E} (hπ : AuxNs3083 π) {a : F} (ha : a ∈ π.A) (h0 : π.val a ≠ 0) :
    a⁻¹ ∈ π.A ∧ π.val a⁻¹ = (π.val a)⁻¹ := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (aux_eq_zero_lem_891 π)
  rcases hπ a⁻¹ with h | ⟨h1, h2⟩
  · refine ⟨h, ?_⟩
    have hm := aux_lem_585 π ha h
    rw [mul_inv_cancel₀ ha0, aux_lem_319] at hm
    exact (eq_inv_of_mul_eq_one_right hm.symm)
  · rw [inv_inv] at h2
    exact absurd h2 h0

theorem sum_lem_4 {α : Type} (z : AuxStruct13 F E) (s : Finset α) (c : α → F) (hc : ∀ x ∈ s, c x ∈ z.A) :
    (∑ x ∈ s, c x) ∈ z.A ∧ z.val (∑ x ∈ s, c x) = ∑ x ∈ s, z.val (c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z.A.zero_mem, aux_eq_zero_lem_891]
  | insert x s hx ih =>
    have hcx : c x ∈ z.A := hc x (Finset.mem_insert_self x s)
    have ih' := ih fun y hy => hc y (Finset.mem_insert_of_mem hy)
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact ⟨z.A.add_mem hcx ih'.1, by rw [aux_lem_530 z hcx ih'.1, ih'.2]⟩

variable [CharZero E]

theorem aux_eq_lem_11296 [CharZero F] {π : AuxStruct13 F E} (hπ : AuxNs3083 π) (q : ℚ) : (q : F) ∈ π.A ∧ π.val q = q := by
  have hint : ∀ m : ℤ, (m : F) ∈ π.A ∧ π.val m = m := fun m => by
    have hm : (m : F) ∈ π.A := intCast_mem π.A m
    refine ⟨hm, ?_⟩
    rw [aux_sym_6400 π hm]
    have : (⟨(m : F), hm⟩ : π.A) = (m : π.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  obtain ⟨hd, h_step_37899⟩ := hint q.den
  have aux_sym_6653 : π.val ((q.den : ℤ) : F) ≠ 0 := by
    rw [h_step_37899]
    exact_mod_cast q.den_nz
  obtain ⟨hdi, aux_sym_2075⟩ := aux_eq_lem_4012 hπ hd aux_sym_6653
  obtain ⟨hn, h_step_48919⟩ := hint q.num
  have hq : (q : F) = (q.num : F) * ((q.den : ℤ) : F)⁻¹ := by
    rw [← div_eq_mul_inv, Rat.cast_def]
    push_cast
    rfl
  rw [hq]
  refine ⟨π.A.mul_mem hn hdi, ?_⟩
  rw [aux_lem_585 π hn hdi, h_step_48919, aux_sym_2075, h_step_37899, ← div_eq_mul_inv]
  push_cast
  exact_mod_cast (Rat.num_div_den q)

end AuxNs2209

section numberFieldDef_66

theorem le_of_number_field_lem_99 {E : Type} [Field E] [NumberField E] (q : ℚ) : (q.den : ℝ) ≤ mulHeight₁ (q : E) := by
  obtain ⟨m, hm, hle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ (q : E)
  have h1 : IsIntegral ℤ ((m : ℚ) * q) := by
    have : IsIntegral ℤ (algebraMap ℚ E ((m : ℚ) * q)) := by simpa using hint
    exact isIntegral_algebraMap_iff.mp this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hq : q = Rat.divInt z m := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [eq_intCast] at hz
    rw [hz]
    field_simp
  have hd : (q.den : ℤ) ∣ m := hq ▸ Rat.den_dvd z m
  have : q.den ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (by exact_mod_cast hd)
  calc (q.den : ℝ) ≤ m := by exact_mod_cast this
    _ ≤ _ := hle

theorem alg_hom_le_of_number_field_lem_2 {E : Type} [Field E] [NumberField E] (q : ℚ) :
    logHeight₁ q ≤ logHeight₁ (algebraMap ℚ E q) := by
  have h1 := le_of_number_field_lem_99 (E := E) q
  have h2 : (q.num.natAbs : ℝ) ≤ mulHeight₁ (q : E) := by
    rcases eq_or_ne q 0 with rfl | aux_sym_2439
    · simp
    · have := le_of_number_field_lem_99 (E := E) q⁻¹
      rwa [Rat.cast_inv, mulHeight₁_inv, Rat.den_inv_of_ne_zero aux_sym_2439] at this
  rw [logHeight₁, logHeight₁, Rat.mulHeight₁_eq_max, eq_ratCast]
  apply Real.log_le_log
  · have : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    exact lt_of_lt_of_le this (by push_cast; exact le_max_right _ _)
  · push_cast
    exact max_le (by exact_mod_cast h2) (by exact_mod_cast h1)

end numberFieldDef_66

section Values

variable {F E : Type} [Field F] [Field E]

theorem aux_eq_lem_5263 (z : AuxStruct13 F E) {a : F} (ha : a ∈ z.A) (j : ℕ) : a ^ j ∈ z.A ∧ z.val (a ^ j) = z.val a ^ j := by
  induction j with
  | zero => exact ⟨by rw [pow_zero]; exact z.A.one_mem, by simp [aux_lem_319]⟩
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact ⟨z.A.mul_mem ih.1 ha, by rw [aux_lem_585 z ih.1 ha, ih.2]⟩

variable [CharZero F] [CharZero E]

theorem mvpoly_aeval_eq_lem_82 {π : AuxStruct13 F E} (hπ : AuxNs3083 π) {r : ℕ} {t : Fin r → F} {t₀ : Fin r → ℚ}
    (ht : ∀ j, t j ∈ π.A ∧ π.val (t j) = t₀ j) (R : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval t R ∈ π.A ∧ π.val (MvPolynomial.aeval t R) = (MvPolynomial.eval t₀ R : E) := by
  obtain ⟨h1, h2⟩ := aeval_eq_lem_158 π (aux_eq_lem_11296 hπ) t (fun j => (ht j).1) R
  refine ⟨h1, ?_⟩
  rw [h2]
  simp only [fun j => (ht j).2]
  clear h1 h2
  induction R using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem mvpoly_aeval_mem_lem_6 {π : AuxStruct13 F E} (hπ : AuxNs3083 π) {r n : ℕ} {t : Fin r → F} {t₀ : Fin r → ℚ}
    (ht : ∀ j, t j ∈ π.A ∧ π.val (t j) = t₀ j) {θ : F} (hθ : θ ∈ π.A) (a : Fin n → MvPolynomial (Fin r) ℚ)
    (b : MvPolynomial (Fin r) ℚ) (hb : MvPolynomial.eval t₀ b ≠ 0) :
    (∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) ∈ π.A ∧
      π.val (∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) =
        ∑ j, ((MvPolynomial.eval t₀ (a j) / MvPolynomial.eval t₀ b : ℚ) : E) * π.val θ ^ (j : ℕ) := by
  obtain ⟨hb1, hb2⟩ := mvpoly_aeval_eq_lem_82 (E := E) hπ ht b
  have aux_sym_989 : π.val (MvPolynomial.aeval t b) ≠ 0 := by
    rw [hb2]
    exact_mod_cast hb
  obtain ⟨hi1, aux_sym_3241⟩ := aux_eq_lem_4012 hπ hb1 aux_sym_989
  have h_step_12338 : ∀ j : Fin n, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ) ∈ π.A ∧
      π.val (MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) =
        ((MvPolynomial.eval t₀ (a j) / MvPolynomial.eval t₀ b : ℚ) : E) * π.val θ ^ (j : ℕ) := fun j => by
    obtain ⟨aux_sym_4153, aux_sym_2090⟩ := mvpoly_aeval_eq_lem_82 (E := E) hπ ht (a j)
    obtain ⟨hp1, hp2⟩ := aux_eq_lem_5263 π hθ j
    rw [div_eq_mul_inv]
    have hq : MvPolynomial.aeval t (a j) * (MvPolynomial.aeval t b)⁻¹ ∈ π.A := π.A.mul_mem aux_sym_4153 hi1
    refine ⟨π.A.mul_mem hq hp1, ?_⟩
    rw [aux_lem_585 π hq hp1, aux_lem_585 π aux_sym_4153 hi1, aux_sym_2090, aux_sym_3241, hb2, hp2]
    push_cast
    rw [div_eq_mul_inv]
  obtain ⟨hs1, aux_sym_4074⟩ := sum_lem_4 π Finset.univ _ fun j _ => (h_step_12338 j).1
  exact ⟨hs1, by rw [aux_sym_4074]; exact Finset.sum_congr rfl fun j _ => (h_step_12338 j).2⟩

end Values

end aux_sym_5167.AuxNs5216.AuxNs6741

namespace aux_sym_5167.AuxNs5216

open AuxNs6741 AuxNs5358 Polynomial

theorem aux_lem_9927 : auxDef_4392 := by
  intro h_step_25143 h_step_14946 F ι _ _ _ r t C hFG hT
  classical
  obtain ⟨θ, P, u, v, ρ, h_step_16576, hirr, aux_sym_8921, aux_sym_5102, hadj, hρ, huv, hrep⟩ := aux_sym_2666 hFG hT
  obtain ⟨A1, aux_sym_10729, hB1, h_step_30123⟩ := sum_le_lem_374 P.natDegree
  obtain ⟨A2, aux_sym_7296, aux_sym_4104, aux_sym_1417⟩ := mvpoly_poly_eq_zero_lem_29 P h_step_16576 aux_sym_8921
  obtain ⟨D, K, hD, h_step_6774⟩ := aux_sym_7973 P h_step_16576
  choose a b hb hx using hrep
  have h_step_47145 : ∀ c : MvPolynomial (Fin r) ℚ, c ≠ 0 → MvPolynomial.aeval t c ≠ 0 := fun c hc h0 =>
    hc (hT.1 (by rw [h0, map_zero]))
  have h_step_30650 : ∀ c : MvPolynomial (Fin r) ℚ, c ≠ 0 →
      algebraMap (MvPolynomial (Fin r) ℚ) (FractionRing (MvPolynomial (Fin r) ℚ)) c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc
  let coord : (ι → F) → (ι × Fin P.natDegree → FractionRing (MvPolynomial (Fin r) ℚ)) := fun σ p =>
    algebraMap _ _ (a (σ p.1) p.2) / algebraMap _ _ (b (σ p.1))
  have h_step_44515 : ∀ (x : F) (a' : Fin P.natDegree → MvPolynomial (Fin r) ℚ) (b' : MvPolynomial (Fin r) ℚ), b' ≠ 0 →
      (∀ j, algebraMap _ (FractionRing (MvPolynomial (Fin r) ℚ)) (a x j) / algebraMap _ _ (b x) *
        algebraMap _ _ b' = algebraMap _ _ (a' j)) →
      x = ∑ j, MvPolynomial.aeval t (a' j) / MvPolynomial.aeval t b' * θ ^ (j : ℕ) := by
    intro x a' b' hb' h
    rw [hx x]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have h1 := h j
    rw [div_mul_eq_mul_div, div_eq_iff (h_step_30650 _ (hb x)), ← map_mul, ← map_mul] at h1
    have h2 := congrArg (MvPolynomial.aeval t) (IsFractionRing.injective _ _ h1)
    simp only [map_mul] at h2
    rw [div_eq_div_iff (h_step_47145 _ (hb x)) (h_step_47145 _ hb')]
    exact h2
  have hinj : Function.Injective coord := by
    intro σ σ' h
    funext i
    refine (h_step_44515 (σ i) (a (σ' i)) (b (σ' i)) (hb _) fun j => ?_).trans (hx (σ' i)).symm
    have hij := congrFun h (i, j)
    simp only [coord] at hij
    rw [hij, div_mul_cancel₀ _ (h_step_30650 _ (hb _))]
  let n := P.natDegree
  let N : ℕ := n ^ n
  let aux_sym_1951 : ℝ := ∑ e ∈ Finset.range (N + 1), |C e|
  let aux_sym_9593 : ℝ := 2 * N * Real.log N + 2 * N * (n * n) * Real.log (1 + n) + 2 * N * (n * n) * |K|
  let aux_sym_584 : ℝ := N * |A1| + aux_sym_10729 * n * (N * |A2| + aux_sym_7296 * N + aux_sym_1951 * (1 + aux_sym_9593 + N))
  refine ((h_step_14946 r (ι × Fin P.natDegree) ρ aux_sym_584 hρ).preimage hinj.injOn).subset ?_
  intro σ hσ
  rw [Set.mem_ofPred_eq] at hσ
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  intro a' b' t0 hab aux_sym_8036 p
  obtain ⟨i0, aux_sym_3336⟩ := p
  let h_step_49663 : Fin r → ℚ := fun j => (t0 j : ℚ)
  have h_step_22640 : MvPolynomial.eval h_step_49663 ρ ≠ 0 := fun h0 => aux_sym_8036 (by rw [map_mul]; exact mul_eq_zero_of_left h0 _)
  have aux_sym_989 : MvPolynomial.eval h_step_49663 b' ≠ 0 := fun h0 => aux_sym_8036 (by rw [map_mul]; exact mul_eq_zero_of_right _ h0)
  have h_step_49532 : b' ≠ 0 := fun h0 => aux_sym_989 (by rw [h0, map_zero])
  have h_step_35400 : ∀ i, σ i = ∑ j, MvPolynomial.aeval t (a' (i, j)) / MvPolynomial.aeval t b' * θ ^ (j : ℕ) :=
    fun i => h_step_44515 (σ i) (fun j => a' (i, j)) b' h_step_49532 fun j => hab (i, j)

  let f : Polynomial ℚ := P.map (MvPolynomial.eval h_step_49663)
  have h_step_48781 : f.Monic := h_step_16576.map _
  have h_step_30869 : f.natDegree = n := h_step_16576.natDegree_map _
  have h_step_25818 : f.Separable := by
    have h := congrArg (Polynomial.map (MvPolynomial.eval h_step_49663)) huv
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at h
    refine ⟨Polynomial.C (MvPolynomial.eval h_step_49663 ρ)⁻¹ * u.map (MvPolynomial.eval h_step_49663),
      Polynomial.C (MvPolynomial.eval h_step_49663 ρ)⁻¹ * v.map (MvPolynomial.eval h_step_49663), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← Polynomial.C_mul, inv_mul_cancel₀ h_step_22640, Polynomial.C_1]
  let E := f.SplittingField
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have : NumberField E := ⟨⟩
  have hcard : Fintype.card (f.rootSet E) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree h_step_25818 (Polynomial.SplittingField.splits f), h_step_30869]
  let e : Fin n ≃ f.rootSet E := (Fintype.equivFinOfCardEq hcard).symm
  let rk : Fin n → E := fun k => (e k : E)
  have aux_sym_2180 : Function.Injective rk := Subtype.val_injective.comp e.injective
  have aux_sym_10494 : ∀ k, Polynomial.aeval (rk k) f = 0 := fun k => (Polynomial.mem_rootSet.mp (e k).2).2
  have h_step_12597 : ∀ k, ∃ π : AuxStruct13 F E, AuxNs3083 π ∧ θ ∈ π.A ∧ π.val θ = rk k ∧
      ∀ i, t i ∈ π.A ∧ π.val (t i) = h_step_49663 i := fun k =>
    h_step_25143 F E r t θ P h_step_49663 (rk k) hT.1 hadj h_step_16576 hirr aux_sym_5102 (aux_sym_10494 k)
      (h_step_25818.aeval_derivative_ne_zero (aux_sym_10494 k))
  choose π hπ h_step_11789 h_step_11845 ht using h_step_12597
  have aux_sym_1515 : ∀ k i, σ i ∈ (π k).A ∧ (π k).val (σ i) =
      ∑ j, ((MvPolynomial.eval h_step_49663 (a' (i, j)) / MvPolynomial.eval h_step_49663 b' : ℚ) : E) * rk k ^ (j : ℕ) := by
    intro k i
    rw [h_step_35400 i, ← h_step_11845 k]
    exact mvpoly_aeval_mem_lem_6 (hπ k) (ht k) (h_step_11789 k) (fun j => a' (i, j)) b' aux_sym_989

  obtain ⟨g, h_step_1142, h_step_10762, h_step_435, h_step_34726⟩ := h_step_6774 t0
  let AuxStruct242 : ℝ := ∑ j, logHeight₁ ((t0 j : ℚ))
  let aux_sym_3073 : ℝ := 1 + AuxStruct242
  have h_step_13023 : 0 ≤ AuxStruct242 := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hX1 : 1 ≤ aux_sym_3073 := by simp only [aux_sym_3073]; linarith
  have h_step_54353 : 0 ≤ aux_sym_3073 := by linarith
  have hgen : Algebra.adjoin ℚ (Set.range fun k => (D : E) * rk k) = ⊤ := by
    rw [eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet f]
    refine Algebra.adjoin_le fun x hx => ?_
    have hD0 : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
    have hx' : x = algebraMap ℚ E (D : ℚ)⁻¹ * ((D : E) * rk (e.symm ⟨x, hx⟩)) := by
      simp only [rk, Equiv.apply_symm_apply, map_inv₀, map_natCast]
      field_simp
    rw [hx']
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have hdisc := finrank_log_le_of_number_field_lem_8 (E := E) (n := n) (m := n) (g := g) (x := fun k => (D : E) * rk k)
    (B := Real.exp (K * aux_sym_3073)) h_step_1142 h_step_10762 (fun k => h_step_435 E (rk k) (aux_sym_10494 k)) hgen (Real.exp_pos _).le
    (fun i _ => h_step_34726 i)
  let d := finrank ℚ E
  have aux_sym_1538 : 1 ≤ d := Module.finrank_pos
  have h_step_27621 : d ≤ N := hdisc.1
  have h_step_9018 : (d : ℝ) ≤ N := by exact_mod_cast h_step_27621
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast aux_sym_1538.trans h_step_27621
  have h_step_50472 : (totalWeight E : ℝ) = d := by exact_mod_cast NumberField.totalWeight_eq_finrank E
  let L : ℝ := Real.log |(discr E : ℝ)|
  have h_step_14704 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero E))
  have h_step_28299 : Real.log (1 + n * Real.exp (K * aux_sym_3073)) ≤ Real.log (1 + n) + |K| * aux_sym_3073 := by
    have he1 : 1 ≤ Real.exp (|K| * aux_sym_3073) := Real.one_le_exp (by positivity)
    have aux_sym_5187 : Real.exp (K * aux_sym_3073) ≤ Real.exp (|K| * aux_sym_3073) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self K) h_step_54353)
    have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc Real.log (1 + n * Real.exp (K * aux_sym_3073)) ≤ Real.log ((1 + n) * Real.exp (|K| * aux_sym_3073)) := by
          apply Real.log_le_log (by positivity)
          nlinarith
      _ = Real.log (1 + n) + |K| * aux_sym_3073 := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h_step_36174 : L ≤ aux_sym_9593 * aux_sym_3073 := by
    have h := hdisc.2
    have h_step_33088 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have h_step_31351 : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h_step_45970 : (0 : ℝ) ≤ 2 * N * (n * n) := by positivity
    have hcast : ((n ^ n : ℕ) : ℝ) = (n : ℝ) ^ n := by push_cast; rfl
    calc L ≤ 2 * (n : ℝ) ^ n * (Real.log ((n : ℝ) ^ n) + n * n * Real.log (1 + n * Real.exp (K * aux_sym_3073))) := h
      _ = 2 * N * (Real.log N + n * n * Real.log (1 + n * Real.exp (K * aux_sym_3073))) := by
          simp only [N]; push_cast; ring
      _ ≤ 2 * N * (Real.log N + n * n * (Real.log (1 + n) + |K| * aux_sym_3073)) := by gcongr
      _ = 2 * N * Real.log N + 2 * N * (n * n) * Real.log (1 + n) + 2 * N * (n * n) * |K| * aux_sym_3073 := by ring
      _ ≤ 2 * N * Real.log N * aux_sym_3073 + 2 * N * (n * n) * Real.log (1 + n) * aux_sym_3073 + 2 * N * (n * n) * |K| * aux_sym_3073 := by
          have h1 : 0 ≤ 2 * N * Real.log N := by positivity
          have h2 : 0 ≤ 2 * N * (n * n) * Real.log (1 + n) := by positivity
          nlinarith
      _ = aux_sym_9593 * aux_sym_3073 := by simp only [aux_sym_9593]; ring
  have h_step_16182 : ∀ j, logHeight₁ ((h_step_49663 j : ℚ) : E) ≤ d * logHeight₁ ((t0 j : ℚ)) := by
    intro j
    have h1 := aux_le_lem_1833 (F := E) (t0 j)
    rw [h_step_50472] at h1
    have h2 : Real.log (t0 j).natAbs ≤ logHeight₁ ((t0 j : ℚ)) := by
      rw [Rat.logHeight₁_eq_log_max]
      rcases Nat.eq_zero_or_pos (t0 j).natAbs with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
      · apply Real.log_le_log (by exact_mod_cast h0)
        simp
    calc logHeight₁ ((h_step_49663 j : ℚ) : E) = logHeight₁ ((t0 j : ℤ) : E) := by simp [h_step_49663]
      _ ≤ d * Real.log (t0 j).natAbs := h1
      _ ≤ d * logHeight₁ ((t0 j : ℚ)) := by gcongr
  have hSE : ∑ j, logHeight₁ ((h_step_49663 j : ℚ) : E) ≤ N * AuxStruct242 := by
    calc ∑ j, logHeight₁ ((h_step_49663 j : ℚ) : E) ≤ ∑ j, (d : ℝ) * logHeight₁ ((t0 j : ℚ)) :=
          Finset.sum_le_sum fun j _ => h_step_16182 j
      _ = d * AuxStruct242 := by rw [← Finset.mul_sum]
      _ ≤ N * AuxStruct242 := by gcongr

  have hr : ∀ k, logHeight₁ (rk k) ≤ N * |A2| + aux_sym_7296 * (N * AuxStruct242) := by
    intro k
    have h := aux_sym_1417 E h_step_49663 (rk k) (aux_sym_10494 k)
    rw [h_step_50472] at h
    have h1 : (d : ℝ) * A2 ≤ N * |A2| :=
      (mul_le_mul_of_nonneg_left (le_abs_self A2) (Nat.cast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right h_step_9018 (abs_nonneg A2))
    have h2 : aux_sym_7296 * ∑ j, logHeight₁ ((h_step_49663 j : ℚ) : E) ≤ aux_sym_7296 * (N * AuxStruct242) := mul_le_mul_of_nonneg_left hSE aux_sym_4104
    linarith
  let AuxStruct245 := C d
  have h_step_41877 : |AuxStruct245| ≤ aux_sym_1951 :=
    Finset.single_le_sum (f := fun e => |C e|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h_step_27621))
  have h_step_31440 : 0 ≤ aux_sym_1951 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : ∀ k, logHeight₁ ((π k).val (σ i0)) ≤ aux_sym_1951 * (1 + aux_sym_9593 * aux_sym_3073 + N * AuxStruct242) := by
    intro k
    have h := hσ E (π k) (hπ k) (fun j => (ht k j).1) (fun i => (aux_sym_1515 k i).1) i0
    simp only [fun j => (ht k j).2] at h
    have hY : 0 ≤ 1 + L + ∑ j, logHeight₁ ((h_step_49663 j : ℚ) : E) :=
      add_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)
    calc logHeight₁ ((π k).val (σ i0)) ≤ AuxStruct245 * (1 + L + ∑ j, logHeight₁ ((h_step_49663 j : ℚ) : E)) := h
      _ ≤ |AuxStruct245| * (1 + L + ∑ j, logHeight₁ ((h_step_49663 j : ℚ) : E)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hY
      _ ≤ aux_sym_1951 * (1 + L + ∑ j, logHeight₁ ((h_step_49663 j : ℚ) : E)) := mul_le_mul_of_nonneg_right h_step_41877 hY
      _ ≤ aux_sym_1951 * (1 + aux_sym_9593 * aux_sym_3073 + N * AuxStruct242) := by gcongr
  let γ : Fin n → ℚ := fun j => MvPolynomial.eval h_step_49663 (a' (i0, j)) / MvPolynomial.eval h_step_49663 b'
  have h_step_26225 := h_step_30123 E rk (fun k => (π k).val (σ i0)) (fun j => (γ j : E)) aux_sym_2180 (fun k => (aux_sym_1515 k i0).2) aux_sym_3336
  rw [h_step_50472] at h_step_26225
  have hsum : ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) ≤
      n * (N * |A2| + aux_sym_7296 * (N * AuxStruct242) + aux_sym_1951 * (1 + aux_sym_9593 * aux_sym_3073 + N * AuxStruct242)) := by
    calc ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) ≤
          ∑ _k : Fin n, (N * |A2| + aux_sym_7296 * (N * AuxStruct242) + aux_sym_1951 * (1 + aux_sym_9593 * aux_sym_3073 + N * AuxStruct242)) :=
          Finset.sum_le_sum fun k _ => add_le_add (hr k) (hs k)
      _ = n * (N * |A2| + aux_sym_7296 * (N * AuxStruct242) + aux_sym_1951 * (1 + aux_sym_9593 * aux_sym_3073 + N * AuxStruct242)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hA1 : (d : ℝ) * A1 ≤ N * |A1| * aux_sym_3073 := by
    have h1 : (d : ℝ) * A1 ≤ N * |A1| :=
      (mul_le_mul_of_nonneg_left (le_abs_self A1) (Nat.cast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right h_step_9018 (abs_nonneg A1))
    have h2 : (N : ℝ) * |A1| ≤ N * |A1| * aux_sym_3073 := le_mul_of_one_le_right (by positivity) hX1
    linarith
  have h_step_33463 : 0 ≤ aux_sym_9593 := by
    have h_step_33088 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have h_step_31351 : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    simp only [aux_sym_9593]
    positivity
  have hinner : N * |A2| + aux_sym_7296 * (N * AuxStruct242) + aux_sym_1951 * (1 + aux_sym_9593 * aux_sym_3073 + N * AuxStruct242) ≤
      (N * |A2| + aux_sym_7296 * N + aux_sym_1951 * (1 + aux_sym_9593 + N)) * aux_sym_3073 := by
    have h_step_43983 : AuxStruct242 ≤ aux_sym_3073 := by simp only [aux_sym_3073]; linarith
    have e1 : (N : ℝ) * |A2| ≤ N * |A2| * aux_sym_3073 := le_mul_of_one_le_right (by positivity) hX1
    have e2 : aux_sym_7296 * (N * AuxStruct242) ≤ aux_sym_7296 * N * aux_sym_3073 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_43983 (Nat.cast_nonneg N)) aux_sym_4104
    have aux_sym_7858 : 1 + aux_sym_9593 * aux_sym_3073 + N * AuxStruct242 ≤ (1 + aux_sym_9593 + N) * aux_sym_3073 := by
      have : (N : ℝ) * AuxStruct242 ≤ N * aux_sym_3073 := mul_le_mul_of_nonneg_left h_step_43983 (Nat.cast_nonneg N)
      have h' : (1 + aux_sym_9593 + N) * aux_sym_3073 = aux_sym_3073 + aux_sym_9593 * aux_sym_3073 + N * aux_sym_3073 := by ring
      rw [h']
      linarith
    have aux_sym_755 : aux_sym_1951 * (1 + aux_sym_9593 * aux_sym_3073 + N * AuxStruct242) ≤ aux_sym_1951 * ((1 + aux_sym_9593 + N) * aux_sym_3073) := mul_le_mul_of_nonneg_left aux_sym_7858 h_step_31440
    calc N * |A2| + aux_sym_7296 * (N * AuxStruct242) + aux_sym_1951 * (1 + aux_sym_9593 * aux_sym_3073 + N * AuxStruct242) ≤
          N * |A2| * aux_sym_3073 + aux_sym_7296 * N * aux_sym_3073 + aux_sym_1951 * ((1 + aux_sym_9593 + N) * aux_sym_3073) := add_le_add (add_le_add e1 e2) aux_sym_755
      _ = (N * |A2| + aux_sym_7296 * N + aux_sym_1951 * (1 + aux_sym_9593 + N)) * aux_sym_3073 := by ring
  calc logHeight₁ (MvPolynomial.eval (fun j => (t0 j : ℚ)) (a' (i0, aux_sym_3336)) /
        MvPolynomial.eval (fun j => (t0 j : ℚ)) b') = logHeight₁ (γ aux_sym_3336) := rfl
    _ ≤ logHeight₁ (algebraMap ℚ E (γ aux_sym_3336)) := alg_hom_le_of_number_field_lem_2 _
    _ = logHeight₁ ((γ aux_sym_3336 : ℚ) : E) := by rw [eq_ratCast]
    _ ≤ d * A1 + aux_sym_10729 * ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) := h_step_26225
    _ ≤ N * |A1| * aux_sym_3073 + aux_sym_10729 * (n * ((N * |A2| + aux_sym_7296 * N + aux_sym_1951 * (1 + aux_sym_9593 + N)) * aux_sym_3073)) := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg n))
    _ = aux_sym_584 * (1 + ∑ j, logHeight₁ ((t0 j : ℚ))) := by simp only [aux_sym_584, aux_sym_3073, AuxStruct242]; ring

end aux_sym_5167.AuxNs5216
